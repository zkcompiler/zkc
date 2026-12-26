//! The files that the command reads and writes.

use crate::outcome::Outcome;
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, ErrorKind, Read as _, Write as _};
use std::path::{Path, PathBuf};

/// What a file is called in what the command says: its path in quotes, each character that is not
/// seen by its number. So the name of a file says nothing in the place of the command.
fn called(path: &Path) -> String {
    format!("the file {path:?}")
}

/// A regular file, open to be read. Any other is refused: a pipe that nothing writes to has no end,
/// and is waited for where it is opened, so what a file is has to be asked before.
fn opened(path: &Path) -> io::Result<File> {
    if fs::metadata(path)?.is_file() {
        File::open(path)
    } else {
        Err(io::Error::other("it is no regular file"))
    }
}

/// The bytes of a file, which has no more than some number of them.
pub(crate) fn read(path: &Path, most: usize) -> Result<Vec<u8>, Outcome> {
    let mut bytes = vec![];
    let above = u64::try_from(most).unwrap_or(u64::MAX).saturating_add(1);
    let read = opened(path).and_then(|file| file.take(above).read_to_end(&mut bytes));
    let file = called(path);
    match read {
        Err(why) => Err(Outcome::failed(format_args!("{file} is not read: {why}"))),
        Ok(_) if bytes.len() > most => {
            let why = format_args!("{file} has more than {most} bytes");
            Err(Outcome::refused(why))
        }
        Ok(_) => Ok(bytes),
    }
}

/// The text of a file, which has no more than some number of bytes.
pub(crate) fn text(path: &Path, most: usize) -> Result<String, Outcome> {
    let no_text = |_| Outcome::refused(format_args!("{} is no text", called(path)));
    String::from_utf8(read(path, most)?).map_err(no_text)
}

/// The failure where a file is not written.
fn unwritten(path: &Path, why: &io::Error) -> Outcome {
    Outcome::failed(format_args!("{} is not written: {why}", called(path)))
}

/// A name of a file that is taken away where this is dropped.
struct Part(PathBuf);

impl Drop for Part {
    fn drop(&mut self) {
        // One that cannot be taken away stays, and is nothing to who asked for the file beside it.
        let _ = fs::remove_file(&self.0);
    }
}

/// Make a file in the folder of a path, with a name that nothing has there: one that is there is
/// the part that a command left which was stopped, or that another one writes.
fn beside<T>(path: &Path, make: impl Fn(&Path) -> io::Result<T>) -> io::Result<(Part, T)> {
    for number in 0..=u16::MAX {
        let name = path.with_file_name(format!("erat-{number}.part"));
        match make(&name) {
            Err(why) if why.kind() == ErrorKind::AlreadyExists => (),
            made => return made.map(|made| (Part(name), made)),
        }
    }
    Err(ErrorKind::AlreadyExists.into())
}

/// Ask that a path ends in a name, and that nothing has it. A link that leads nowhere has its name.
fn free(path: &Path) -> io::Result<()> {
    let name = path.file_name().map(OsStr::as_encoded_bytes);
    let named = name.is_some_and(|name| path.as_os_str().as_encoded_bytes().ends_with(name));
    match fs::symlink_metadata(path) {
        Ok(_) => Err(ErrorKind::AlreadyExists.into()),
        Err(why) if named && why.kind() == ErrorKind::NotFound => Ok(()),
        Err(why) => Err(why),
    }
}

/// Ask that a file can be put at a path, before the work that gives its bytes: the path is free,
/// and in its folder a file can be made and have a second name.
pub(crate) fn can_be_made(path: &Path) -> Result<(), Outcome> {
    let made = free(path)
        .and_then(|()| beside(path, |name| File::create_new(name)))
        .and_then(|(part, _)| beside(path, |name| fs::hard_link(&part.0, name)));
    made.map(drop).map_err(|why| unwritten(path, &why))
}

/// Put a file with some bytes at a path. They are written beside it, and the file has its name at
/// the path only when it is whole: nothing else is there before, wherever the command is stopped.
/// What came to the path meanwhile is left as it is. An error that the system sees only later is
/// waited for, since a file that is closed tells none.
pub(crate) fn write(path: &Path, bytes: &[u8]) -> Result<(), Outcome> {
    let written = beside(path, |name| File::create_new(name)).and_then(|(part, mut file)| {
        file.write_all(bytes)?;
        file.sync_all()?;
        fs::hard_link(&part.0, path)
    });
    written.map_err(|why| unwritten(path, &why))
}

/// Take away the file that was put at a path.
pub(crate) fn take_back(path: &Path) {
    let _ = fs::remove_file(path);
}
