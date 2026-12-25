//! The files that the command reads and writes.

use crate::outcome::Outcome;
use std::fs::{self, File};
use std::io::{self, Read as _, Write as _};
use std::path::Path;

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

/// Ask that a file can be made at a path, before the work that gives its bytes: one is made there
/// and taken away again.
pub(crate) fn can_be_made(path: &Path) -> Result<(), Outcome> {
    let made = File::create_new(path).and_then(|_| fs::remove_file(path));
    made.map_err(|why| unwritten(path, &why))
}

/// Write bytes to a file that is made for them. A file that is there is left as it is, and where
/// the bytes are not written whole, none of them is left. An error that the system sees only later
/// is waited for, since a file that is closed tells none.
pub(crate) fn write(path: &Path, bytes: &[u8]) -> Result<(), Outcome> {
    let written = File::create_new(path).and_then(|mut file| {
        let written = file.write_all(bytes).and_then(|()| file.sync_all());
        written.inspect_err(|_| drop(fs::remove_file(path)))
    });
    written.map_err(|why| unwritten(path, &why))
}
