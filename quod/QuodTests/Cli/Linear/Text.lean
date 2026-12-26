module

public import QuodTests.Support.PrintedText
public meta import Quod.Bytes.Digest
meta import QuodTests.Cli.Linear.Datum
meta import QuodTests.Frontend.Schemes
meta import QuodTests.Frontend.Units
import QuodTests.Cli.Linear.Datum
import QuodTests.Frontend.Schemes
import QuodTests.Frontend.Units

/-!
# A text and the module of data beside it

`linear.quod` is a text, and `just data` writes `Datum.lean` from it. The kernel finds that the text
gives the values of that module, each under its name. The digest in the module is that of the file
that is read here.
-/

namespace QuodTests.Cli.Linear.Text

open Quod.Frontend QuodTests.Frontend

gives_data
  (elaborateWith Units.units (file_characters% "linear.quod") Schemes.records) QuodTests.Cli.Linear

#guard fileDigest =
  (Quod.Datum.Digest.ofBytes (include_str "linear.quod").toUTF8.toList).number

end QuodTests.Cli.Linear.Text
