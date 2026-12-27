module

public import QuodTests.Support.PrintedText
meta import QuodTests.Frontend.Schemes
meta import QuodTests.Frontend.Units
import QuodTests.Cli.Row.Datum
import QuodTests.Frontend.Schemes
import QuodTests.Frontend.Units

/-!
# A text and the module of data beside it

`row.quod` is a text, and `just data` writes `Datum.lean` from it. The kernel finds that the text
gives, under each of its names, the values of that module, and the module is what is written from
the file that is read here.
-/

namespace QuodTests.Cli.Row.Text

open QuodTests.Frontend

file_gives_data "row.quod" Units.units (Units.records ++ Schemes.records) QuodTests.Cli.Row

end QuodTests.Cli.Row.Text
