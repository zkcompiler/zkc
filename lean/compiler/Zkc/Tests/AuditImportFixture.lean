/-! A minimal module under `Zkc.Tests`, imported by `Zkc.Tools.Audit.Controls.Import` so that
the audit's import-of-tests control does not pull core test modules into the audit build. -/

namespace Zkc.Tests.AuditImportFixture

def marker : Nat := 0

end Zkc.Tests.AuditImportFixture
