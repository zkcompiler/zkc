module

public import QuodProofs.Application
public import QuodSchemes.EqualRatio.Soundness.Rule
public import QuodSchemes.EqualRatio.Completeness.Rule

/-!
# Applications for equal ratio

This module imports neither the closed goals nor any solution of a field law. The two
applications can be resumed independently. The consumer fixes the required statements.
-/

namespace QuodProofs.EqualRatio

open QuodSchemes.EqualRatio

@[expose] public section

def soundness := select Soundness.of_unique_challenge

def completeness := select Completeness.of_honest_response

end

end QuodProofs.EqualRatio
