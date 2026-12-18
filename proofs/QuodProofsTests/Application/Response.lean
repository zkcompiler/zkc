module

public import QuodProofsTests.Application.Laws

namespace QuodProofsTests.Application.Laws

/-- The math rule knows nothing about the caller or about deployments. -/
public theorem response (distribute : Distribute) (associate : Associate) :
    QuodSchemes.EqualRatio.HonestResponse := by
  intro F inst g x r c
  rw [distribute, associate]

end QuodProofsTests.Application.Laws
