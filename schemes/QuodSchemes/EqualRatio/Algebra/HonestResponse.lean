module

public import QuodSchemes.EqualRatio.Algebra

namespace QuodSchemes.EqualRatio

public theorem honest_response : HonestResponse := by
  intro F inst g x r c
  rw [add_mul, mul_assoc]

end QuodSchemes.EqualRatio
