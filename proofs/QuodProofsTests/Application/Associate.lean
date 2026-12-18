module

public import QuodProofsTests.Application.Laws

namespace QuodProofsTests.Application.Laws

public theorem associate : Associate := by
  intro F inst a b c
  exact mul_assoc a b c

end QuodProofsTests.Application.Laws
