module

public import QuodProofsTests.Application.Laws

namespace QuodProofsTests.Application.Laws

public theorem distribute : Distribute := by
  intro F inst a b c
  exact add_mul a b c

end QuodProofsTests.Application.Laws
