import Submission.HeightCut
import Submission.FunctionHeight

/-! The function-field pole height as an input to the small-height cut. -/

namespace Erdos104.FunctionHeight

/-- The pole-degree height of a function field satisfies the height-cut rules. -/
theorem rules {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) : Erdos104.HeightCut.Rules (height hF) where
  nonneg := height_nonneg hF
  zero_eq := height_zero hF
  one_eq := height_one hF
  add_le := height_add hF
  mul_le := height_mul hF
  inv_eq := height_inv hF
  neg_eq := height_neg hF
  sq_eq a := height_pow hF a 2

end Erdos104.FunctionHeight
