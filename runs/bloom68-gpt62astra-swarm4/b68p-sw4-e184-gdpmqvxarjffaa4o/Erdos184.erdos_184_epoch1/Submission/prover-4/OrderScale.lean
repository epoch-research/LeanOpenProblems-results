import FormalConjecturesUtil

/-! # Dyadic order budget for the cycle-decomposition induction. -/
namespace EG184

/-- Integer size parameter for the sparse/dense split. -/
def orderScale (n : ℕ) : ℕ := 1024 + n.log2

/-- Normalized cycle budget, increasing in the order and below two. -/
noncomputable def orderPhi (n : ℕ) : ℝ := 2 - 1 / (orderScale n : ℝ)

end EG184
