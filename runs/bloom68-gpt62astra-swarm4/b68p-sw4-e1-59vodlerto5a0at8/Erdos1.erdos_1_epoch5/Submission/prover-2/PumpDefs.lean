import FormalConjecturesUtil
/-! The odd-cycle pivot extension, on independent input blocks. -/
namespace Pivot

def pump {ι : Type*} [DecidableEq ι] (m : ℕ) (A : Matrix ι ι ℚ) (g : ι) :
    Matrix (Fin m × ι) (Fin m × ι) ℚ := fun i j =>
  (if i.1 = j.1 then A i.2 j.2 else 0) +
  (if i.1 = finRotate m j.1 ∧ i.2 = g then (1 / 2 : ℚ) else 0)

end Pivot
