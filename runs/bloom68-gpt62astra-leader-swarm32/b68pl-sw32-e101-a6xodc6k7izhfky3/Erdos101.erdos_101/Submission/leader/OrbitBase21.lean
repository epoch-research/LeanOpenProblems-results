import Submission.PointerBase21

/-! Fixed-world, one-step coherent rank pointers. Does not depend on any
Birkhoff, thinning, or disk/recovery declarations. -/
namespace Erdos101.Seed.Ordinal
open MeasureTheory Function

structure OrbitBase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (P : Pointer Ω (Fin 4) μ)
    (x : Ω) (E : Type*) (Row : Fin 4 → Type*) where
  site : E → ℤ × ℤ
  inj : Injective site
  hot (e) : P.shift (site e) x ∈ P.hot
  covers (z) : P.shift z x ∈ P.hot → ∃ e, site e=z
  perm : Fin 4 → Equiv.Perm E
  row (i : Fin 4) : E → Row i
  surj (i) : Surjective (row i)
  same (i e f) : row i e = row i f ↔ (∃ n : ℕ, (perm i : E → E)^[n] e = f) ∨ ∃ n : ℕ, (perm i : E → E)^[n] f = e
  cross {i j} : i ≠ j → Injective (fun e => (row i e,row j e))
  ordered (i e) : (if i=0 then (site e).2 else -(site e).1) < (if i=0 then (site (perm i e)).2 else -(site (perm i e)).1)
  next (i e) : site (perm i e) = site e+P.read i true (P.shift (site e) x)
  prev (i e) : site ((perm i).symm e) = site e+P.read i false (P.shift (site e) x)

end Erdos101.Seed.Ordinal
