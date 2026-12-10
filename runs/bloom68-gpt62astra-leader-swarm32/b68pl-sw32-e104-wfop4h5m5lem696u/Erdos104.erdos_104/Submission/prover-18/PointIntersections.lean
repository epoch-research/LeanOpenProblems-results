import Submission.FoldRoster
import Submission.PlaneBezout

/-! # Bézout bounds for finite sets of point labels -/

namespace Erdos104.FoldRoster

open FoldPartition MvPolynomial

/-- Bézout counts the common-zero labels without multiplicity when their locations
are distinct on `P`. No condition on `u` outside `P` is needed. -/
theorem intersections {α : Type*} (P : Finset α) (u : α → Point)
    (hu : Set.InjOn u (P : Set α)) : Intersections u P := by
  classical
  intro p q hp hq hpq
  let Z := P.filter (fun a => eval (u a) p = 0 ∧ eval (u a) q = 0)
  have hZ (a : Z) := Finset.mem_filter.mp a.property
  have hinj : Function.Injective (fun a : Z => u a) := by
    intro a b hab
    exact Subtype.ext (hu (hZ a).1 (hZ b).1 hab)
  simpa only [Fintype.card_coe] using
    PlaneBezout.card_le_product (fun a : Z => u a) hinj p q hp.ne_zero hq
      (hp.isRelPrime_iff_not_dvd.mpr hpq) (fun a => (hZ a).2.1) (fun a => (hZ a).2.2)

end Erdos104.FoldRoster
