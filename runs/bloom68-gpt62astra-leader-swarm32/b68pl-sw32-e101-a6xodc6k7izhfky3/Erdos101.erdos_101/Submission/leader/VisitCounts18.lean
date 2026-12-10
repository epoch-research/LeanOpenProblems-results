import Submission.VisitSelect18
import Submission.PolarCount10

/-! Intersection and polar counts for the exceptional sets used in `VisitSelect18`. -/

namespace Erdos101.VisitCounts18

open Polynomial Tangent18

variable {k : Type*} [Field k]

private lemma point_eq_evalEval (f : Bi k) (x y : k) : point f x y = f.evalEval x y := by
  change PolarCount.rawPoint f x y = _
  rw [PolarCount.rawPoint_eq, coe_aevalAeval_eq_evalEval]

private lemma cuts_of_irreducible {f : Bi k} (hir : Irreducible f) (hd : f.natDegree ≠ 0) :
    VisitSelect18.Cuts f := by
  intro D
  let d := max (PolarCount.width f) D
  refine ⟨2 * d ^ 3, ?_⟩
  intro h hh hnd S hS
  apply PlaneOverlap.one_sided f h d (PolarCount.mono (PolarCount.bounded_width f) (le_max_left ..))
    (PolarCount.mono (d := D) hh (le_max_right ..)) hir hd hnd S
  intro p hp
  simpa only [point_eq_evalEval] using hS p hp

private lemma badRays_of_generic {L : Type*} [Field L] [Algebra k L] {f : Bi k}
    (hir : Irreducible f) (hd : 1 < f.natDegree)
    (g : PolarCount.Generic f (PolarCount.dX f) f.derivative L) : VisitSelect18.BadRays f := by
  classical
  obtain ⟨M, hcat⟩ := PolarCount.catalog hir hd g
  -- Rephrase the catalog in contact coordinates before specializing its two guard lists.
  have guarded (P : Finset (k × k)) (S : Finset k) :
      ∃ T : Finset (k × k), T.card ≤ M * (P.card + S.card) ∧
        ∀ A : k × k, point f A.1 A.2 = 0 → A ∉ T → ∀ m q, VisitSelect18.Contact f A m q →
          m ∉ S ∧ ∀ p ∈ P, p.2 ≠ m * p.1 + (A.2 - m * A.1) := by
    obtain ⟨T, hT, hav⟩ := hcat P S
    refine ⟨T, hT, ?_⟩
    intro A hA hAT m q hc
    have hdy := hc.nonvertical
    rw [eval_slice] at hdy
    exact hav A.1 A.2 m (A.2 - m * A.1) q hA (by ring) hc.ordinary.1 hdy hc.ordinary.2.1 hAT
  refine ⟨M, ?_, ?_⟩
  · intro p
    obtain ⟨T, hT, hav⟩ := guarded {p} ∅
    exact ⟨T, by simpa using hT, fun A hA hAT m q hc ↦
      (hav A hA hAT m q hc).2 p (Finset.mem_singleton_self _)⟩
  · intro u
    obtain ⟨T, hT, hav⟩ := guarded ∅ {u}
    exact ⟨T, by simpa using hT, fun A hA hAT m q hc ↦ by
      simpa only [Finset.mem_singleton] using (hav A hA hAT m q hc).1⟩

/-- A monic irreducible curve in the triangular degree chart admits both uniform
intersection counts and bounded exceptions for every prescribed point or slope. -/
theorem counts [IsAlgClosed k] [CharZero k] (f : Bi k) (hm : f.Monic) (hir : Irreducible f)
    (d3 : 3 ≤ f.natDegree) (tri : ∀ i ≤ f.natDegree, (f.coeff i).natDegree ≤ f.natDegree - i) :
    VisitSelect18.Cuts f ∧ VisitSelect18.BadRays f := by
  refine ⟨cuts_of_irreducible hir (by omega), ?_⟩
  obtain ⟨q, m, b, _, hq, _, hmtr, _, _, _, hon, htan, _, _, hpoint, _⟩ :=
    TangentField28.generic_tangent f hm hir f.natDegree rfl d3 tri
  have hfiber : Irreducible (genericFiber f) := hm.irreducible_iff_irreducible_map_fraction_map.mp hir
  have hFy : point f.derivative q (m * q + b) ≠ 0 := by
    rw [point, fiber, ← derivative_map]
    exact (fiber_separable hfiber.separable hq).eval₂_derivative_ne_zero (RingHom.id _)
      ((eval_slice f m b q).symm.trans hon)
  apply badRays_of_generic hir (by omega)
    (PolarCount.genericOfSlice f m b q hon hFy htan hpoint ?_)
  intro t he
  exact hmtr (he ▸ isAlgebraic_algebraMap (x := t))

end Erdos101.VisitCounts18
