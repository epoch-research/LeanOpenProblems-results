import Submission.FanLiftCounts
import Submission.FanDiagramDefs

/-! # Lifting from an ordinary quotient diagram

Only the sizes of the 29 labeled clusters matter, and only the nine point
clusters need a host degree and neighborhood-diameter estimate. The mask
hypothesis counts **ordinary ordered edges**, not codegrees or induced copies.
-/

namespace Erdos713.Fan

open scoped BigOperators

/-- Lift the canonical fan across dense masks on the edges of `Q`. `D.lab` is a
single injection on point and line roles, so pulling back the clusters along
`D.lab` preserves disjointness even between the two roles. The `wu` witnesses
are allocated in the same cluster as the ordinary `uvw` representative.
No degree hypothesis on the quotient or on its auxiliary labels is needed. -/
theorem Diagram.lift {I W : Type*} [Fintype W] [DecidableEq W] {Q : SimpleGraph I}
    (D : Diagram Q) (H : SimpleGraph W) [DecidableRel H.Adj] (C : I → Finset W)
    {r d : ℕ} (hr : 100 ≤ r) (hdis : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hlo : ∀ i, 9 * s r ≤ 10 * (C i).card) (hhi : ∀ i, 10 * (C i).card ≤ 11 * s r)
    (hmask : ∀ ⦃i j⦄, Q.Adj i j → 99999999 * ((C i).card * (C j).card) ≤
      100000000 * ∑ x ∈ C i, (H.neighborFinset x ∩ C j).card)
    (hdeg : ∀ b ⦃x⦄, x ∈ C (D.lab (.inl b)) → d ≤ H.degree x)
    (hdiam : ∀ b ⦃x y⦄, x ∈ C (D.lab (.inl b)) → y ∈ C (D.lab (.inl b)) →
      1000000 * (H.neighborFinset x \ H.neighborFinset y).card ≤ d)
    (hbig : 100 * (Fintype.card (V r) + 100 * s r) ≤ d) : (G r).IsContained H :=
  micro_lift H hr (fun a ↦ C (D.lab a)) (hdis.comp_of_injective D.lab.injective)
    (fun a ↦ hlo (D.lab a)) (fun a ↦ hhi (D.lab a))
    (fun _ _ h ↦ (micro_density_iff_edges H _ _).mpr (hmask (D.adj h))) hdeg hdiam hbig

end Erdos713.Fan
