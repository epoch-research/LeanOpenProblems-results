import Submission.Core
import Submission.LiftParts

/-!
# Lifting a simple projected edge partition

`lift_cost` has additive loss at most `X.card`. Only collisions on actual
body vertices matter; the size of a fused class is unrestricted. `Lift.common`
counts distinct middles in `Z` joined to both ends by actual reserve edges.

`lift_parts` works for **any** child partition. It also exposes the used-spoke
account; the returned parts cover precisely `B ∪ U`, not just a subgraph of it.
The combinatorial bound itself needs no validity assumptions on isolated
ambient vertices, or even a no-diagonal assumption on the projection: any
projected diagonal could only be a singleton part. `lift_cost_valid` is the
specialization for valid body, reserve and simple projection on a finite carrier.
-/
namespace EG

/-- Lift any child partition. The account records the terminal/middle ends of
every selected edge, the degree load at every terminal, and the scaled bill. -/
theorem lift_parts {B R : ES} {X Z : VS} {π : ℕ → ℕ} {D : ℕ} {P : Finset ES}
    (h : Lift.Setup B R X Z π D) (hp : Parts (B.image (Sym2.map π)) P) :
    ∃ U ⊆ R, ∃ Q, Parts (B ∪ U) Q ∧ Q.card ≤ P.card + X.card ∧ Lift.Account B U X Z P.card D := by
  obtain ⟨U,hU,ac,bound⟩ := h.of_parts hp
  obtain ⟨Q,hQ,size⟩ := cost_spec (B ∪ U)
  exact ⟨U,hU,Q,hQ,size.trans_le bound,ac⟩

/-- Live-guard lifting. The fibre test is local to `verts B`: outside `X`
no body vertex may collide with another body vertex. There are no further
restrictions on `π`, and the reserve may contain edges other than spokes. -/
theorem lift_cost {B R : ES} {X Z : VS} {π : ℕ → ℕ} {D : ℕ}
    (hBR : Disjoint B R) (hBZ : Disjoint (verts B) Z) (hXZ : Disjoint X Z)
    (hinj : Set.InjOn (Sym2.map π) (B : Set (Sym2 ℕ)))
    (hdeg : ∀ x ∈ X, deg B x ≤ D)
    (hfibre : ∀ x ∈ verts B, ∀ y ∈ verts B, x ≠ y → π x = π y →
      x ∈ X ∧ y ∈ X ∧ 3*D < (Lift.common R Z x y).card) :
    ∃ U ⊆ R, cost (B ∪ U) ≤ cost (B.image (Sym2.map π)) + X.card := by
  let h : Lift.Setup B R X Z π D := ⟨hBR,hBZ,hXZ,hinj,hdeg,hfibre⟩
  obtain ⟨P,hp,size⟩ := cost_spec (B.image (Sym2.map π))
  obtain ⟨U,hU,_,bound⟩ := h.of_parts hp
  exact ⟨U,hU,size ▸ bound⟩

/-- Finite simple graph form. The lifted graph remains valid on the original
carrier. The explicit terminal-carrier and no-diagonal assumptions are not
needed for the numerical inequality (`lift_cost`). -/
theorem lift_cost_valid {S X Z : VS} {B R : ES} {π : ℕ → ℕ} {D : ℕ}
    (hB : Valid S B) (hR : Valid S R) (_hX : X ⊆ S)
    (hBR : Disjoint B R) (hBZ : Disjoint (verts B) Z) (hXZ : Disjoint X Z)
    (hinj : Set.InjOn (Sym2.map π) (B : Set (Sym2 ℕ)))
    (_hdiag : ∀ e ∈ B.image (Sym2.map π), ¬ e.IsDiag)
    (hdeg : ∀ x ∈ X, deg B x ≤ D)
    (hfibre : ∀ x ∈ verts B, ∀ y ∈ verts B, x ≠ y → π x = π y →
      x ∈ X ∧ y ∈ X ∧ 3*D < (Lift.common R Z x y).card) :
    ∃ U ⊆ R, Valid S (B ∪ U) ∧ cost (B ∪ U) ≤ cost (B.image (Sym2.map π)) + X.card := by
  obtain ⟨U,hU,hc⟩ := lift_cost hBR hBZ hXZ hinj hdeg hfibre
  refine ⟨U,hU,⟨?_,?_⟩,hc⟩
  · rw [verts,Finset.union_biUnion]
    exact Finset.union_subset hB.1 ((Lift.verts_mono hU).trans hR.1)
  · intro e he; exact (Finset.mem_union.mp he).elim (hB.2 e) (fun h ↦ hR.2 e (hU h))

end EG
