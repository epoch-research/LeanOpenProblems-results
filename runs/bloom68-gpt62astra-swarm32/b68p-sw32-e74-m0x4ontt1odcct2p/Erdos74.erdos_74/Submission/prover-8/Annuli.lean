import Submission.Utility
import Submission.Coloring

/-! # Four colors from sparse transversals to short odd closed walks -/
namespace Erdos74.Disproof
open SimpleGraph
variable {V : Type*}

/-- On each scale, delete the exceptional edges for the previous scale and cover the next
annulus by few balls in the resulting graph. The deleted edges cannot lie in the annulus. -/
theorem four_colorable (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hc : ∀ i, (E i).card ≤ i)
    (heven : ∀ i x (p : (G.deleteEdges ↑(E i)).Walk x x), p.length ≤ R i → Even p.length) :
    G.Colorable 4 := by
  classical
  let T (i : ℕ) := centers E i
  let C (i : ℕ) := walkBall G (T i : Set V) i
  have sub (i : ℕ) : (T i : Set V) ⊆ T (i+1) := fun _ hx => growing E (Nat.le_succ i) hx
  have memC {i : ℕ} {x y : V} (h : s(x,y) ∈ E i) : x ∈ C i :=
    mem_ball G _ _ (centers_contains h)
  apply layer_colorable G C
  · intro i x y hx hxy
    exact walkBall_step G (sub i) hx hxy
  · have hT : T 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (card_centers hc 0))
    have hC : C 0 = ∅ := by ext x; simp [C, walkBall, hT]
    rw [hC]
    exact .of_isEmpty 2
  · intro i
    let H := G.deleteEdges ↑(E i)
    let D := C (i+1) \ C i
    have hle : G.induce D ≤ H.induce D := by
      intro x y hxy
      exact deleteEdges_adj.mpr ⟨hxy, fun h => x.2.2 (memC h)⟩
    apply Colorable.mono_left hle
    apply covered_bip H D (T (i+1)) (i+1) (R i) _ (radius_budget hc i) (heven i)
    intro x hx
    obtain ⟨y, hy, p, hp⟩ := hx.1
    have hend : ∀ ⦃a b : V⦄, s(a,b) ∈ (E i : Set (Sym2 V)) → a ∈ (T (i+1) : Set V) :=
      fun _ _ h => sub i (centers_contains h)
    obtain ⟨z, hz, q, hq⟩ := truncate_walk_from_centers hend p hy
    exact ⟨z, hz, q, hq.trans hp⟩
  · apply residual_bip G _ E _ heven
    intro i x hx y hxy
    exact hx (Set.mem_iUnion.mpr ⟨i, memC hxy⟩)
end Erdos74.Disproof
