import Submission.Cover
import Submission.P15Fault
import Submission.P9ShellColor
import Submission.Layers

/-! # A bounded palette from compatible scales of local bipartiteness

Take a neighborhood of radius `i` of all endpoints up to scale `i` in the
original graph. The next layer is reachable from a bounded number of centers
by short walks even after the `i`th fault set is deleted: stop a covering walk
just before encountering a deleted edge. Every shell is therefore bipartite.
-/
namespace E74
open SimpleGraph

def scale (i : ℕ) : ℕ := i + coverBound (i+1) (2*(i+2)^2)

theorem shells_of_hits {V : Type*} (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (he : ∀ i, (E i).card ≤ i)
    (hed : ∀ i (W : Finset V), W.card ≤ scale i → ∃ c : V → Bool,
        ∀ ⦃x y⦄, x ∈ W → y ∈ W → (G.deleteEdges (E i : Set _)).Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  classical
  let T := fun i ↦ endpoints (E i)
  let S := prefixCenters T
  have hT (i : ℕ) : (T i).card ≤ 2*i := (card_endpoints_le _).trans (Nat.mul_le_mul_left _ (he i))
  have hm : Monotone S := by
    intro i j hij x hx
    obtain ⟨k, hki, hkt⟩ := (mem_prefixCenters_iff _).mp hx
    exact (mem_prefixCenters_iff _).mpr ⟨k, hki.trans hij, hkt⟩
  have hin (i : ℕ) : T i ⊆ S i := fun x hx => (mem_prefixCenters_iff _).mpr ⟨_, le_rfl, hx⟩
  let U (i : ℕ) : Set V := { x | ∃ z ∈ S i, ∃ p : G.Walk x z, p.length ≤ i }
  have cent {i x} (hx : x ∈ S i) : x ∈ U i := ⟨_, hx, .nil, Nat.zero_le _⟩
  apply layers_colorable U
  · intro i j hij x hx
    obtain ⟨z, hz, p, hp⟩ := hx
    exact ⟨z, hm hij hz, p, hp.trans hij⟩
  · intro i x y hx hxy
    obtain ⟨z, hz, p, hp⟩ := hx
    exact ⟨z, hm (Nat.le_succ i) hz, .cons hxy.symm p, Nat.succ_le_succ hp⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨z, hz, p, hp⟩
    obtain ⟨k, hk, hz⟩ := (mem_prefixCenters_iff T).mp hz
    have he0 : E k = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((he k).trans hk))
    simp [T,he0] at hz
  · intro i
    let H := G.deleteEdges (E i : Set _)
    have hcov (x : V) (hx : x ∈ U (i+1)) : ∃ z ∈ S (i+1), ∃ p : H.Walk x z, p.length ≤ i+1 := by
      obtain ⟨t, ht, p, hp⟩ := hx
      obtain ⟨z, hz, q, hq⟩ := lastFault (E i) (S (i+1)) ht p hp
      refine ⟨z, ?_, q, hq⟩
      exact hz.elim id (fun h ↦ hm (Nat.le_succ i) (hin i h))
    obtain ⟨c, hc⟩ := coverColor H (U (i+1)) (S (i+1)) (i+1) hcov (by
      intro W hw
      have hrs := prefixCenters_card T hT (i+1)
      have hbound : coverBound (i+1) (S (i+1)).card ≤ coverBound (i+1) (2*(i+2)^2) := by
        unfold coverBound
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by decide) hrs
      obtain ⟨c, hc⟩ := hed i W (hw.trans (hbound.trans (Nat.le_add_left _ _)))
      exact ⟨c, fun _ hx _ hy hxy ↦ hc hx hy hxy⟩)
    refine ⟨c, fun x y hx hy hxy ↦ hc x hx.1 y hy.1 ?_⟩
    exact deleteEdges_adj.mpr ⟨hxy, fun h ↦ hx.2 (cent (hin i (endpoints_left h)))⟩
  · intro W
    let i := W.card
    obtain ⟨c, hc⟩ := hed i W (Nat.le_add_right _ _)
    refine ⟨i, c, fun x y hx hy hxn _ hxy ↦ hc hx hy ?_⟩
    exact deleteEdges_adj.mpr ⟨hxy, fun h ↦ hxn (cent (hin i (endpoints_left h)))⟩
end E74
