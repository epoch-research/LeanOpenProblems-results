import Submission.PrepDefs
import Submission.CoreCut
import Submission.CostBasic

/-! # Cost and adjacency bookkeeping for boundary cleaning -/

namespace EG184.Prep
open SimpleGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A slice with disjoint sides costs at most twice the size of their union. -/
theorem slice_cost (law : BipCostLaw.{u}) (G : SimpleGraph V) (S T : Finset V)
    (hd : Disjoint S T) : cost (slice G S T) ≤ 2 * (S.card + T.card) := by
  classical
  let A := S ∪ T
  have hs : (slice G S T).support ⊆ (A : Set V) := by
    intro x hx
    obtain ⟨y, hxy⟩ := (slice G S T).mem_support.mp hx
    rcases hxy.2 with ⟨hxS, _⟩ | ⟨_, hxT⟩
    · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ hxT
  rw [cost_eq_induce_of_support_subset _ hs]
  calc
    _ ≤ 2 * Fintype.card ↥A := by
      apply law
      refine ⟨fun x => decide (x.val ∈ S), ?_⟩
      intro x y hxy
      change (slice G S T).Adj x.val y.val at hxy
      rcases hxy.2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · simp [hx, Finset.disjoint_right.mp hd hy]
      · simp [hy, Finset.disjoint_right.mp hd hx]
    _ = _ := by rw [Fintype.card_coe, Finset.card_union_of_disjoint hd]

open Classical in
/-- Orient each surviving boundary edge from outside the core to inside it. -/
theorem boundary_edges (G : SimpleGraph V) (C H : Finset V) :
    (boundaryGraph G C H).edgeFinset.card ≤ cross G (Cᶜ \ H) C := by
  classical
  unfold cross
  apply Finset.card_le_card_of_surjOn (fun p : V × V => s(p.1, p.2))
  intro e he
  induction e using Sym2.ind with | h x y =>
  have hxy : (boundaryGraph G C H).Adj x y := mem_edgeFinset.mp he
  have hadj : G.Adj x y := hxy.1.1
  rcases hxy.2 with h | h
  · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h, hadj⟩, rfl⟩
  · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h, hadj.symm⟩, Sym2.eq_swap⟩

omit [Fintype V] [DecidableEq V] in
private theorem slice_le (G : SimpleGraph V) (S T : Finset V) : slice G S T ≤ G :=
  fun _ _ h => h.1

/-- Pay for each removed subgraph at the stage at which its edges are removed. -/
theorem cleaned_cost (law : BipCostLaw.{u}) (G : SimpleGraph V) (C H : Finset V)
    (F : SimpleGraph V) (X K : Finset V) (hH : H ⊆ Cᶜ) (hK : K ⊆ C)
    (hF : F ≤ boundaryGraph G C H) :
    cost G ≤ cost (cleaned G C H F X K) + 2 * (C.card + H.card) +
      cost (boundaryGraph G C H \ F) + 2 * (C.card + X.card) + 2 * C.card := by
  let A := afterHeavy G C H
  let B := boundaryGraph G C H
  let J := A \ (B \ F)
  let U := J \ slice J C (X \ C)
  have payH : cost G ≤ cost (slice G C H) + cost A :=
    cost_le_add_cost_sdiff (slice_le G C H)
  have payB : cost A ≤ cost (B \ F) + cost J :=
    cost_le_add_cost_sdiff (calc
      B \ F ≤ F ⊔ (B \ F) := le_sup_right
      _ = B := sup_sdiff_cancel_right hF
      _ ≤ A := slice_le A (Cᶜ \ H) C)
  have payX : cost J ≤ cost (slice J C (X \ C)) + cost U :=
    cost_le_add_cost_sdiff (slice_le J C (X \ C))
  have payK : cost U ≤ cost (slice U K (C \ K)) + cost (cleaned G C H F X K) :=
    cost_le_add_cost_sdiff (slice_le U K (C \ K))
  have hd : Disjoint C H := Finset.disjoint_left.mpr fun _ hc hh => Finset.mem_compl.mp (hH hh) hc
  have boundH := slice_cost law G C H hd
  have boundX := slice_cost law J C (X \ C) disjoint_sdiff_self_right
  have boundK := slice_cost law U K (C \ K) disjoint_sdiff_self_right
  have cardX : (X \ C).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
  have cardK := Finset.card_sdiff_add_card_eq_card hK
  change cost G ≤ _ + cost (B \ F) + _ + _
  omega

/-- Cleaning only removes edges. -/
theorem cleaned_le (G : SimpleGraph V) (C H : Finset V) (F : SimpleGraph V) (X K : Finset V) :
    cleaned G C H F X K ≤ G := fun _ _ h => h.1.1.1.1

/-- No cleaning stage affects an edge whose two ends lie in the surviving core. -/
theorem cleaned_inner (G : SimpleGraph V) (C H : Finset V) (F : SimpleGraph V) (X K : Finset V)
    (hH : H ⊆ Cᶜ) (hK : K ⊆ C) :
    (cleaned G C H F X K).induce (K : Set V) = G.induce (K : Set V) := by
  ext x y
  have hxK : x.val ∈ K := x.property
  have hyK : y.val ∈ K := y.property
  have hxC := hK hxK
  have hyC := hK hyK
  have hxH : x.val ∉ H := fun hh => Finset.mem_compl.mp (hH hh) hxC
  have hyH : y.val ∉ H := fun hh => Finset.mem_compl.mp (hH hh) hyC
  change (cleaned G C H F X K).Adj x.val y.val ↔ G.Adj x.val y.val
  simp [cleaned, boundaryGraph, afterHeavy, slice, hxK, hyK, hxC, hyC, hxH, hyH]

/-- A surviving edge into `K` from outside `K` is in `F`, and its outer end
avoids the core, the heavy outsiders, and the separator. -/
theorem cleaned_cross (G : SimpleGraph V) (C H : Finset V) (F : SimpleGraph V) (X K : Finset V)
    (hH : H ⊆ Cᶜ) (hK : K ⊆ C) {u x : V} (hu : u ∉ K) (hx : x ∈ K)
    (ha : (cleaned G C H F X K).Adj u x) : u ∉ C ∧ u ∉ H ∧ u ∉ X ∧ F.Adj u x := by
  have hxC := hK hx
  obtain ⟨hU, hcutK⟩ := ha
  have huC : u ∉ C := fun hc => hcutK ⟨hU, Or.inr ⟨hx, Finset.mem_sdiff.mpr ⟨hc, hu⟩⟩⟩
  obtain ⟨hJ, hcutX⟩ := hU
  have huX : u ∉ X := fun hX => hcutX ⟨hJ, Or.inr ⟨hxC, Finset.mem_sdiff.mpr ⟨hX, huC⟩⟩⟩
  obtain ⟨hA, hcutB⟩ := hJ
  have hxH : x ∉ H := fun hh => Finset.mem_compl.mp (hH hh) hxC
  have huH : u ∉ H := by simpa [slice, hA.1, hxC, hxH] using hA.2
  have hb : (boundaryGraph G C H).Adj u x :=
    ⟨hA, Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr huC, huH⟩, hxC⟩⟩
  refine ⟨huC, huH, huX, ?_⟩
  by_contra hn
  exact hcutB ⟨hb, hn⟩

end EG184.Prep
