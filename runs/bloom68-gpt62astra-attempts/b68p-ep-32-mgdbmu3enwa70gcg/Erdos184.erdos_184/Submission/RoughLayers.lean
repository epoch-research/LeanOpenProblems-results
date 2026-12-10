import Submission.LocalDefs

/-! Robust BFS with a fixed admission threshold. Starting with a whole
neighborhood, either a round finishes the part or it gains at least `t`
vertices. Only polynomially many predecessor sets need to be sampled. -/

open Finset SimpleGraph
namespace Weighted184.Rough
variable {V : Type*} (G : SimpleGraph V)

open Classical in
noncomputable def nbr (S : Finset V) (v : V) := S.filter (G.Adj v)

open Classical in
private noncomputable def gain (C S : Finset V) (t : ℕ) :=
  (C \ S).filter (fun y => t ≤ (nbr G S y).card)

open Classical in
noncomputable def layer (C : Finset V) (x : V) (t : ℕ) : ℕ → Finset V
  | 0 => nbr G C x
  | j+1 => layer C x t j ∪ gain G C (layer C x t j) t

private theorem cutsym (A B : Finset V) : cut G A B = cut G B A := by
  classical
  calc
    _ = ∑ y ∈ B, (A.bipartiteBelow G.Adj y).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = _ := by
      unfold cut
      refine sum_congr rfl fun y _ => congrArg Finset.card ?_
      exact filter_congr fun x _ => G.adj_comm x y

open Classical in
theorem degree_part {C : Finset V} {s : ℕ} (he : Expands G s C) (hc : 2 ≤ C.card) {x : V} (hx : x ∈ C) :
    s ≤ (nbr G C x).card := by
  have hh := he {x} (singleton_subset_iff.mpr hx) (by simpa using hc)
  exact (show s ≤ ((C \ {x}).filter (G.Adj x)).card by simpa [cut] using hh).trans
    (card_le_card (filter_subset_filter _ sdiff_subset))

open Classical in
private theorem progress {C S : Finset V} {s t n : ℕ} (he : Expands G s C) (hC : 2 ≤ C.card)
    (hCn : C.card ≤ n) (hS : S ⊆ C) (hbig : s ≤ S.card) (ht : 2*t ≤ s)
    (hh : 4*n*t < s*s) : S ∪ gain G C S t = C ∨ t ≤ (gain G C S t).card := by
  classical
  let T := C \ S
  let Y := gain G C S t
  have hYT : Y ⊆ T := filter_subset ..
  have hUC : S ∪ Y ⊆ C := union_subset hS (hYT.trans sdiff_subset)
  by_cases hfull : S ∪ Y = C
  · exact Or.inl hfull
  right
  obtain ⟨v, hv, hvout⟩ := not_subset.mp (show ¬ C ⊆ S ∪ Y from fun h => hfull (Subset.antisymm hUC h))
  have hvT : v ∈ T := mem_sdiff.mpr ⟨hv, fun h => hvout (mem_union_left _ h)⟩
  have hvlt : (nbr G S v).card < t := lt_of_not_ge fun h => hvout (mem_union_right _ (mem_filter.mpr ⟨hvT,h⟩))
  have hdegv := degree_part G he hC hv
  have hsub : nbr G C v ⊆ nbr G S v ∪ T := by
    intro w hw
    obtain ⟨hwC, hvw⟩ := mem_filter.mp hw
    by_cases hwS : w ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hwS,hvw⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hwC,hwS⟩)
  have hTbig : s-t ≤ T.card := by have := (card_le_card hsub).trans (card_union_le ..); omega
  have hcut : s*(s-t) ≤ cut G T S := by
    by_cases hhalf : 2*S.card ≤ C.card
    · exact (Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hbig)).trans ((he S hS hhalf).trans_eq (cutsym ..))
    · have h := card_sdiff_add_card_eq_card hS
      have hh := he T sdiff_subset (show 2*T.card ≤ C.card by dsimp [T]; omega)
      rw [show C \ T = S from Finset.sdiff_sdiff_eq_self hS] at hh
      exact (Nat.mul_le_mul_left _ hTbig).trans hh
  have bound₁ : (∑ y ∈ T \ Y, (nbr G S y).card) ≤ n*t := calc
    _ ≤ (T \ Y).card*t := by
      apply sum_le_card_nsmul
      intro y hy
      exact le_of_lt (lt_of_not_ge fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩))
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (show T \ Y ⊆ C from sdiff_subset.trans sdiff_subset)).trans hCn)
  have bound₂ : (∑ y ∈ Y, (nbr G S y).card) ≤ Y.card*n := by
    apply sum_le_card_nsmul
    exact fun y _ => ((card_filter_le ..).trans (card_le_card hS)).trans hCn
  by_contra! hlt
  have hc' := sum_sdiff (f := fun y => (nbr G S y).card) hYT
  change s*(s-t) ≤ ∑ y ∈ T, (nbr G S y).card at hcut
  have hmul : Y.card * n ≤ n*t := (Nat.mul_le_mul_right n hlt.le).trans_eq (Nat.mul_comm ..)
  have hs2 : s ≤ 2*(s-t) := by omega
  have := Nat.mul_le_mul_left s hs2
  nlinarith only [this, hcut, hc', bound₁, bound₂, hmul, hh]

open Classical in
/-- The threshold process covers the entire expanding part in `k^6 + 1` rounds. -/
theorem layers_fill {C : Finset V} {x : V} {k : ℕ} (hk : 200 ≤ k) (hCn : C.card ≤ k^31)
    (he : Expands G (k^29) C) (hC : 2 ≤ C.card) (hx : x ∈ C) :
    layer G C x (k^25) (k^6+1) = C := by
  classical
  let S := layer G C x (k^25)
  have h0 : 0 < k := by omega
  have hsub (i : ℕ) : S i ⊆ C := by
    induction i with
    | zero => exact filter_subset ..
    | succ i ih => exact union_subset ih ((filter_subset ..).trans sdiff_subset)
  have hmono (i : ℕ) : S i ⊆ S (i+1) := subset_union_left
  have hbig (i : ℕ) : k^29 ≤ (S i).card := by
    induction i with
    | zero => exact degree_part G he hC hx
    | succ i ih => exact ih.trans (card_le_card (hmono i))
  have ht : 2*k^25 ≤ k^29 := calc
    _ ≤ k*k^25 := Nat.mul_le_mul_right _ (by omega)
    _ = k^26 := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right h0 (by decide)
  have hg : 4*k^31*k^25 < k^29*k^29 := calc
    _ ≤ k*k^31*k^25 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = k^57 := by ring
    _ < k^58 := Nat.pow_lt_pow_right (by omega) (by decide)
    _ = _ := by ring
  have hil (i : ℕ) : S i = C ∨ i*k^25 ≤ (S i).card := by
    induction i with
    | zero => right; simp
    | succ i ih =>
      rcases ih with hf | hi
      · exact Or.inl (Subset.antisymm (hsub _) (hf ▸ hmono i))
      rcases progress G he hC hCn (hsub i) (hbig i) ht hg with hf | hp
      · exact Or.inl hf
      right
      have hd : Disjoint (S i) (gain G C (S i) (k^25)) := disjoint_sdiff_self_right.mono_right (filter_subset ..)
      change _ ≤ (S i ∪ _).card
      rw [card_union_of_disjoint hd, Nat.succ_mul]
      exact Nat.add_le_add hi hp
  rcases hil (k^6+1) with h | h
  · exact h
  · have hle := h.trans ((card_le_card (hsub _)).trans hCn)
    rw [Nat.add_mul, one_mul, ← pow_add] at hle
    change k^31 + k^25 ≤ k^31 at hle
    have : 0 < k^25 := pow_pos h0 _
    omega

open Classical in
theorem mem_layer_succ {C : Finset V} {x z : V} {t j : ℕ} (h : z ∈ layer G C x t (j+1)) :
    z ∈ layer G C x t j ∨ t ≤ (nbr G (layer G C x t j) z).card := by
  rcases mem_union.mp h with h|h
  · exact Or.inl h
  · exact Or.inr (mem_filter.mp h).2

end Weighted184.Rough
