import Submission.EG184.Approx184Integration

/-! # Predecessor layers in a cut expander
A fixed predecessor threshold `m` suffices: when both shores are large,
vertices with fewer than `m` predecessors account for at most `nm` cut edges.
The last (small-complement) step follows from minimum degree. -/
open SimpleGraph
open scoped Classical

namespace EG184Work.CFS
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def predSet (z : V) (X : Finset V) := X.filter (G.Adj z)
noncomputable def newLayer (X : Finset V) (m : ℕ) := Xᶜ.filter fun z ↦ m ≤ (predSet G z X).card
noncomputable def layers (m : ℕ) (x : V) : ℕ → Finset V
  | 0 => G.neighborFinset x
  | i+1 => layers m x i ∪ newLayer G (layers m x i) m

omit [Fintype V] in
private theorem cut_le_sum (Y X : Finset V) : (Rel.interedges G.Adj Y X).card ≤
    ∑ z ∈ Y, (predSet G z X).card := by
  rw [Rel.interedges_eq_biUnion]
  refine Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [Finset.card_map]; rfl

private theorem preds_le_neighbors (x : V) (X : Finset V) : predSet G x X ⊆ G.neighborFinset x :=
  fun _ hz ↦ (G.mem_neighborFinset ..).mpr (Finset.mem_filter.mp hz).2

theorem neighbors_of_expansion {s : ℝ} (hc : CutExpansion G s) (hn : 2 ≤ Fintype.card V) (v : V) :
    s ≤ (G.neighborFinset v).card := by
  have h := hc {v}
  have hmin : min ({v}: Finset V).card ({v}ᶜ : Finset V).card = 1 := by
    simp only [Finset.card_singleton, Finset.card_compl]; omega
  rw [hmin, Nat.cast_one, mul_one] at h
  apply h.trans (Nat.cast_le.mpr ?_)
  exact (cut_le_sum G {v} _).trans (by simpa using Finset.card_le_card (preds_le_neighbors G v _))

private theorem cut_le_layers (X : Finset V) (m : ℕ) :
    (Rel.interedges G.Adj X Xᶜ).card ≤ (newLayer G X m).card * Fintype.card V + Fintype.card V * m := by
  let Y := newLayer G X m
  let _ : Std.Symm G.Adj := ⟨fun _ _ ↦ G.adj_symm⟩
  rw [Rel.card_interedges_comm]
  apply (cut_le_sum G Xᶜ X).trans
  calc
    _ ≤ ∑ z ∈ Xᶜ, ((if z ∈ Y then Fintype.card V else 0) + m) := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases h : z ∈ Y
      · simpa only [h, if_true] using (predSet G z X).card_le_univ.trans (Nat.le_add_right _ m)
      · have hl : ¬ m ≤ (predSet G z X).card := fun hm ↦ h (Finset.mem_filter.mpr ⟨hz, hm⟩)
        simp [h]; omega
    _ ≤ _ := by
      have hy : Xᶜ ∩ Y = Y := Finset.inter_eq_right.mpr (Finset.filter_subset ..)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, hy, Finset.sum_const,
        nsmul_eq_mul, Nat.cast_id]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right m Xᶜ.card_le_univ) _

/-- Each step either finishes or adds at least `m` vertices. -/
private theorem advance (X : Finset V) (m : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hc : CutExpansion G s) (hn : 2 ≤ Fintype.card V) (hsize : s ≤ X.card)
    (hm : (m : ℝ) ≤ s/2) (hedge : 2 * (m:ℝ) * Fintype.card V < s*(s/2)) :
    X ∪ newLayer G X m = Finset.univ ∨ m ≤ (newLayer G X m).card := by
  classical
  by_cases hsmall : (Xᶜ.card : ℝ) < s/2
  · left
    apply Finset.eq_univ_of_forall
    intro z
    by_cases hz : z ∈ X
    · exact Finset.mem_union_left _ hz
    · apply Finset.mem_union_right _ <| Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hz, ?_⟩
      have hsub : G.neighborFinset z ⊆ predSet G z X ∪ Xᶜ := by
        intro y hy
        by_cases hyX : y ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyX, (G.mem_neighborFinset ..).mp hy⟩)
        · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hyX)
      have hcard : ((G.neighborFinset z).card : ℝ) ≤ (predSet G z X).card + (Xᶜ.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
      exact_mod_cast (show (m:ℝ) ≤ (predSet G z X).card by linarith [neighbors_of_expansion G hc hn z])
  · right
    by_contra! hbad
    have ha : s / 2 ≤ (min X.card Xᶜ.card : ℕ) := by
      rw [Nat.cast_min]; exact le_min (by linarith) (le_of_not_gt hsmall)
    have hb := (mul_le_mul_of_nonneg_left ha hs).trans (hc X)
    have he : ((Rel.interedges G.Adj X Xᶜ).card : ℝ) ≤
        (newLayer G X m).card * (Fintype.card V : ℝ) + Fintype.card V * (m:ℝ) := by exact_mod_cast cut_le_layers G X m
    have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hbad.le) (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    linarith

/-- At a depth of at most `ceil(n/m)` every vertex has been reached. -/
theorem layers_exhaust (m t : ℕ) {s : ℝ} (hs : 0 ≤ s) (hc : CutExpansion G s)
    (hn : 2 ≤ Fintype.card V) (hm : (m:ℝ) ≤ s/2)
    (hedge : 2 * (m:ℝ) * Fintype.card V < s*(s/2)) (ht : Fintype.card V ≤ t*m) (x : V) :
    layers G m x t = Finset.univ := by
  have hg (i) : s ≤ (layers G m x i).card := by
    induction i with
    | zero => exact neighbors_of_expansion G hc hn x
    | succ i ih => exact ih.trans (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left))
  have hi (i) : layers G m x i = Finset.univ ∨ i * m ≤ (layers G m x i).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rcases ih with h | h
      · left; simp [layers, h]
      · rcases advance G _ m hs hc hn (hg i) hm hedge with hh | hh
        · exact .inl hh
        · right; rw [layers, Finset.card_union_of_disjoint, Nat.succ_mul]
          · exact Nat.add_le_add h hh
          · exact Finset.disjoint_left.mpr fun z hz hz' ↦ Finset.mem_compl.mp (Finset.mem_filter.mp hz').1 hz
  exact (hi t).elim id fun h ↦ Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (ht.trans h))

end EG184Work.CFS
