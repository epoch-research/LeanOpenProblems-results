import Submission.Chain

/-! The dimension of a tuple depends only on the set of its entries.
Diminishing returns for single coordinates follows by pulling tests back
along a reindexing; in particular this defines a polymatroid. -/

namespace EP713
open Filter Finset
open scoped Classical

lemma pts_factor {V : Type} {m n : ℕ} {a : Fin m → V} {b : Fin n → V} (h : pts a ⊆ pts b) :
    ∃ f : Fin m → Fin n, a = b ∘ f := by
  have h' (i : Fin m) : ∃ j, b j = a i := mem_pts.mp (h (mem_pts.mpr ⟨i,rfl⟩))
  choose f hf using h'
  exact ⟨f,funext fun i => (hf i).symm⟩

namespace Tower
variable (T : Tower) {m n : ℕ} {a : Fin m → T.Point} {b : Fin n → T.Point}

lemma sat_pull (a : Fin n → T.Point) (f : Fin m → Fin n) (R : Test m) :
    T.Sat (.pull f R) a ↔ T.Sat R (a ∘ f) := by
  simp only [Sat, eval, mem_filter, mem_univ, true_and]
  rfl

lemma twin_pull {a b : Fin n → T.Point} (h : T.Twin a b) (f : Fin m → Fin n) :
    T.Twin (a ∘ f) (b ∘ f) := by
  intro R
  rw [← T.sat_pull, ← T.sat_pull]
  exact h _

lemma twin_dim {a b : Fin n → T.Point} (h : T.Twin a b) : T.dim a = T.dim b := by
  unfold dim bd
  simp_rw [show ∀ R, T.Sat R a ↔ T.Sat R b from h]

lemma twin_eq {a b : Fin n → T.Point} (h : T.Twin a b) (j l : Fin n) :
    a j = a l ↔ b j = b l := by
  let f : Fin 2 → Fin n := ![j,l]
  have g := T.twin_pull h f .eq
  simp only [Sat, eval, mem_filter, mem_univ, true_and] at g
  rw [T.eq_iff, T.eq_iff]
  exact g

lemma twin_adj {a b : Fin n → T.Point} (h : T.Twin a b) (j l : Fin n) :
    T.graph.Adj (a j) (a l) ↔ T.graph.Adj (b j) (b l) := by
  let f : Fin 2 → Fin n := ![j,l]
  have g := T.twin_pull h f .inc
  simp only [Sat, eval, mem_filter, mem_univ, true_and] at g
  exact g

lemma dim_mono (h : pts a ⊆ pts b) : T.dim a ≤ T.dim b := by
  obtain ⟨f,rfl⟩ := pts_factor h
  by_contra! hn
  obtain ⟨r,hr,hr'⟩ := exists_between hn
  obtain ⟨R,hs,hh⟩ := T.bd_of_lt hr
  apply hr'.not_ge
  apply T.dim_le
  refine ⟨.push f R, ?_, ?_⟩
  · apply Eventually.mono hs
    intro i hi
    rw [eval]
    exact mem_image.mpr ⟨_,hi,rfl⟩
  · refine Eventually.mono hh (fun i hi => ?_)
    simp only [eval]
    exact (Nat.cast_le.mpr card_image_le).trans hi

lemma sd_anti (x : T.Point) (h : pts a ⊆ pts b) : T.sd x b ≤ T.sd x a := by
  obtain ⟨f,rfl⟩ := pts_factor h
  by_contra! hn
  obtain ⟨r,hr,hr'⟩ := exists_between hn
  obtain ⟨R,hs,hh⟩ := T.sb_of_lt hr
  let f' : Fin (m+1) → Fin (n+1) := vect 0 (Fin.succ ∘ f)
  have comp {Y : Type} (a : Fin n → Y) (y : Y) :
      (vect y a) ∘ f' = vect y (a ∘ f) := by
    ext i : 1
    cases i using Fin.cases <;> rfl
  apply hr'.not_ge
  apply T.sd_le
  refine ⟨.pull f' R, (T.sat_pull ..).mpr (by rw [comp]; exact hs), ?_⟩
  have near_eq (i : ℕ) : T.near b (.pull f' R) i = T.near (b ∘ f) R i := by
    ext y
    simp only [near, slice, mem_filter, mem_univ, true_and, eval, comp]
    rfl
  simp_rw [sizeAtMost, near_eq]
  exact hh

lemma rank_pts (a : Fin n → T.Point) : T.rank (pts a) = T.dim a := by
  apply le_antisymm
  · exact T.dim_mono (a:=listing (pts a)) (by rw [pts_listing])
  · exact T.dim_mono (b:=listing (pts a)) (by rw [pts_listing])

lemma rank_insert_pts (a : Fin n → T.Point) (x : T.Point) :
    T.rank (insert x (pts a)) = T.rank (pts a) + T.sd x a := by
  rw [← pts_vect, T.rank_pts, T.rank_pts, T.dim_chain]

lemma rank_insert (A : Finset T.Point) (x : T.Point) :
    T.rank (insert x A) = T.rank A + T.sd x (listing A) := by
  simpa only [pts_listing] using T.rank_insert_pts (listing A) x

lemma rank_mono {A B : Finset T.Point} (h : A ⊆ B) : T.rank A ≤ T.rank B :=
  T.dim_mono (a:=listing A) (b:=listing B) (by simpa only [pts_listing])

lemma rank_dr (x : T.Point) {A B : Finset T.Point} (h : A ⊆ B) :
    T.rank (insert x B) - T.rank B ≤ T.rank (insert x A) - T.rank A := by
  rw [T.rank_insert B, T.rank_insert A, add_sub_cancel_left, add_sub_cancel_left]
  exact T.sd_anti _ (by simpa only [pts_listing])

private lemma submod_aux (A B S : Finset T.Point) (h : A ⊆ B) :
    T.rank (S ∪ B) + T.rank A ≤ T.rank (S ∪ A) + T.rank B := by
  induction S using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert x S _ ih =>
    rw [insert_union, insert_union]
    have : S ∪ A ⊆ S ∪ B := union_subset_union_right h
    linarith only [ih, T.rank_dr x this]

lemma rank_isDim : IsDim T.rank := by
  refine ⟨?_, T.rank_mono, ?_⟩
  · refine le_antisymm ?_ (T.dim_nonneg (listing ∅))
    exact (T.dim_le_top (listing ∅)).trans (by simp)
  · intro A B
    simpa only [Finset.union_eq_left.mpr (Finset.inter_subset_left (s₂:=B))] using T.submod_aux (A ∩ B) B A inter_subset_right

lemma rank_vertex (v : T.Point) : T.rank {v} ≤ 2 :=
  (T.dim_le_top (listing {v})).trans (by simp)

lemma rank_inc {x y : T.Point} (h : T.graph.Adj x y) : T.rank {x,y} ≤ T.rank {x} + 1 := by
  have hsd : T.sd y (fun _ : Fin 1 => x) ≤ 1 := by
    by_contra! hn
    obtain ⟨r, hr, ht⟩ := exists_between hn
    apply ht.not_ge
    apply T.sd_le
    refine ⟨.inc, ?_, ?_⟩
    · apply Eventually.mono h
      intro i hi
      rw [eval, mem_filter]
      exact ⟨mem_univ _, hi.symm⟩
    · apply Eventually.mono ((T.degree _ hr).filter_mono Nat.hyperfilter_le_atTop)
      intro i hi
      refine le_trans ?_ (hi (T.atSite x i))
      apply Nat.cast_le.mpr
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply card_le_card
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      simp only [near, slice, mem_filter, mem_univ, true_and, eval] at hz
      exact hz.symm
  have heq : pts (fun _ : Fin 1 => x) = {x} := by ext; simp [eq_comm]
  rw [Finset.pair_comm, ← heq, T.rank_insert_pts]
  exact add_le_add_right hsd _

end Tower
end EP713
