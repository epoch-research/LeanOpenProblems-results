import Submission.EG.SparseCycles

/-! # A small separator in a graph of bounded circumference

The root-to-tip stack is a simple path (represented in reverse). Think of `T`
as the union of fully explored child branches. Its only possible external
neighbors are recent stack vertices. If there is no side of size `k` through
`2*k` with such a boundary, two small completed collections can be merged and
must still have size below `k`. Maximizing a small collection therefore exhausts
all children. At the empty stack this would exhaust the entire graph.
-/

namespace EG.Sparse

/-- Every neighbor of a vertex of `X` belongs to `X` or to the allowed boundary `B`. -/
def ClosedTo (E : Edges) (X B : VSet) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, s(x,y) ∈ E → y ∈ X ∨ y ∈ B

private theorem ClosedTo.enlarge {E : Edges} {X B B' : VSet} (h : ClosedTo E X B)
    (hs : B ⊆ B') : ClosedTo E X B' := fun _ hx _ he => (h hx he).imp_right (@hs _)

private theorem ClosedTo.union {E : Edges} {T C B : VSet} (ht : ClosedTo E T B)
    (hc : ClosedTo E C B) : ClosedTo E (T ∪ C) B := by
  intro x hx y he
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (ht hx he).imp_left (Finset.mem_union_left _)
  · exact (hc hx he).imp_left (Finset.mem_union_right _)

/-- Removing a completed batch from the unvisited set creates no new boundary
there, since an edge from the batch to an unvisited vertex could not exist. -/
private theorem ClosedTo.remaining {E : Edges} {W T B : VSet} (hw : ClosedTo E W B)
    (ht : ClosedTo E T B) (hd : Disjoint W B) : ClosedTo E (W \ T) B := by
  intro x hx y he
  obtain ⟨hxw, hxt⟩ := Finset.mem_sdiff.mp hx
  refine (hw hxw he).imp_left (fun hy => Finset.mem_sdiff.mpr ⟨hy, ?_⟩)
  intro hyt
  exact (ht hyt (Sym2.eq_swap (a := x) (b := y) ▸ he)).elim hxt (Finset.disjoint_left.mp hd hxw)

private def recent (q : ℕ) (A : List ℕ) : VSet := (A.take q).toFinset

private theorem recent_card (q : ℕ) (A : List ℕ) : (recent q A).card ≤ q :=
  (List.toFinset_card_le (l := A.take q)).trans (by simp)

private theorem recent_subset (q : ℕ) (A : List ℕ) : recent q A ⊆ A.toFinset := by
  exact fun z hz => List.mem_toFinset.mpr (List.take_subset q A (List.mem_toFinset.mp hz))

private theorem recent_push (q x : ℕ) (A : List ℕ) : recent q (x :: A) ⊆ insert x (recent q A) := by
  cases q with
  | zero => simp [recent]
  | succ q =>
    simp only [recent, List.take_succ_cons, List.toFinset_cons]
    apply Finset.insert_subset_insert
    exact fun z hz => List.mem_toFinset.mpr (List.take_subset_take_left A (Nat.le_succ q) (List.mem_toFinset.mp hz))

private def NoMiddle (E : Edges) (S : VSet) (k q : ℕ) : Prop :=
  ∀ T ⊆ S, ∀ B : VSet, B.card ≤ q → ClosedTo E T B → T.card ≤ 2*k → T.card < k

/-- Accumulate completed batches with the *same* boundary. If there is no
middle-sized side, a maximal small batch must already contain every seed. -/
private theorem collect {E : Edges} {S U B : VSet} {k q : ℕ} (hno : NoMiddle E S k q)
    (hs : U ⊆ S) (hb : B.card ≤ q) (hk : 0 < k) (seed : ℕ → Prop)
    (grow : ∀ T ⊆ U, T.card < k → ClosedTo E T B →
      ∀ y ∈ U, seed y → y ∉ T → ∃ C ⊆ U \ T, y ∈ C ∧ C.card < k ∧ ClosedTo E C B) :
    ∃ T ⊆ U, T.card < k ∧ ClosedTo E T B ∧ ∀ y ∈ U, seed y → y ∈ T := by
  classical
  let F := U.powerset.filter fun T => T.card < k ∧ ClosedTo E T B
  have memF {T : VSet} : T ∈ F ↔ T ⊆ U ∧ T.card < k ∧ ClosedTo E T B := by simp [F]
  have h0 : (∅ : VSet) ∈ F := memF.mpr ⟨Finset.empty_subset _, by simpa, by intro x hx; simp at hx⟩
  obtain ⟨T, ht, hmax⟩ := F.exists_max_image Finset.card ⟨_, h0⟩
  obtain ⟨htu, htk, htc⟩ := memF.mp ht
  refine ⟨T, htu, htk, htc, ?_⟩
  intro y hy hseed
  by_contra hyt
  obtain ⟨C, hc, hyc, hck, hcc⟩ := grow T htu htk htc y hy hseed hyt
  have hu := Finset.union_subset htu (hc.trans Finset.sdiff_subset)
  have huc := htc.union hcc
  have huk := hno _ (hu.trans hs) B hb huc ((Finset.card_union_le T C).trans (by omega))
  have hle := hmax _ (memF.mpr ⟨hu, huk, huc⟩)
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_union_left (s₂ := C))).mpr
    ⟨y, Finset.mem_union_right _ hyc, hyt⟩)
  omega

/-- Explore from `x` into `W` with ancestor stack `A`. Unless a balanced side
already exists, this entire branch finishes small and closed to `recent q A`.
The recursion is on the number of available vertices, not the path length. -/
private theorem explore {E : Edges} {S : VSet} {k q : ℕ} (hc : ShortCycles E q)
    (hq : 2 ≤ q) (hk : 0 < k) (hno : NoMiddle E S k q)
    (W : VSet) (x : ℕ) (A : List ℕ) (hs : W ⊆ S) (hx : x ∈ W)
    (hd : Disjoint W A.toFinset) (hw : ClosedTo E W A.toFinset)
    (hn : (x :: A).Nodup) (hl : Linked E (x :: A)) :
    ∃ C ⊆ W, x ∈ C ∧ C.card < k ∧ ClosedTo E C (recent q A) := by
  let U := W.erase x
  let B := recent q (x :: A)
  have hu : U ⊆ W := Finset.erase_subset _ _
  have hd' : Disjoint U (x :: A).toFinset := by
    apply Finset.disjoint_left.mpr
    intro z hz ha
    obtain ⟨hzx, hzw⟩ := Finset.mem_erase.mp hz
    rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl | ha
    · exact hzx rfl
    · exact Finset.disjoint_left.mp hd hzw (List.mem_toFinset.mpr ha)
  have hw' : ClosedTo E U (x :: A).toFinset := by
    intro z hz t he
    rcases hw (hu hz) he with ht | ht
    · by_cases htx : t = x
      · simp [htx]
      · exact .inl (Finset.mem_erase.mpr ⟨htx, ht⟩)
    · exact .inr (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp ht)))
  obtain ⟨T, ht, htk, htc, hseeds⟩ := collect hno (hu.trans hs) (B := B)
    (recent_card _ _) hk (fun y => s(x,y) ∈ E) (by
      intro T _ _ htc y hy hxy hyt
      have hy' : y ∈ U \ T := Finset.mem_sdiff.mpr ⟨hy, hyt⟩
      have hd'' : Disjoint (U \ T) (x :: A).toFinset := hd'.mono_left Finset.sdiff_subset
      have hw'' := hw'.remaining (htc.enlarge (recent_subset _ _)) hd'
      have hn' := List.nodup_cons.mpr ⟨fun h => Finset.disjoint_left.mp hd' hy (List.mem_toFinset.mpr h), hn⟩
      have hl' := List.isChain_cons_cons.mpr ⟨Sym2.eq_swap (a := x) (b := y) ▸ hxy, hl⟩
      exact explore hc hq hk hno (U \ T) y (x :: A) (Finset.sdiff_subset.trans (hu.trans hs))
        hy' hd'' hw'' hn' hl')
  have hsub := Finset.insert_subset hx (ht.trans hu)
  have hclosed : ClosedTo E (insert x T) (recent q A) := by
    intro z hz y he
    rcases Finset.mem_insert.mp hz with hzx | hz
    · subst z
      rcases hw hx he with hy | hy
      · by_cases hyx : y = x
        · simp [hyx]
        · exact .inl (Finset.mem_insert_of_mem (hseeds y (Finset.mem_erase.mpr ⟨hyx, hy⟩) he))
      · exact .inr (List.mem_toFinset.mpr (stack_chord hc hq hn hl (List.mem_toFinset.mp hy) he))
    · rcases htc hz he with hy | hy
      · exact .inl (Finset.mem_insert_of_mem hy)
      · rcases Finset.mem_insert.mp (recent_push q x A hy) with rfl | hy
        · exact .inl (Finset.mem_insert_self ..)
        · exact .inr hy
  exact ⟨_, hsub, Finset.mem_insert_self .., hno _ (hsub.trans hs) _ (recent_card _ _) hclosed
    ((Finset.card_insert_le _ _).trans (by omega)), hclosed⟩
termination_by W.card
decreasing_by exact (Finset.card_le_card Finset.sdiff_subset).trans_lt (Finset.card_erase_lt_of_mem hx)

/-- For any target `1 ≤ k ≤ |S|` a graph of circumference at most `q` has a
side of order between `k` and `2*k` whose external neighbors fit in `q` vertices. -/
theorem balanced_side {E : Edges} {S : VSet} {k q : ℕ} (hg : On S E) (hc : ShortCycles E q)
    (hq : 2 ≤ q) (hk : 0 < k) (hks : k ≤ S.card) :
    ∃ X B : VSet, X ⊆ S ∧ B ⊆ S ∧ k ≤ X.card ∧ X.card ≤ 2*k ∧ B.card ≤ q ∧ ClosedTo E X B := by
  classical
  by_contra hbad
  have hno : NoMiddle E S k q := by
    intro T ht B hb hc' hbig
    by_contra! hsmall
    exact hbad ⟨T, B ∩ S, ht, Finset.inter_subset_right, hsmall, hbig,
      (Finset.card_le_card Finset.inter_subset_left).trans hb,
      fun _ hx _ he => (hc' hx he).imp_right (fun hy => Finset.mem_inter.mpr ⟨hy, (hg he).2.1⟩)⟩
  have hw : ClosedTo E S ∅ := fun _ _ _ he => .inl (hg he).2.1
  obtain ⟨T, _, htk, _, hall⟩ := collect hno (Finset.Subset.refl S) (B := ∅) (by simp) hk
    (fun _ => True) (by
      intro T _ _ ht y hy _ hyt
      have hw' := hw.remaining ht (by simp)
      simpa [recent] using explore hc hq hk hno (S \ T) y [] Finset.sdiff_subset
        (Finset.mem_sdiff.mpr ⟨hy, hyt⟩) (by simp) (by simpa using hw') (by simp) (.singleton _))
  have hst : S ⊆ T := fun y hy => hall y hy trivial
  exact (Nat.not_lt_of_le (hks.trans (Finset.card_le_card hst))) htk

/-- A split copies at most `q` vertices and assigns each edge to exactly one
child, including edges internal to the separator. Both children retain the
original labels and have at least one quarter of the parent order. -/
structure Split (S : VSet) (E : Edges) (q : ℕ) where
  left : VSet
  right : VSet
  leftEdges : Edges
  rightEdges : Edges
  leftSub : left ⊆ S
  rightSub : right ⊆ S
  leftOn : On left leftEdges
  rightOn : On right rightEdges
  leftEdgesSub : leftEdges ⊆ E
  rightEdgesSub : rightEdges ⊆ E
  edges_add : leftEdges.val + rightEdges.val = E.val
  left_lower : S.card ≤ 4 * left.card
  right_lower : S.card ≤ 4 * right.card
  left_lt : left.card < S.card
  right_lt : right.card < S.card
  total_le : left.card + right.card ≤ S.card + q

private theorem in_inside {E : Edges} {R : VSet} {x y : ℕ} :
    s(x,y) ∈ inside E R ↔ s(x,y) ∈ E ∧ x ∈ R ∧ y ∈ R := by
  classical
  simp [inside]

/-- The one-step balanced separator, including an exact edge assignment. -/
theorem balanced_split {S : VSet} {E : Edges} {q : ℕ} (hg : On S E) (hc : ShortCycles E q)
    (hq : 2 ≤ q) (hqs : 8*q ≤ S.card) : Nonempty (Split S E q) := by
  classical
  let k := (S.card + 3)/4
  have hk : 0 < k := by dsimp [k]; omega
  have hks : k ≤ S.card := by dsimp [k]; omega
  obtain ⟨X, B, hx, hb, hkx, hxk, hbq, hcl⟩ := balanced_side hg hc hq hk hks
  let L := X ∪ B
  let R := S \ X
  let F := inside E R
  have hL : L ⊆ S := Finset.union_subset hx hb
  have hR : R ⊆ S := Finset.sdiff_subset
  have hcardL := Finset.card_union_le X B
  have hcardR := Finset.card_sdiff_add_card_eq_card hx
  have hxL : X ⊆ L := Finset.subset_union_left
  have hreach {x y : ℕ} (h : x ∈ X) (he : s(x,y) ∈ E) : y ∈ L := Finset.mem_union.mpr (hcl h he)
  have hf : F ⊆ E := Finset.filter_subset ..
  have honR : On R F := by
    intro x y h
    obtain ⟨he, hxr, hyr⟩ := in_inside.mp h
    exact ⟨hxr, hyr, (hg he).2.2⟩
  have honL : On L (E \ F) := by
    intro x y h
    obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hxS, hyS, hn⟩ := hg he
    by_cases hxX : x ∈ X
    · exact ⟨hxL hxX, hreach hxX he, hn⟩
    · have hyX : y ∈ X := by
        by_contra hyX
        exact hnot (in_inside.mpr ⟨he, Finset.mem_sdiff.mpr ⟨hxS, hxX⟩, Finset.mem_sdiff.mpr ⟨hyS, hyX⟩⟩)
      exact ⟨hreach hyX (Sym2.eq_swap (a := x) (b := y) ▸ he), hxL hyX, hn⟩
  refine ⟨⟨L, R, E \ F, F, hL, hR, honL, honR, Finset.sdiff_subset, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact tsub_add_cancel_of_le (Finset.val_le_iff.mpr hf)
  all_goals
    have hxl := Finset.card_le_card hxL
    dsimp only [R, L, k] at *
    omega

end EG.Sparse
