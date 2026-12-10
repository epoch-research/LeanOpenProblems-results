import FormalConjecturesUtil

/-! Matching augmentation and the last-vertex link of a shifted family. -/

namespace Erdos1020Support

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A disjoint family can be enlarged by one distinct fresh vertex per edge, whenever
there are enough vertices outside its union. -/
theorem augment_pairwiseDisjoint (M : Finset (Finset α))
    (hM : (M : Set (Finset α)).PairwiseDisjoint id)
    (hsize : M.card ≤ Fintype.card α - ∑ e ∈ M, e.card) :
    ∃ N : Finset (Finset α), N.card = M.card ∧
      (N : Set (Finset α)).PairwiseDisjoint id ∧
      ∀ t ∈ N, ∃ s ∈ M, ∃ x ∉ M.biUnion id, t = insert x s := by
  classical
  let U := M.biUnion id
  have hU : U.card = ∑ e ∈ M, e.card := Finset.card_biUnion hM
  have hbound : Fintype.card ↥M ≤ (Finset.univ \ U).card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hU]
    exact hsize
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset hbound
  have hgU (s : ↥M) : g s ∉ U := by
    exact (Finset.mem_sdiff.mp (hg ⟨s, rfl⟩)).2
  have hgne (s t : ↥M) : g s ∉ t.val := by
    intro h
    exact hgU s (Finset.mem_biUnion.mpr ⟨t.val, t.prop, h⟩)
  let edge (s : ↥M) := insert (g s) s.val
  have hedge_inj : Function.Injective edge := by
    intro s t hst
    have hx : g s ∈ insert (g t) t.val := by
      change g s ∈ edge t
      rw [← hst]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx with h | h
    · exact g.injective h
    · exact False.elim (hgne s t h)
  have hedge_disj (s t : ↥M) (hst : s ≠ t) : Disjoint (edge s) (edge t) := by
    change Disjoint (insert (g s) s.val) (insert (g t) t.val)
    apply Finset.disjoint_insert_left.mpr
    constructor
    · simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hst (g.injective h), hgne s t⟩
    · apply Finset.disjoint_insert_right.mpr
      refine ⟨hgne t s, hM s.prop t.prop ?_⟩
      intro h
      exact hst (Subtype.ext h)
  refine ⟨Finset.univ.image edge, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_coe]
  · intro e he f hf hef
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
    apply hedge_disj
    intro hst
    exact hef (congrArg edge hst)
  · intro e he
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨s.val, s.prop, g s, hgU s, rfl⟩

/-- A finite family is `k`-matching-free if no `k` of its edges are pairwise disjoint. -/
def MatchingFree (F : Finset (Finset α)) (k : ℕ) : Prop :=
  ¬ ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset α)).PairwiseDisjoint id

/-- The link at a vertex, as a family of finite sets. -/
def vertexLink (F : Finset (Finset α)) (v : α) : Finset (Finset α) :=
  (F.filter fun e => v ∈ e).image fun e => e.erase v

@[simp] theorem mem_vertexLink {F : Finset (Finset α)} {v : α} {s : Finset α} :
    s ∈ vertexLink F v ↔ v ∉ s ∧ insert v s ∈ F := by
  constructor
  · intro hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
    exact ⟨by simp, by simpa [Finset.insert_erase hve]⟩
  · rintro ⟨hvs, hsF⟩
    apply Finset.mem_image.mpr
    exact ⟨insert v s, Finset.mem_filter.mpr ⟨hsF, Finset.mem_insert_self _ _⟩,
      Finset.erase_insert hvs⟩

/-- Links retain matching-freeness when every link edge can be completed using any fresh vertex. -/
theorem matchingFree_vertexLink_of_extension (F : Finset (Finset α)) (v : α)
    {r k : ℕ} (hr : 0 < r) (hcard : r * k ≤ Fintype.card α)
    (huni : ∀ e ∈ F, e.card = r) (hfree : MatchingFree F k)
    (hext : ∀ s ∈ vertexLink F v, ∀ x ∉ s, insert x s ∈ F) :
    MatchingFree (vertexLink F v) k := by
  rintro ⟨M, hMF, hMk, hM⟩
  have huniM : ∀ s ∈ M, s.card = r - 1 := by
    intro s hs
    obtain ⟨hvs, hsF⟩ := mem_vertexLink.mp (hMF hs)
    have h := huni (insert v s) hsF
    rw [Finset.card_insert_of_notMem hvs] at h
    omega
  have hsum : ∑ s ∈ M, s.card = k * (r - 1) := by
    rw [Finset.sum_const_nat huniM, hMk]
  have hproduct : k * (r - 1) + k = r * k := by
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
    nlinarith
  have hsize : M.card ≤ Fintype.card α - ∑ s ∈ M, s.card := by
    rw [hMk, hsum]
    omega
  obtain ⟨N, hNcard, hNdisj, hNext⟩ := augment_pairwiseDisjoint M hM hsize
  apply hfree
  refine ⟨N, ?_, hNcard.trans hMk, hNdisj⟩
  intro t ht
  obtain ⟨s, hs, x, hx, rfl⟩ := hNext t ht
  exact hext s (hMF hs) x (fun hxs => hx (Finset.mem_biUnion.mpr ⟨s, hs, hxs⟩))

/-- Usual left-compression of a uniform set family. -/
def LeftCompressed {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ F, ∀ i j : Fin n, i < j → j ∈ e → i ∉ e → insert i (e.erase j) ∈ F

/-- The last-vertex link in a left-compressed family has no larger matching number,
provided the ambient set has space for the putative full matching. -/
theorem matchingFree_last_vertexLink {n r k : ℕ}
    (F : Finset (Finset (Fin (n + 1)))) (hr : 0 < r) (hcard : r * k ≤ n + 1)
    (huni : ∀ e ∈ F, e.card = r) (hfree : MatchingFree F k)
    (hshift : LeftCompressed F) : MatchingFree (vertexLink F (Fin.last n)) k := by
  apply matchingFree_vertexLink_of_extension F (Fin.last n) hr
    (by simpa using hcard) huni hfree
  intro s hs x hxs
  obtain ⟨hvs, hsF⟩ := mem_vertexLink.mp hs
  by_cases hx : x = Fin.last n
  · simpa [hx] using hsF
  · have hlt : x < Fin.last n := by
      exact lt_of_le_of_ne (Fin.le_last x) hx
    have h := hshift (insert (Fin.last n) s) hsF x (Fin.last n) hlt
      (Finset.mem_insert_self _ _) (by simp [hx, hxs])
    simpa [Finset.erase_insert hvs] using h

end Erdos1020Support
