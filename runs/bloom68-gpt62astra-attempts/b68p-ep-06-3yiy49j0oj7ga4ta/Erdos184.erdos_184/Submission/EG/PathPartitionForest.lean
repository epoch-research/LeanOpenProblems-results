import Submission.EG.PathPartitionBasic

/-! # The base and leaf cases of the partition induction -/
namespace EG.PathPartition

abbrev graph (E : Edges ℕ) := SimpleGraph.fromEdgeSet (E : Set (Sym2 ℕ))

def Balanced (S : Finset ℕ) (K : Multiset ℕ) := ∀ x ∈ S, 0 < K.count x ∧ K.count x ≤ 2

theorem walk_edges_sub {E : Edges ℕ} {u v : ℕ} (p : (graph E).Walk u v) : p.edges.toFinset ⊆ E := by
  intro e he
  have h := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
  rw [SimpleGraph.edgeSet_fromEdgeSet] at h
  exact h.1

private theorem leaf_from_path {E : Edges ℕ} (ha : (graph E).IsAcyclic)
    {u v : ℕ} (p : (graph E).Walk u v) (hp : p.IsPath) (h0 : ¬p.Nil) :
    ∃ a b, (graph E).Adj a b ∧ ∀ w, (graph E).Adj a w → w = b := by
  by_cases h : ∀ w, (graph E).Adj u w → w = p.snd
  · exact ⟨u, p.snd, p.adj_snd h0, h⟩
  push Not at h
  obtain ⟨w, hw, hne⟩ := h
  have hp' : (p.cons hw.symm).IsPath := hp.cons (fun hmem => hne (ha.eq_snd_of_adj_start hp hw hmem))
  exact leaf_from_path ha (p.cons hw.symm) hp' (by simp)
termination_by E.card - p.length
decreasing_by
  have hlen := Finset.card_le_card (walk_edges_sub (p.cons hw.symm))
  rw [List.toFinset_card_of_nodup hp'.edges_nodup, SimpleGraph.Walk.length_edges] at hlen
  simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega

/-- Any nonempty finite forest has a vertex with exactly one neighbour. -/
theorem leaf_of_forest {S : Finset ℕ} {E : Edges ℕ} (hOn : On E S) (ha : (graph E).IsAcyclic)
    (h : E.Nonempty) : ∃ u v, s(u,v) ∈ E ∧ ∀ w, s(u,w) ∈ E → w = v := by
  obtain ⟨e, he⟩ := h
  induction e using Sym2.inductionOn with | hf a b
  have hab : (graph E).Adj a b := ⟨he, (hOn _ _ he).2.2⟩
  obtain ⟨u, v, huv, hu⟩ := leaf_from_path ha hab.toWalk (by simp [hab.ne]) (by simp)
  exact ⟨u, v, huv.1, fun w hw => hu w ⟨hw, (hOn _ _ hw).2.2⟩⟩

theorem empty_family (S : Finset ℕ) :
    ∃ P, Sound S P ∧ used P = 0 ∧ Balanced S (ends P) := by
  let P : Family := S.val.map fun x => [x]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro l hl; obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hl
    simpa [Valid] using hx
  · simp [P, used, Multiset.bind_map]
  · have h : ends P = S.val + S.val := by
      simp [P, ends, Multiset.bind_map]
      exact (Multiset.bind_singleton S.val id).trans (Multiset.map_id _)
    intro x hx; rw [h, Multiset.count_add, Multiset.count_eq_one_of_mem S.nodup hx]; decide

theorem on_erase_leaf {S : Finset ℕ} {E : Edges ℕ} {u v : ℕ} (hOn : On E S)
    (leaf : ∀ w, s(u,w) ∈ E → w = v) : On (E.erase s(u,v)) (S.erase u) := by
  intro x y h
  obtain ⟨hne, he⟩ := Finset.mem_erase.mp h
  obtain ⟨hx,hy,hxy⟩ := hOn _ _ he
  have hx' : x ≠ u := by rintro rfl; exact hne (by rw [leaf y he])
  have hy' : y ≠ u := by
    intro hh; subst y; have hux : s(u,x) ∈ E := by rwa [Sym2.eq_swap]
    exact hne (by rw [Sym2.eq_swap, leaf x hux])
  exact ⟨Finset.mem_erase.mpr ⟨hx', hx⟩, Finset.mem_erase.mpr ⟨hy', hy⟩, hxy⟩

/-- Restore the leaf `u`. Use a new one-edge path if there is only one end
at `v`; otherwise consume an existing end at `v` by extension. -/
theorem add_leaf {S : Finset ℕ} {E : Edges ℕ} {u v : ℕ} {P : Family}
    (hOn : On E S) (he : s(u,v) ∈ E) (hp : Sound (S.erase u) P)
    (hed : used P = (E.erase s(u,v)).val) (hb : Balanced (S.erase u) (ends P)) :
    ∃ Q, Sound S Q ∧ used Q = E.val ∧ Balanced S (ends Q) := by
  obtain ⟨hu, hv, hne⟩ := hOn _ _ he
  have hv' := Finset.mem_erase.mpr ⟨hne.symm, hv⟩
  have bv := hb v hv'
  have ps := hp.mono (Finset.erase_subset u S)
  have hf : ∀ l ∈ P, u ∉ l := fun l hl h => (Finset.mem_erase.mp ((hp _ hl).2.2 u h)).1 rfl
  have hzero : (ends P).count u = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro h; obtain ⟨p, hP, hpu⟩ := Multiset.mem_bind.mp h
    exact hf p hP (mem_of_mem_tips hpu)
  have es : used P + {s(u,v)} = E.val := by
    rw [hed, Finset.erase_val, add_comm, Multiset.singleton_add, Multiset.cons_erase he]
  by_cases hv1 : (ends P).count v = 1
  · let q := [u,v]
    refine ⟨q ::ₘ P, sound_cons.mpr ⟨by simp [q, Valid, hu, hv, hne], ps⟩, ?_, ?_⟩
    · simpa [q, used, add_comm] using es
    · intro x hx
      simp only [ends, Multiset.cons_bind, q, tips_two, Multiset.count_add] at *
      by_cases hx1 : x = u
      · subst x; simp [hne, hzero]
      by_cases hx2 : x = v
      · subst x; simp [hx1, hv1]
      simpa [Multiset.count_singleton, hx1, hx2] using hb x (Finset.mem_erase.mpr ⟨hx1, hx⟩)
  · obtain ⟨Q, qs, qe, qt⟩ := extend_family ps (Multiset.count_pos.mp bv.1) hu hf
    refine ⟨Q, qs, qe.trans es, ?_⟩
    intro x hx
    have h := congrArg (Multiset.count x) qt
    simp only [Multiset.count_add, Multiset.count_singleton] at h
    by_cases hx1 : x = u
    · subst x; simp [hne, hzero] at h; omega
    by_cases hx2 : x = v
    · subst x; simp [hx1] at h; omega
    have := hb x (Finset.mem_erase.mpr ⟨hx1, hx⟩)
    simp [hx1, hx2] at h; omega

end EG.PathPartition
