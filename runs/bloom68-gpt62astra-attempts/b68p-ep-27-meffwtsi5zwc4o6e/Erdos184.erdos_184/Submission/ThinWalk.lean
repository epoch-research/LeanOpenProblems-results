import Submission.ThinBasic

/-! Opening a long cycle, concatenation without repeated vertices, and a
subadditive account for the portion of a walk on reserve vertices. -/
namespace EG.Thin
open SimpleGraph

abbrev vs {a c : ℕ} (p : Full.Walk a c) := p.support.toFinset
abbrev es {a c : ℕ} (p : Full.Walk a c) := p.edges.toFinset

lemma vs_append {a c d : ℕ} (p : Full.Walk a c) (q : Full.Walk c d) : vs (p.append q) = vs p ∪ vs q := by
  ext; simp [vs, Walk.mem_support_append_iff]
lemma es_append {a c d : ℕ} (p : Full.Walk a c) (q : Full.Walk c d) : es (p.append q) = es p ∪ es q := by
  simp [es, Walk.edges_append]
lemma len_lt {a c : ℕ} {p : Full.Walk a c} (hp : p.IsPath) {S : VS} (hv : vs p ⊆ S) : p.length < S.card := by
  simpa [vs, List.toFinset_card_of_nodup hp.support_nodup, Nat.succ_le_iff] using Finset.card_le_card hv
lemma vs_eq_verts {a c : ℕ} {p : Full.Walk a c} (hn : ¬p.Nil) : vs p = verts (es p) := by
  ext; simp [vs, verts, es, Walk.mem_support_iff_exists_mem_edges_of_not_nil hn]

lemma joinPaths {a c d : ℕ} {p : Full.Walk a c} {q : Full.Walk c d} (hp : p.IsPath) (hq : q.IsPath)
    (hi : ∀ z ∈ vs p, z ∈ vs q → z = c) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']; refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  have hn := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at hn
  intro z hz hz'; exact hn.1 ((hi z (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr (List.mem_of_mem_tail hz'))) ▸ hz')

lemma closePaths {a c : ℕ} {p : Full.Walk a c} {q : Full.Walk c a} (hp : p.IsPath) (hq : q.IsPath)
    (hl : 1 < p.length) (hi : ∀ z ∈ vs p, z ∈ vs q → z = a ∨ z = c) : (p.append q).IsCycle := by
  apply hp.isCycle_append hq _ (Or.inl hl)
  have hn := hp.support_nodup; have hm := hq.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hn
  rw [← q.cons_tail_support, List.nodup_cons] at hm
  intro z hz hz'
  rcases hi z (List.mem_toFinset.mpr (List.mem_of_mem_tail hz)) (List.mem_toFinset.mpr (List.mem_of_mem_tail hz')) with h | h
  · exact hn.1 (h ▸ hz)
  · exact hm.1 (h ▸ hz')

lemma dense_path {S T : VS} {R : ES} {L : ℕ} (hv : Valid S R) (ht : T ⊆ S) (hL : 3 ≤ L)
    (hc : S.card * (16*L) < (onV R T).card) :
    ∃ (a c : ℕ) (p : Full.Walk a c), p.IsPath ∧ L ≤ p.length ∧ vs p ⊆ T ∧ es p ⊆ R := by
  have hn : ¬ NoLongCycle (onV R T) L := by
    intro h; exact hc.not_ge ((short_sparse (onV_valid hv T) h hL).trans (Nat.mul_le_mul_right _ (Finset.card_le_card ht)))
  unfold NoLongCycle at hn; push Not at hn
  obtain ⟨C, hC, ⟨a, p, hp, rfl⟩, hlen⟩ := hn
  cases p with
  | nil => exact (hp.not_nil (by simp)).elim
  | cons e q =>
    have hq := ((Walk.cons_isCycle_iff q e).mp hp).1
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges, Walk.length_cons] at hlen
    have hsub : es q ⊆ onV R T := fun f hf ↦ hC (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hf)))
    refine ⟨_, _, q, hq, by omega, ?_, hsub.trans (onV_sub ..)⟩
    rw [vs_eq_verts (by simp only [← Walk.length_eq_zero_iff]; omega)]
    exact (validSub (onV_valid hv T) hsub).1

/-- Both the vertices forbidden to later links and the spent reserve edges
are paid from the same walk account. -/
def mass (U : VS) {a c : ℕ} (p : Full.Walk a c) : ℕ :=
  (vs p ∩ U).card + (atV (es p) U).card

lemma mass_append (U : VS) {a c d : ℕ} (p : Full.Walk a c) (q : Full.Walk c d) :
    mass U (p.append q) ≤ mass U p + mass U q := by
  simp only [mass, vs_append, es_append, Finset.union_inter_distrib_right, atV_union]
  have := Finset.card_union_le (vs p ∩ U) (vs q ∩ U)
  have := Finset.card_union_le (atV (es p) U) (atV (es q) U); omega

lemma mass_le (U : VS) {a c : ℕ} (p : Full.Walk a c) : mass U p ≤ 2*p.length+1 := by
  have hv := (Finset.card_le_card (Finset.inter_subset_left (s₁ := vs p) (s₂ := U))).trans (List.toFinset_card_le _)
  have he := (Finset.card_filter_le (es p) (fun e ↦ ∃ z ∈ U, z ∈ e)).trans (List.toFinset_card_le _)
  rw [Walk.length_support] at hv; rw [Walk.length_edges] at he; change (atV (es p) U).card ≤ _ at he
  unfold mass; omega

lemma mass_zero {U : VS} {a c : ℕ} {p : Full.Walk a c} (h : Disjoint (vs p) U) : mass U p = 0 := by
  have hh : atV (es p) U = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he
    obtain ⟨he, z, hz, hze⟩ := Finset.mem_filter.mp he
    exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) hze)) hz
  simp [mass, Finset.disjoint_iff_inter_eq_empty.mp h, hh]

end EG.Thin
