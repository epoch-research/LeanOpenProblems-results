import Submission.SparseGroupsColor

/-! # Grouping by the two ordered endpoint classes

Only diagonal fibers can contain a two-edge rod. Their extra color cost
is proportional to the size of the common class, charged just once.
-/

namespace EG.Route.SparseGroups

variable {V : Type*} [DecidableEq V] {W X : Finset V} {P : Finset (Finset V)}
  {F : ES V} {ps : List (Rod V)} {d : ℕ}

/-- Within a single class both ends can already be joined. In the other
case all rods are single edges, with the same ordered class pair. -/
def Pattern (P : Finset (Finset V)) (b : Batch V) : Prop :=
  (∃ C ∈ P, ∀ p ∈ b, p.a ∈ C ∧ p.z ∈ C) ∨
    ∃ C ∈ P, ∃ D ∈ P, ∀ p ∈ b, p.a ∈ C ∧ p.z ∈ D ∧ p.mid = []

omit [DecidableEq V] in
private theorem pattern_sublist {b c : Batch V} (hb : Pattern P b) (hs : c.Sublist b) : Pattern P c := by
  rcases hb with ⟨C, hC, hr⟩ | ⟨C, hC, D, hD, hr⟩
  · exact Or.inl ⟨C, hC, fun p hp => hr p (hs.subset hp)⟩
  · exact Or.inr ⟨C, hC, D, hD, fun p hp => hr p (hs.subset hp)⟩

private def key (P : Finset (Finset V)) (p : Rod V) :=
  (Classes.classOf P p.a, Classes.classOf P p.z)

private def palette (d : ℕ) (k : Finset V × Finset V) :=
  (if k.1 = k.2 then 3*k.1.card else 0) + (3*d + 1)

private theorem endpoint_count (v : V) (l : List (Rod V)) :
    (l.filter (fun p => decide (v ∈ p.ends))).length ≤ (l.flatMap Rod.ends).count v := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.count_append]
    by_cases hv : v ∈ p.ends
    · rw [List.filter_cons_of_pos (by simpa using hv), List.length_cons]
      have := List.count_pos_iff.mpr hv
      omega
    · rw [List.filter_cons_of_neg (by simpa using hv)]; omega

omit [DecidableEq V] in
private theorem has_edge (p : Rod V) : ∃ e, e ∈ p.edgeList := by
  cases hm : p.mid with
  | nil => exact ⟨s(p.a,p.z), by simp [Rod.edgeList, Rod.word, hm, links]⟩
  | cons v vs => exact ⟨s(p.a,v), by simp [Rod.edgeList, Rod.word, hm, links]⟩

omit [DecidableEq V] in
theorem rods_length (l : List (Rod V)) : l.length ≤ (l.flatMap Rod.edgeList).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨e, he⟩ := has_edge p
    have hp : 0 < p.edgeList.length := List.length_pos_iff.mpr (fun h => by simp [h] at he)
    simp only [List.length_cons, List.flatMap_cons, List.length_append]; omega

private theorem rods_nodup (h : ShortRods W F P ps d) : ps.Nodup := by
  have hn := h.partition.symm.nodup F.nodup_toList
  apply (List.nodup_flatMap.mp hn).2.imp
  intro p q hd he
  subst q
  obtain ⟨e, hm⟩ := has_edge p
  exact hd hm hm

private theorem end_classes (h : ShortRods W F P ps d) (hWX : W ⊆ X)
    (hP : Classes.IsPartitionOf X P) {p : Rod V} (hp : p ∈ ps) :
    key P p ∈ P ×ˢ P ∧ p.a ∈ (key P p).1 ∧ p.z ∈ (key P p).2 := by
  obtain ⟨hC, ha⟩ := hP.classOf_spec (hWX (h.supported p hp p.a (.head _)))
  obtain ⟨hD, hz⟩ := hP.classOf_spec (hWX (h.supported p hp p.z (by simp [Rod.word])))
  exact ⟨Finset.mem_product.mpr ⟨hC,hD⟩, ha, hz⟩

private theorem fiber_rows (h : ShortRods W F P ps d) (hWX : W ⊆ X)
    (hP : Classes.IsPartitionOf X P) (k : Finset V × Finset V) (hk : k ∈ P ×ˢ P) :
    ∃ rs : Jobs V, rs.flatten.Perm (ps.toFinset.filter (fun p => key P p = k)).toList ∧
      rs.length ≤ palette d k ∧ ∀ b ∈ rs, (b.flatMap Rod.word).Nodup ∧ Pattern P b := by
  rcases k with ⟨C, D⟩
  obtain ⟨hC, hD⟩ := Finset.mem_product.mp hk
  let s := ps.toFinset.filter (fun p => key P p = (C,D))
  have mem {p : Rod V} (hp : p ∈ s) : p ∈ ps ∧ p.a ∈ C ∧ p.z ∈ D := by
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    have hm' := List.mem_toFinset.mp hm
    have ends := (end_classes h hWX hP hm').2
    rw [he] at ends
    exact ⟨hm', ends⟩
  have hedge (v : V) : (ps.filter (fun p => decide (v ∈ p.ends))).toFinset.card ≤ d :=
    (List.toFinset_card_le _).trans ((endpoint_count v ps).trans (h.load v))
  have simple (p) (hp : p ∈ s) := h.simple p (mem hp).1
  by_cases hCD : C = D
  · subst D
    have load (v : V) : (s.filter (fun p => v ∈ p.word)).card ≤ C.card + d := by
      let ends := (ps.filter (fun p => decide (v ∈ p.ends))).toFinset
      let mids := (ps.filter (fun p => decide (p.a ∈ C ∧ v ∈ p.mid))).toFinset
      have sub : s.filter (fun p => v ∈ p.word) ⊆ mids ∪ ends := by
        intro p hp
        obtain ⟨hs, hv⟩ := Finset.mem_filter.mp hp
        obtain ⟨hm, ha, _⟩ := mem hs
        by_cases hv' : v ∈ p.mid
        · exact Finset.mem_union_left _ (by simp [mids, hm, ha, hv'])
        · have hve : v ∈ p.ends := by simpa [Rod.word, Rod.ends, hv'] using hv
          exact Finset.mem_union_right _ (by simp [ends, hm, hve])
      exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add
        ((List.toFinset_card_le _).trans (h.centers C hC v)) (hedge v)))
    have width (p) (hp : p ∈ s) : p.word.length ≤ 3 := by
      have := h.short p (mem hp).1
      simp only [Rod.word, List.length_cons, List.length_append, List.length_nil]; omega
    obtain ⟨rs, hr, hl, hv⟩ := color_rows Rod.word s 3 (C.card + d) simple width load
    refine ⟨rs, hr, by simpa [palette, Nat.mul_add, Nat.add_assoc] using hl, ?_⟩
    intro b hb
    obtain ⟨hn, hs⟩ := hv b hb
    exact ⟨hn, Or.inl ⟨C, hC, fun p hp => (mem (hs p hp)).2⟩⟩
  · have single {p : Rod V} (hp : p ∈ s) : p.mid = [] := by
      by_contra hmid
      obtain ⟨hm, ha, hz⟩ := mem hp
      obtain ⟨T, hT, haT, hzT⟩ := h.same p hm hmid
      exact hCD (((hP.classOf_eq hC ha).symm.trans (hP.classOf_eq hT haT)).trans
        ((hP.classOf_eq hT hzT).symm.trans (hP.classOf_eq hD hz)))
    have load (v : V) : (s.filter (fun p => v ∈ p.word)).card ≤ d := by
      apply (Finset.card_le_card ?_).trans (hedge v)
      intro p hp
      obtain ⟨hs, hv⟩ := Finset.mem_filter.mp hp
      have hve : v ∈ p.ends := by simpa [Rod.word, Rod.ends, single hs] using hv
      simp [(mem hs).1, hve]
    obtain ⟨rs, hr, hl, hv⟩ := color_rows Rod.word s 2 d simple
      (fun p hp => by simp [Rod.word, single hp]) load
    refine ⟨rs, hr, by simp only [palette, if_neg hCD, Nat.zero_add]; omega, ?_⟩
    intro b hb
    obtain ⟨hn, hs⟩ := hv b hb
    exact ⟨hn, Or.inr ⟨C, hC, D, hD, fun p hp => ⟨(mem (hs p hp)).2.1, (mem (hs p hp)).2.2,
      single (hs p hp)⟩⟩⟩

private theorem sum_palette (hP : Classes.IsPartitionOf X P) (d : ℕ) :
    ∑ k ∈ P ×ˢ P, palette d k = 3*X.card + P.card^2 * (3*d+1) := by
  have hd : (P : Set (Finset V)).PairwiseDisjoint id := fun C hC D hD hne => hP.disjoint C hC D hD hne
  have hsum : ∑ C ∈ P, C.card = X.card := (Finset.card_biUnion hd).symm.trans (congrArg Finset.card hP.cover)
  rw [Finset.sum_product]
  have inner (C : Finset V) (hC : C ∈ P) :
      ∑ D ∈ P, palette d (C,D) = 3*C.card + P.card*(3*d+1) := by
    simp [palette, Finset.sum_add_distrib, Finset.sum_ite_eq, hC]
  rw [Finset.sum_congr rfl inner, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  simp [pow_two, Nat.mul_assoc]

/-- A lossless permutation into capped vertex-disjoint rows with a common
class pattern. At most one partially filled chunk is charged per color. -/
theorem chunk_classes (h : ShortRods W F P ps d) (hWX : W ⊆ X)
    (hP : Classes.IsPartitionOf X P) (g : ℕ) (hg : 0 < g) :
    ∃ cs : Jobs V, cs.flatten.Perm ps ∧
      (∀ b ∈ cs, (b.flatMap Rod.word).Nodup ∧ Pattern P b ∧ b.length ≤ g) ∧
      cs.length*g ≤ ps.length + (3*X.card + P.card^2 * (3*d+1))*g := by
  classical
  let K := P ×ˢ P
  let rs (k : Finset V × Finset V) := if hk : k ∈ K then (fiber_rows h hWX hP k hk).choose else []
  have spec (k) (hk : k ∈ K) : (rs k).flatten.Perm (ps.toFinset.filter (fun p => key P p = k)).toList ∧
      (rs k).length ≤ palette d k ∧ ∀ b ∈ rs k, (b.flatMap Rod.word).Nodup ∧ Pattern P b := by
    simpa only [rs, dif_pos hk] using (fiber_rows h hWX hP k hk).choose_spec
  let rows := K.toList.flatMap rs
  have part : rows.flatten.Perm ps := by
    have hf := List.Perm.flatMap_left K.toList fun k hk => (spec k (Finset.mem_toList.mp hk)).1
    have hp := fibers_perm ps.toFinset K (key P) fun p hp => (end_classes h hWX hP (List.mem_toFinset.mp hp)).1
    have he := hf.trans (hp.trans (List.toFinset_toList (rods_nodup h)))
    simpa only [rows, List.flatten_eq_flatMap, List.flatMap_assoc, id_eq] using he
  have count : rows.length ≤ 3*X.card + P.card^2 * (3*d+1) := by
    rw [← sum_palette hP, List.length_flatMap, Finset.sum_map_toList]
    exact Finset.sum_le_sum fun k hk => (spec k hk).2.1
  obtain ⟨cs, hflat, hc, hlen⟩ := Batches.chunk_rows g hg rows
  refine ⟨cs, hflat ▸ part, ?_, ?_⟩
  · intro b hb
    obtain ⟨_, hw, r, hr, hsub⟩ := hc b hb
    obtain ⟨k, hk, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨hn, hpat⟩ := (spec k (Finset.mem_toList.mp hk)).2.2 r hr'
    exact ⟨hn.sublist (hsub.flatMap _), pattern_sublist hpat hsub, hw⟩
  · rw [part.length_eq] at hlen
    exact hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_right g count) _)

end EG.Route.SparseGroups
