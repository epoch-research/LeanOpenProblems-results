import Submission.Basic
import Submission.SplitSimple

/-! # Refining low-descent closed trails into simple cycles

Cutting one trail into two preserves the edge multiset and increases the
descent sum by at most one. Thus the descent sum *minus the number of words*
never increases. At the end every word contributes at least two descents.
-/

namespace EG
namespace Split

variable {V : Type*} [LinearOrder V]

/-- The two pieces of a cut are strictly shorter nonempty words. Looplessness
ensures that each occurrence of the cut vertex has a neighbor on its piece. -/
private theorem cut_trail {w : List V} (hd : ¬w.Nodup) (hloop : ∀ v, s(v,v) ∉ ring w) :
    ∃ a b : List V, a ≠ [] ∧ b ≠ [] ∧ a.length < w.length ∧ b.length < w.length ∧
      (ring a ++ ring b).Perm (ring w) ∧ desc a + desc b ≤ desc w + 1 := by
  obtain ⟨v, l, r, rot⟩ := repeated_cut hd
  have hp : (ring (v :: l) ++ ring (v :: r)).Perm (ring w) := by
    simpa only [ring_join] using (ring_perm rot).symm
  have hl : l ≠ [] := by
    rintro rfl
    exact hloop v (hp.subset (List.mem_append_left _ (by simp [ring, links])))
  have hr : r ≠ [] := by
    rintro rfl
    exact hloop v (hp.subset (List.mem_append_right _ (by simp [ring, links])))
  obtain ⟨y, s, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hlen := rot.perm.length_eq
  simp only [List.length_append, List.length_cons] at hlen
  refine ⟨v :: y :: s, v :: b :: t, by simp, by simp, ?_, ?_, hp, ?_⟩
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega
  · rw [desc_rot rot]
    exact desc_cut v y b s t

/-- `C` is a refinement of `W`. The budget is expressed with addition so it
also composes for empty lists, without any truncated subtraction. -/
private structure Refinement (W C : List (List V)) : Prop where
  edges : (C.flatMap ring).Perm (W.flatMap ring)
  cycles : ∀ c ∈ C, c.Nodup ∧ 3 ≤ c.length ∧ 2 ≤ desc c
  budget : (C.map desc).sum + W.length ≤ (W.map desc).sum + C.length

private theorem Refinement.append {W₁ W₂ C₁ C₂ : List (List V)}
    (h₁ : Refinement W₁ C₁) (h₂ : Refinement W₂ C₂) :
    Refinement (W₁ ++ W₂) (C₁ ++ C₂) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.flatMap_append] using h₁.edges.append h₂.edges
  · intro c hc
    exact (List.mem_append.mp hc).elim (h₁.cycles c) (h₂.cycles c)
  · simp only [List.map_append, List.sum_append, List.length_append]
    have := h₁.budget
    have := h₂.budget
    omega

private theorem refine_word {U : Finset V} {E : ES V} (hG : Good U E) {S : Finset V}
    (hS : ∀ a b : V, s(a,b) ∈ E → (a ∈ S ↔ b ∉ S)) (w : List V)
    (hne : w ≠ []) (hn : (ring w).Nodup) (he : ∀ e ∈ ring w, e ∈ E) :
    ∃ C, Refinement [w] C := by
  by_cases hw : w.Nodup
  · have hl : 3 ≤ w.length := (by decide : 3 ≤ 4).trans (four_le_length hG hS w hne hn he)
    refine ⟨[w], .refl _, ?_, le_rfl⟩
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨hw, hl, two_le_desc hw hl S (fun a b h => hS a b (he _ h))⟩
  · obtain ⟨a, b, ha, hb, hla, hlb, hp, hd⟩ :=
      cut_trail hw (fun v hv => (hG v v (he _ hv)).1 rfl)
    have hab := hp.nodup_iff.mpr hn
    obtain ⟨L, hL⟩ := refine_word hG hS a ha hab.of_append_left
      (fun e h => he e (hp.subset (List.mem_append_left _ h)))
    obtain ⟨R, hR⟩ := refine_word hG hS b hb hab.of_append_right
      (fun e h => he e (hp.subset (List.mem_append_right _ h)))
    have hLR : Refinement [a,b] (L ++ R) := hL.append hR
    refine ⟨L ++ R, ?_, hLR.cycles, ?_⟩
    · have hr : ((L ++ R).flatMap ring).Perm (ring a ++ ring b) := by simpa using hLR.edges
      simpa using hr.trans hp
    · have h := hLR.budget
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero] at h ⊢
      omega
termination_by w.length
decreasing_by all_goals assumption

private theorem refine_words {U : Finset V} {E : ES V} (hG : Good U E) {S : Finset V}
    (hS : ∀ a b : V, s(a,b) ∈ E → (a ∈ S ↔ b ∉ S)) (W : List (List V))
    (ht : ∀ w ∈ W, w ≠ [] ∧ (ring w).Nodup ∧ ∀ e ∈ ring w, e ∈ E) :
    ∃ C, Refinement W C := by
  induction W with
  | nil => exact ⟨[], .refl _, by simp, le_rfl⟩
  | cons w W ih =>
    obtain ⟨hne, hn, he⟩ := ht w (by simp)
    obtain ⟨A, hA⟩ := refine_word hG hS w hne hn he
    obtain ⟨B, hB⟩ := ih (fun t hh => ht t (List.mem_cons_of_mem _ hh))
    exact ⟨A ++ B, hA.append hB⟩

/-- Use the cycle and disjoint-union constructors on the final words, while
summing their individual descent lower bounds. -/
private theorem cycles_part (C : List (List V)) (hn : (C.flatMap ring).Nodup)
    (hc : ∀ c ∈ C, c.Nodup ∧ 3 ≤ c.length ∧ 2 ≤ desc c) :
    Part (C.flatMap ring).toFinset C.length ∧ 2 * C.length ≤ (C.map desc).sum := by
  induction C with
  | nil => exact ⟨by simpa using (Part.empty : Part (∅ : ES V) 0), by simp⟩
  | cons c C ih =>
    have hnd : (ring c ++ C.flatMap ring).Nodup := hn
    obtain ⟨p, hmin⟩ := ih hnd.of_append_right (fun t hh => hc t (List.mem_cons_of_mem _ hh))
    obtain ⟨hs, hl, hd⟩ := hc c (by simp)
    refine ⟨?_, ?_⟩
    · simpa only [List.flatMap_cons, List.toFinset_append, List.length_cons, Nat.add_comm 1]
        using Part.union (List.disjoint_toFinset_iff_disjoint.mpr hnd.disjoint) (Part.cycle c hs hl) p
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

end Split

/-- A partition into nonempty closed trails of sufficiently low total descent
count refines to a partition of the bipartite graph into at most `U.card` cycles. -/
theorem part_of_low_desc {V : Type*} [LinearOrder V] (U : Finset V) (E : ES V) (hG : Good U E)
    (hb : cuts U E) (W : List (List V)) (hp : (W.flatMap ring).Perm E.toList)
    (hw : ∀ w ∈ W, w ≠ []) (hd : (W.map desc).sum ≤ U.card) : Part E U.card := by
  obtain ⟨S, _, hS⟩ := hb
  have hn := hp.nodup_iff.mpr E.nodup_toList
  obtain ⟨C, h⟩ := Split.refine_words hG hS W (fun w hh =>
    ⟨hw w hh, (List.nodup_flatMap.mp hn).1 w hh,
      fun e he => Finset.mem_toList.mp (hp.subset (List.mem_flatMap_of_mem hh he))⟩)
  have ep := h.edges.trans hp
  obtain ⟨p, hmin⟩ := Split.cycles_part C (ep.nodup_iff.mpr E.nodup_toList) h.cycles
  have heq : (C.flatMap ring).toFinset = E := by
    simpa only [Finset.toList_toFinset] using List.toFinset_eq_of_perm _ _ ep
  rw [heq] at p
  have := h.budget
  exact p.weaken (by omega)

end EG
