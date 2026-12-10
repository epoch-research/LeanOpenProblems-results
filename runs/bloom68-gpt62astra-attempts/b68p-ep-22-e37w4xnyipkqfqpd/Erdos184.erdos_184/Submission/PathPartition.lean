import Submission.PathTrails

/-!
# Edge partition into simple paths with bounded ends

`EG.boundedEndsPathPartition` is the bounded-ends lemma for parent closure.
It gives at most `S.card` nontrivial paths, with at most two end occurrences
per vertex. The proof uses no graph decomposition theorem as a hypothesis.
-/

namespace EG
namespace PathDecomp

universe u
variable {V : Type u}

/-- Discard zero-edge paths and index all remaining paths by distinct naturals. -/
private theorem indexed {S : Finset V} {e t} (h : Pack S e t) :
    ∃ (I : Finset ℕ) (p : ℕ → List V), (∀ i ∈ I, Valid S (p i) ∧ 2 ≤ (p i).length) ∧
      ∑ i ∈ I, trace (p i) = e ∧ (∑ i ∈ I, ends (p i)) ≤ t := by
  classical
  induction h with
  | nil => exact ⟨∅, fun _ => [], by simp, by simp, by simp⟩
  | @cons e t q hq _ ih =>
    obtain ⟨I,p,hp,he,ht⟩ := ih
    by_cases hlen : 2 ≤ q.length
    · obtain ⟨j,hj⟩ := I.exists_notMem
      let p' := Function.update p j q
      have atj : p' j = q := Function.update_self ..
      have atI (i : ℕ) (hi : i ∈ I) : p' i = p i := by
        have hne : i ≠ j := fun hz => hj (hz ▸ hi)
        exact Function.update_of_ne hne ..
      have sum_eq {W : Type u} (f : List V → Multiset W) :
          ∑ i ∈ insert j I, f (p' i) = f q + ∑ i ∈ I, f (p i) := by
        rw [Finset.sum_insert hj, atj]
        exact congrArg (f q + ·) (Finset.sum_congr rfl (fun i hi => congrArg f (atI i hi)))
      refine ⟨insert j I, p', ?_, by rw [sum_eq trace, he], by rw [sum_eq ends]; exact add_le_add_right ht _⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact atj ▸ ⟨hq, hlen⟩
      · rw [atI i hi]; exact hp i hi
    · have hz : trace q = 0 := by
        cases q with
        | nil => rfl
        | cons x q => cases q <;> simp_all [trace]
      exact ⟨I,p,hp,by simpa [hz] using he, ht.trans le_add_self⟩

private theorem distinct_ends {q : List V} {a b : V} (hn : q.Nodup) (hl : 2 ≤ q.length)
    (ha : q.head? = some a) (hb : q.getLast? = some b) : a ≠ b := by
  cases q with
  | nil => simp at hl
  | cons x q =>
    cases q with
    | nil => simp at hl
    | cons y q =>
      cases ha
      have hb' : b ∈ y::q := List.mem_of_getLast? (List.getLast?_cons_cons.symm.trans hb)
      exact fun h => (List.nodup_cons.mp hn).1 (h ▸ hb')

end PathDecomp

open PathDecomp

/-- A finite simple graph on `S` has an edge partition into at most `|S|`
nontrivial simple paths. Each vertex is an endpoint at most twice in total.
`V` need not be finite; `Nonempty V` just supplies values outside `I`. -/
theorem boundedEndsPathPartition {V : Type*} [DecidableEq V] [Nonempty V]
    (E : Edges V) (S : Finset V) (hon : On E S) :
    ∃ (I : Finset ℕ) (a b : ℕ → V) (p : ℕ → List V),
      (∀ i ∈ I, PathIn E S (a i) (b i) (p i) ∧ a i ≠ b i) ∧
      (I : Set ℕ).PairwiseDisjoint (fun i => pedges (p i)) ∧
      I.biUnion (fun i => pedges (p i)) = E ∧ I.card ≤ S.card ∧
      ∀ x, (I.filter fun i => a i = x).card + (I.filter fun i => b i = x).card ≤ 2 := by
  classical
  obtain ⟨t, hpack, -, hhi⟩ := saturated E S hon
  obtain ⟨I, p, hp, hed, hen⟩ := indexed hpack
  let d := Classical.choice (inferInstance : Nonempty V)
  let a (i : ℕ) := (p i).headD d
  let b (i : ℕ) := (p i).getLastD d
  have ha (i : ℕ) (hi : i ∈ I) : (p i).head? = some (a i) := by
    simp [a, List.head?_eq_some_head (hp i hi).1.nonnil]
  have hb (i : ℕ) (hi : i ∈ I) : (p i).getLast? = some (b i) := by
    simp [b, List.getLast?_eq_some_getLast (hp i hi).1.nonnil]
  have endEq (i : ℕ) (hi : i ∈ I) : ends (p i) = {a i} + {b i} := ends_of (ha i hi) (hb i hi)
  have endLe : (∑ i ∈ I, ({a i} + {b i} : Multiset V)) ≤ S.val + S.val := by
    rw [Finset.sum_congr rfl (fun i hi => (endEq i hi).symm)]; exact hen.trans hhi
  refine ⟨I, a, b, p, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h, hl⟩ := hp i hi
    refine ⟨⟨ha i hi, hb i hi, h.nodup, ?_, ?_⟩, distinct_ends h.nodup hl (ha i hi) (hb i hi)⟩
    · exact fun x hx => h.verts x (List.mem_toFinset.mp hx)
    · intro z hz
      rw [pedges_eq, Multiset.mem_toFinset] at hz
      exact Multiset.mem_of_le ((Finset.single_le_sum_of_canonicallyOrdered (f := fun j => trace (p j)) hi).trans_eq hed) hz
  · intro i hi j hj hij
    have h₂ : trace (p i) + trace (p j) ≤ E.val := by
      rw [← hed, ← Finset.sum_pair (f := fun k => trace (p k)) hij]
      exact Finset.sum_le_sum_of_subset (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
    have dis := Multiset.disjoint_of_nodup_add (Multiset.nodup_of_le h₂ E.nodup)
    change Disjoint (pedges (p i)) (pedges (p j))
    rw [pedges_eq, pedges_eq]
    exact Finset.disjoint_left.mpr fun z hz hw => Multiset.disjoint_left.mp dis
      (Multiset.mem_toFinset.mp hz) (Multiset.mem_toFinset.mp hw)
  · ext z
    change (_ ↔ z ∈ E.val)
    rw [← hed, Multiset.mem_sum]
    simp only [Finset.mem_biUnion, pedges_eq, Multiset.mem_toFinset]
  · have h := Multiset.card_le_card endLe
    simp [Multiset.card_sum] at h
    omega
  · intro x
    have h := Multiset.count_le_of_le x endLe
    have hx := Multiset.nodup_iff_count_le_one.mp S.nodup x
    rw [Multiset.count_sum'] at h
    simp only [Multiset.count_add, Multiset.count_singleton, Finset.sum_add_distrib] at h
    rw [Finset.card_filter, Finset.card_filter]
    simpa only [eq_comm] using (h.trans (show S.val.count x + S.val.count x ≤ 2 by omega))

end EG
