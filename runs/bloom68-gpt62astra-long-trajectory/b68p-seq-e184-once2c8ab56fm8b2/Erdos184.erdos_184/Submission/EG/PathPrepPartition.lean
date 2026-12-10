import Submission.EG.PathPrepInit
import Submission.EG.PathPrepBuild

/-! # Passing from path slots to a partition

Discard edgeless words and translate multiset certificates into finset
coverage, disjointness, and explicit list endpoint counts. -/

namespace EG

/-- Number of endpoint occurrences at `v`, counting the first and last vertex
of each word. For the nontrivial simple paths below these two are distinct. -/
def pathEndpointCount (P : List (List ℕ)) (v : ℕ) : ℕ :=
  (P.flatMap fun l => l.head?.toList ++ l.getLast?.toList).count v

namespace PathPrep

private theorem front_head (l : List ℕ) : front l = (l.head?.toList : Multiset ℕ) := by
  cases l <;> rfl

theorem endpointCount_eq (P : List (List ℕ)) (v : ℕ) : pathEndpointCount P v = load P v := by
  induction P with
  | nil => rfl
  | cons l P ih =>
    change ((l.head?.toList ++ l.getLast?.toList) ++ _).count v = (ends l + bag ends P).count v
    simp only [List.count_append, Multiset.count_add, ends, front_head, List.head?_reverse, Multiset.coe_count]
    exact congrArg (_ + ·) ih

private def nontrivial (l : List ℕ) := decide (2 ≤ l.length)

private theorem zero_links {l : List ℕ} (h : ¬ 2 ≤ l.length) : links l = 0 := by
  cases l with
  | nil => rfl
  | cons a l => cases l with
    | nil => rfl
    | cons b l => simp at h

private theorem links_filter (P : List (List ℕ)) : bag links (P.filter nontrivial) = bag links P := by
  induction P with
  | nil => rfl
  | cons l P ih => by_cases h : 2 ≤ l.length <;> simp [nontrivial, h, ih, zero_links]

private theorem load_filter_le (P : List (List ℕ)) (v : ℕ) : load (P.filter nontrivial) v ≤ load P v := by
  induction P with
  | nil => rfl
  | cons l P ih =>
    cases h : nontrivial l <;>
      simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, load, bag_cons, Multiset.count_add] at * <;> omega

theorem disjoint_of_nodup {P : List (List ℕ)} (hn : (bag links P).Nodup) :
    (P.map edgesOf).Pairwise Disjoint := by
  induction P with
  | nil => simp
  | cons l P ih =>
    obtain ⟨_,hn',hd⟩ := Multiset.nodup_add.mp hn
    refine List.pairwise_cons.mpr ⟨?_, ih hn'⟩
    intro F hF; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hF
    rw [← links_toFinset, ← links_toFinset, Multiset.disjoint_toFinset]
    exact Multiset.disjoint_left.mpr fun {_} hl he => Multiset.disjoint_left.mp hd hl (mem_bag.mpr ⟨r,hr,he⟩)

theorem foldr_edges (P : List (List ℕ)) :
    (P.map edgesOf).foldr (· ∪ ·) ∅ = (bag links P).toFinset := by
  induction P with
  | nil => rfl
  | cons l P ih => simp only [List.map_cons, List.foldr_cons, ih, bag_cons, Multiset.toFinset_add, links_toFinset]

private theorem load_filter_mod (P : List (List ℕ)) (v : ℕ) :
    load (P.filter nontrivial) v % 2 = load P v % 2 := by
  induction P with
  | nil => rfl
  | cons l P ih =>
    by_cases h : 2 ≤ l.length
    · simp only [List.filter_cons, nontrivial, h, decide_true, ↓reduceIte, load, bag_cons, Multiset.count_add] at *
      omega
    · have zero : (ends l).count v % 2 = 0 := by
        cases l with
        | nil => rfl
        | cons a l => cases l with
          | nil => by_cases ha : v = a <;> simp [ends, front, ha]
          | cons b l => simp at h
      simp only [List.filter_cons, nontrivial, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        load, bag_cons, Multiset.count_add] at *
      omega

/-- Internal certificate including degree parity, even after singleton words
are discarded. -/
theorem partition {W : Finset ℕ} {E : Edges} (h : On W E) :
    ∃ P, (∀ l ∈ P, l.Nodup ∧ 2 ≤ l.length ∧ l.toFinset ⊆ W) ∧ bag links P = E.val ∧
      (∀ v, load P v ≤ 2) ∧ ∀ v ∈ W, load P v % 2 = (nbr W E v).card % 2 := by
  obtain ⟨L,hL,he,hc⟩ := initial h
  obtain ⟨Q,hQ,hlinks,_,hcap,hmod⟩ := normalize h L hL he (fun v hv => by rw [hc v hv]; omega)
  refine ⟨Q.filter nontrivial, ?_, (links_filter Q).trans hlinks,
    fun v => (load_filter_le Q v).trans (hcap v), ?_⟩
  · intro l hl
    obtain ⟨hq,hk⟩ := List.mem_filter.mp hl
    exact ⟨(hQ l hq).1, of_decide_eq_true hk, (hQ l hq).2.2⟩
  · intro v hv; rw [load_filter_mod, hmod, hc v hv]; omega

theorem valid_of {W : Finset ℕ} {l : List ℕ}
    (h : l.Nodup ∧ 2 ≤ l.length ∧ l.toFinset ⊆ W) : Valid W l :=
  ⟨h.1, fun hl => by simp [hl] at h, h.2.2⟩

end PathPrep

end EG
