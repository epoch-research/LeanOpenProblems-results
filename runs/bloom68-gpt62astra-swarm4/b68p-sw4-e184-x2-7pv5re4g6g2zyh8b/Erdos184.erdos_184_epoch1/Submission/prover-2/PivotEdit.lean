import Submission.PivotBranches

/-! Simultaneously edit marked branches at a pivot and attach the pivot to one free end. -/

namespace Erdos184Paths

variable {I V : Type*}

/-- Contribution of the marked sides on one path. -/
private def markedSum {A : Type*} [AddCommMonoid A] [DecidableEq I]
    (M : Finset (I × Bool)) (i : I) (f : I × Bool → A) : A :=
  ∑ b ∈ Finset.univ.filter (fun b => (i, b) ∈ M), f (i, b)

private theorem sum_markedSum {A : Type*} [AddCommMonoid A] [Fintype I] [DecidableEq I]
    (M : Finset (I × Bool)) (f : I × Bool → A) :
    ∑ i, markedSum M i f = ∑ t ∈ M, f t := by
  calc
    _ = ∑ t ∈ Finset.univ.filter (fun t => t ∈ M), f t := by
      simp only [markedSum, Finset.sum_filter, Fintype.sum_prod_type]
    _ = _ := by rw [Finset.filter_univ_mem]

/-- Reverse each marked side of a path through `u`, and attach `u` to the indicated free end.
The balances count occurrences, including when both sides of one path are marked. -/
theorem edit_marks [Fintype I] [DecidableEq I] [DecidableEq V] [Inhabited V]
    (p : Paths V I) (u : V) (M : Finset (I × Bool)) (Tfree : I × Bool)
    (hM : ∀ t ∈ M, u ∈ p.seq t.1 ∧ branch (p.seq t.1) u t.2 ≠ [])
    (hfree : u ∉ p.seq Tfree.1) :
    ∃ q : Paths V I,
      q.edges + (∑ t ∈ M, {s(u,neigh (p.seq t.1) u t.2)}) =
        p.edges + (∑ t ∈ M, {s(u,endAt (p.seq t.1) t.2)}) + {s(u,endAt (p.seq Tfree.1) Tfree.2)} ∧
      q.ends + (∑ t ∈ M, {endAt (p.seq t.1) t.2}) + {endAt (p.seq Tfree.1) Tfree.2} =
        p.ends + (∑ t ∈ M, {neigh (p.seq t.1) u t.2}) + {u} := by
  let e (t : I × Bool) := endAt (p.seq t.1) t.2
  let n (t : I × Bool) := neigh (p.seq t.1) u t.2
  let E (v : V) : Multiset (Sym2 V) := {s(u,v)}
  have perPath (i : I) : ∃ l : List V, l ≠ [] ∧ l.Nodup ∧
      edgeBag l + markedSum M i (fun t => E (n t)) =
        edgeBag (p.seq i) + markedSum M i (fun t => E (e t)) +
          (if i = Tfree.1 then E (e Tfree) else 0) ∧
      endAtMultiset l + markedSum M i (fun t => {e t}) + (if i = Tfree.1 then {e Tfree} else 0) =
        endAtMultiset (p.seq i) + markedSum M i (fun t => {n t}) +
          (if i = Tfree.1 then {u} else 0) := by
    by_cases hu : u ∈ p.seq i
    · have hi : i ≠ Tfree.1 := fun eq => hfree (eq ▸ hu)
      let h (b : Bool) := decide ((i, b) ∈ M)
      obtain ⟨l, hn, hd, he, hf⟩ := exists_reverse_branches hu (p.nodup i) h
        (fun b hb => (hM (i, b) (of_decide_eq_true hb)).2)
      refine ⟨l, hn, hd, ?_, ?_⟩
      · simpa [markedSum, h, hi, E, n, e] using he
      · simpa [markedSum, h, hi, n, e] using hf
    · have absent (b : Bool) : (i, b) ∉ M := fun hb => hu (hM (i, b) hb).1
      by_cases hi : i = Tfree.1
      · subst i
        obtain ⟨l, hn, hd, he, hf⟩ := exists_attach (p.ne_nil _) (p.nodup _) hfree Tfree.2
        exact ⟨l, hn, hd, by simpa [markedSum, absent, E, e] using he,
          by simpa [markedSum, absent, e] using hf⟩
      · exact ⟨p.seq i, p.ne_nil i, p.nodup i, by simp [markedSum, absent, hi],
          by simp [markedSum, absent, hi]⟩
  choose l hn hd he hf using perPath
  refine ⟨⟨l, hn, hd⟩, ?_, ?_⟩
  · simpa only [Paths.edges, Finset.sum_add_distrib, sum_markedSum, Fintype.sum_ite_eq', E, e, n]
      using Fintype.sum_congr _ _ he
  · simpa only [Paths.ends, endAtMultiset, Finset.sum_add_distrib, sum_markedSum,
      Fintype.sum_ite_eq', e, n] using Fintype.sum_congr _ _ hf

end Erdos184Paths
