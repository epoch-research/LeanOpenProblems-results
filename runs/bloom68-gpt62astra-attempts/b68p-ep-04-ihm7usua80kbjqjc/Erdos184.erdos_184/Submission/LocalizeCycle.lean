import Submission.LocalizeRotation

/-! The span of a rotation is the length of its reversed prefix. The largest
span ever attainable traps *all* reachable ends in that prefix. If its length
is at least two, the rotation realizing it closes the prefix through the pivot
to form a simple cycle. This gives a weight-independent version of the cutoff. -/

namespace EG.Localization
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {P Q : List V}

/-- `n` is realized as the span of a rotation from some reachable path. -/
private def Span (G : SimpleGraph V) (P : List V) (n : ℕ) : Prop :=
  ∃ (L : List V) (b : V) (T : List V) (hne : L ≠ []),
    Reach G P (L ++ b :: T) ∧ G.Adj (L.head hne) b ∧ L.length = n

private theorem span_bound {n : ℕ} (hs : Span G P n) : n ≤ P.length := by
  obtain ⟨L, b, T, _, h, _, rfl⟩ := hs
  rw [← h.perm.length_eq]; simp

private theorem span_one (hp : Longest G P) : Span G P 1 := by
  match P with
  | [] | [_] => simpa using hp.two_le
  | a :: b :: T => exact ⟨[a], b, T, by simp, Reach.start, hp.chain.rel, rfl⟩

private theorem take_invariant [DecidableEq V] {k : ℕ} (hk : ∀ n, Span G P n → n ≤ k)
    (h : Reach G P Q) : (Q.take k).toFinset = (P.take k).toFinset := by
  induction h with
  | start => rfl
  | @turn L b T h hn hb ih =>
    have bound := hk L.length ⟨L, b, T, hn, h, hb, rfl⟩
    have revbound : L.reverse.length ≤ k := by simpa using bound
    rw [← ih]
    simp only [List.take_append, List.take_of_length_le revbound, List.take_of_length_le bound,
      List.length_reverse, List.toFinset_append, List.toFinset_reverse]

/-- At a nontrivial rotation the segment from the head through the pivot,
closed by the pivot-head edge, is a genuine `Walk.IsCycle`. -/
private theorem close_turn [DecidableEq V] {L : List V} {b : V} {T : List V}
    (h : (L ++ b :: T).Nodup) (hc : (L ++ b :: T).IsChain G.Adj)
    (hn : L ≠ []) (hb : G.Adj (L.head hn) b) (hl : 2 ≤ L.length) :
    ∃ p : G.Walk b b, p.IsCycle ∧ L.toFinset ⊆ p.support.toFinset := by
  have hnd : (L ++ [b]).Nodup := List.Nodup.of_append_left (l₂ := T) (by simpa using h)
  have hch : (L ++ [b]).IsChain G.Adj := (List.isChain_split.mp hc).1
  let q : G.Walk (L.head hn) b := (Walk.ofSupport (L ++ [b]) (by simp) hch).copy
    (List.head_append_left hn) (List.getLast_append_singleton L)
  have hsup : q.support = L ++ [b] := by simp [q]
  have hpath : q.IsPath := Walk.IsPath.mk' (hsup ▸ hnd)
  refine ⟨Walk.cons hb.symm q, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa using hpath
  · simpa [q] using (show 3 ≤ L.length + 1 by omega)
  · intro v hv
    simp only [Walk.support_cons, hsup, List.mem_toFinset, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (List.mem_toFinset.mp hv))

private theorem head_in_take {a : V} {t : List V} {k : ℕ} (hk : 1 ≤ k) : a ∈ (a :: t).take k := by
  cases k <;> simp_all

variable [Fintype V] [DecidableEq V]

/-- Either rotations leave a unique end, or one cycle contains every reachable end. -/
theorem Longest.ends_singleton_or_cycle (hp : Longest G P) :
    (∃ a, ends G P = {a}) ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ends G P ⊆ p.support.toFinset := by
  classical
  let k := Nat.findGreatest (Span G P) P.length
  have upper (n : ℕ) (hs : Span G P n) : n ≤ k := Nat.le_findGreatest (span_bound hs) hs
  have one := span_one hp
  obtain ⟨L, b, T, hn, hr, hb, hL⟩ := Nat.findGreatest_spec (span_bound one) one
  have hL' : L.length = k := hL
  have cov : ends G P ⊆ L.toFinset := by
    intro a ha
    obtain ⟨t, ht⟩ := mem_ends.mp ha
    have he : ((L ++ b :: T).take k).toFinset = L.toFinset := by rw [← hL', List.take_append_length]
    rw [← he, take_invariant upper hr, ← take_invariant upper ht]
    exact List.mem_toFinset.mpr (head_in_take (upper 1 one))
  by_cases h₂ : 2 ≤ L.length
  · have hQ := hr.longest hp
    obtain ⟨p, hc, hsub⟩ := close_turn hQ.nodup hQ.chain hn hb h₂
    exact Or.inr ⟨b, p, hc, cov.trans hsub⟩
  · left; apply Finset.card_eq_one.mp
    have := (card_le_card cov).trans L.toFinset_card_le
    have := card_pos.mpr hp.ends_nonempty
    omega

/-- Nonnegative weights on the cycle allow comparison with the weight of its
contained end set. The singleton case only uses the strict upper bound. -/
theorem Longest.heavy_or_light (hp : Longest G P) (w : V → ℝ)
    (hw : ∀ a, (∃ b, G.Adj a b) → 0 ≤ w a ∧ w a < 1) :
    (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 1 ≤ ∑ x ∈ p.support.toFinset, w x) ∨
    (∑ x ∈ ends G P, w x) < 1 := by
  classical
  rcases hp.ends_singleton_or_cycle with ⟨a, he⟩ | ⟨v, p, hc, sub⟩
  · right
    have ha : a ∈ ends G P := he ▸ mem_singleton_self _
    simpa [he] using (hw a (hp.end_has_neighbor ha)).2
  · by_cases small : (∑ x ∈ ends G P, w x) < 1
    · exact Or.inr small
    left; refine ⟨v, p, hc, (not_lt.mp small).trans (sum_le_sum_of_subset_of_nonneg sub ?_)⟩
    intro x hx _
    obtain ⟨e, hep, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp
      (List.mem_toFinset.mp hx)
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    exact (hw x ⟨y, p.adj_of_mem_edges hep⟩).1

end EG.Localization
