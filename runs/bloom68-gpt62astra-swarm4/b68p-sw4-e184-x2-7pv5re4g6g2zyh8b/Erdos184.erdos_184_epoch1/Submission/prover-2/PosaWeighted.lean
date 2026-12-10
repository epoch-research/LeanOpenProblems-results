import FormalConjecturesUtil

/-!
# Weighted Pósa alternative

Assuming the rotation lemma for the heads of a simple path, a nonempty graph
has either a cycle of weight at least one or a light set whose entire closed
neighborhood has size at most three times that of the set.
-/

namespace Erdos184Aux

variable {V : Type*} {G : SimpleGraph V}

/-- We maximize the number of vertices in a path. An edge supplies a candidate
with two vertices even when the graph has isolated vertices. -/
private theorem longest_chain [Fintype V] (hG : G ≠ ⊥) :
    ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ 2 ≤ l.length ∧
      ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ l.length := by
  classical
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hG
  let P (n : ℕ) := ∃ q : List V, q.Nodup ∧ q.IsChain G.Adj ∧ q.length = n
  have hn : [a, b].Nodup := by simp [hab.ne]
  have h₂ : P 2 := ⟨[a, b], hn, List.isChain_pair.mpr hab, rfl⟩
  have hb : 2 ≤ Fintype.card V := hn.length_le_card
  obtain ⟨l, hln, hlc, he⟩ := Nat.findGreatest_spec (P := P) hb h₂
  refine ⟨l, hln, hlc, ?_, ?_⟩
  · rw [he]
    exact Nat.le_findGreatest hb h₂
  · intro q hqn hqc
    rw [he]
    exact Nat.le_findGreatest hqn.length_le_card (show P q.length from ⟨q, hqn, hqc, rfl⟩)

/-- Take the shortest initial segment of weight strictly greater than one,
or the entire list if there is no such segment. -/
private theorem weighted_prefix [DecidableEq V] (w : V → ℝ) (hw : ∀ x, w x ≤ 1)
    (l : List V) (hn : l.Nodup) :
    ∃ T R : List V, l = T ++ R ∧ (∑ x ∈ T.toFinset, w x) ≤ 2 ∧
      (R = [] ∨ 1 < ∑ x ∈ T.toFinset, w x) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | append_singleton l a ih =>
    obtain ⟨T, R, rfl, hT, hR⟩ := ih hn.of_append_left
    by_cases h : 1 < ∑ x ∈ T.toFinset, w x
    · exact ⟨T, R ++ [a], List.append_assoc .., hT, Or.inr h⟩
    · obtain rfl := hR.resolve_right h
      simp only [List.append_nil] at hn ⊢
      have ha : a ∉ T.toFinset := fun ham =>
        hn.disjoint (List.mem_toFinset.mp ham) (List.mem_singleton_self a)
      refine ⟨T ++ [a], [], by simp, ?_, Or.inl rfl⟩
      calc
        (∑ x ∈ (T ++ [a]).toFinset, w x) = w a + ∑ x ∈ T.toFinset, w x := by
          simp [List.toFinset_append, ha]
        _ ≤ 2 := by linarith [hw a]

private theorem two_le_length_of_heavy [DecidableEq V] {w : V → ℝ} (hw : ∀ x, w x ≤ 1)
    {l : List V} (h : 1 < ∑ x ∈ l.toFinset, w x) : 2 ≤ l.length := by
  cases l with
  | nil => norm_num at h
  | cons a l =>
    cases l with
    | nil => exact (not_lt_of_ge (hw a) (by simpa using h)).elim
    | cons b l => simp

/-- A neighbor missing from the list could be prepended to extend the path. -/
private theorem neighbor_mem_of_longest {l : List V} {x u : V} (hh : l.head? = some x)
    (hn : l.Nodup) (hc : l.IsChain G.Adj)
    (hmax : ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ l.length)
    (hxu : G.Adj x u) : u ∈ l := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
  by_contra hu
  have hle := hmax (u :: x :: t) (List.nodup_cons.mpr ⟨hu, hn⟩) (hc.cons_cons hxu.symm)
  simp at hle

/-- Close the simple path from the head of `L` to a neighbor in `R`. Since `L`
has at least two vertices, the closing edge gives a cycle of length at least
three, whose support contains the entire prefix `L`. -/
private theorem cycle_through_prefix [DecidableEq V] {L R : List V} {x u : V}
    (hlen : 2 ≤ L.length) (hh : L.head? = some x) (hu : u ∈ R)
    (hn : (L ++ R).Nodup) (hc : (L ++ R).IsChain G.Adj) (hxu : G.Adj x u) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ L.toFinset ⊆ p.support.toFinset := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
  let q := (x :: t) ++ a ++ [u]
  have he : q ++ b = (x :: t) ++ (a ++ u :: b) := by simp [q, List.append_assoc]
  have hnq : q.Nodup := (show (q ++ b).Nodup from he.symm ▸ hn).of_append_left
  have hcq : q.IsChain G.Adj := (show (q ++ b).IsChain G.Adj from he.symm ▸ hc).left_of_append
  have hne : q ≠ [] := by simp [q]
  have hclose : G.Adj (q.getLast hne) (q.head hne) := by
    rw [show q.getLast hne = u from List.getLast_concat]
    exact hxu.symm
  let p := SimpleGraph.Walk.ofSupport q hne hcq
  have hsupp : p.support = q := SimpleGraph.Walk.support_ofSupport hne hcq
  refine ⟨q.getLast hne, .cons hclose p, ?_, ?_⟩
  · apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · rw [SimpleGraph.Walk.tail_cons]
      exact (p.isPath_copy _ _).mpr (.mk' (hsupp.symm ▸ hnq))
    · have h3 : 3 ≤ q.length := by
        simp only [q, List.length_append, List.length_singleton]
        omega
      simp only [SimpleGraph.Walk.length_cons, p, SimpleGraph.Walk.length_ofSupport]
      omega
  · intro z hz
    have hzq : z ∈ q := List.mem_append_left [u] (List.mem_append_left a (List.mem_toFinset.mp hz))
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (hsupp.symm ▸ hzq))

open scoped Classical in
/-- Weighted Pósa alternative, assuming the rotation lemma `ends` for individual
lists. Only the vertices of the resulting light set are required to be nonisolated. -/
theorem posa_weighted {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ends : ∀ (l : List V), l ≠ [] → l.Nodup → l.IsChain G.Adj →
      ∃ S : Finset V, S.Nonempty ∧ S ⊆ l.toFinset ∧
        (S ∪ (l.toFinset.filter fun u => ∃ v ∈ S, G.Adj v u)).card ≤ 3 * S.card ∧
        (∀ x ∈ S, ∃ L : List V, L.Perm l ∧ L.IsChain G.Adj ∧
          L.getLast? = l.getLast? ∧ L.head? = some x))
    (hG : G ≠ ⊥) (w : V → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) :
    (∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ 1 ≤ ∑ x ∈ p.support.toFinset, w x) ∨
      (∃ S U : Finset V, S.Nonempty ∧ S ⊆ U ∧ (∀ v ∈ S, ∀ u, G.Adj v u → u ∈ U) ∧
        U.card ≤ 3 * S.card ∧ (∑ x ∈ S, w x) ≤ 2 ∧ (∀ x ∈ S, ∃ y, G.Adj x y)) := by
  classical
  by_cases heavy : ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ 1 ≤ ∑ x ∈ p.support.toFinset, w x
  · exact Or.inl heavy
  right
  obtain ⟨l, hn, hc, hlen, hmax⟩ := longest_chain hG
  obtain ⟨T, R, rfl, hbound, hwt⟩ := weighted_prefix w hw₁ l hn
  have hT₂ : 2 ≤ T.length := by
    rcases hwt with rfl | h
    · simpa using hlen
    · exact two_le_length_of_heavy hw₁ h
  have hTne : T ≠ [] := by rintro rfl; simp at hT₂
  obtain ⟨S, hS, hST, hcard, hrot⟩ := ends T hTne hn.of_append_left hc.left_of_append
  refine ⟨S, S ∪ (T.toFinset.filter fun u => ∃ v ∈ S, G.Adj v u), hS,
    Finset.subset_union_left, ?_, hcard, ((Finset.sum_mono_set_of_nonneg hw₀) hST).trans hbound, ?_⟩
  · intro x hx u hxu
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨?_, x, hx, hxu⟩
    obtain ⟨L, hperm, hLc, hlast, hhead⟩ := hrot x hx
    -- Replacing the prefix by its rotation preserves the boundary edge and the maximum length.
    have hperm' := hperm.append_right R
    have hn' : (L ++ R).Nodup := hperm'.nodup_iff.mpr hn
    have hc' : (L ++ R).IsChain G.Adj := hLc.append hc.right_of_append (by
      rw [hlast]; exact (List.isChain_append.mp hc).2.2)
    have hu : u ∈ L ++ R := neighbor_mem_of_longest (by simp [hhead]) hn' hc'
      (fun q hqn hqc => hperm'.length_eq.symm ▸ hmax q hqn hqc) hxu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_toFinset.mpr (hperm.mem_iff.mp hu)
    · -- A chord into the remainder closes a cycle containing all of the heavy prefix.
      have ht := hwt.resolve_left (List.ne_nil_of_mem hu)
      obtain ⟨v, p, hp, hs⟩ := cycle_through_prefix (hperm.length_eq.symm ▸ hT₂)
        hhead hu hn' hc' hxu
      rw [List.toFinset_eq_of_perm _ _ hperm] at hs
      exact (heavy ⟨v, p, hp, ht.le.trans ((Finset.sum_mono_set_of_nonneg hw₀) hs)⟩).elim
  · intro x hx
    obtain ⟨L, hperm, hLc, _, hhead⟩ := hrot x hx
    have hL₂ : 2 ≤ L.length := hperm.length_eq.symm ▸ hT₂
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hhead
    cases t with
    | nil => simp at hL₂
    | cons y t => exact ⟨y, hLc.rel⟩

end Erdos184Aux
