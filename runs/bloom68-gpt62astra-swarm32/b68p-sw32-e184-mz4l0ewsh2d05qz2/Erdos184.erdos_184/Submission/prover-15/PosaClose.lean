import Submission.PosaRot

/-! # Closing an endpoint rotation

Consider the largest number `k` of positions ever affected by one of the rotations from `P`.
Every reachable path has the same set of vertices in its first `k` positions.
These include all attainable endpoints. In a rotation attaining the largest `k`,
the pivot closes this full set into a single cycle if `k ≥ 2`.
-/

namespace Erdos184Prep.Posa
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : List V}

omit [Fintype V] in
set_option backward.isDefEq.respectTransparency false in
private lemma close_rot (s : List V) (v : V) (t : List V) (hn : (s ++ v :: t).Nodup)
    (hc : (s ++ v :: t).IsChain G.Adj) (hs : s ≠ [])
    (ha : G.Adj (s.head hs) v) (hl : 2 ≤ s.length) :
    ∃ p : G.Walk v v, p.IsCycle ∧ s.toFinset ⊆ p.support.toFinset := by
  classical
  cases s with
  | nil => contradiction
  | cons x l =>
    let r := (x :: l) ++ [v]
    have hr : r ≠ [] := by simp [r]
    have hpre : r <+: ((x :: l) ++ v :: t) := ⟨t, by simp [r]⟩
    have hc' := hc.prefix hpre
    have hn' := hn.sublist hpre.sublist
    let q : G.Walk x v := (Walk.ofSupport r hr hc').copy (by simp [r]) (by simp [r])
    have hq : q.support = r := by simp only [q, Walk.support_copy, Walk.support_ofSupport]
    have hqpath : q.IsPath := .mk' (hq ▸ hn')
    let p : G.Walk v v := Walk.cons ha.symm q
    refine ⟨p, ?_, ?_⟩
    · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      refine ⟨by simpa only [p, Walk.tail_cons, Walk.isPath_copy] using hqpath, ?_⟩
      simp only [p, Walk.length_cons, q, Walk.length_copy, Walk.length_ofSupport, r,
        List.length_append, List.length_cons, List.length_nil] at *
      omega
    · intro a haz
      apply List.mem_toFinset.mpr
      rw [show p.support = v :: r by simp only [p, Walk.support_cons, hq]]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_toFinset.mp haz))

/-- The possible moving endpoints obtained by Pósa rotations of a given simple path
are either at most one vertex or are all contained in the support of one cycle. -/
theorem endpoints_in_cycle (hn : P.Nodup) (hc : P.IsChain G.Adj) :
    (ends G P).card ≤ 1 ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ends G P ⊆ p.support.toFinset := by
  classical
  let Admits := fun k : ℕ => ∃ (s : List V) (v : V) (t : List V) (hs : s ≠ []),
    k = s.length ∧ Reach G P (s ++ v :: t) ∧ G.Adj (s.head hs) v
  let A := (range (P.length + 2)).filter (fun k => k = 1 ∨ Admits k)
  have h1 : 1 ∈ A := by simp [A]
  have hA : A.Nonempty := ⟨_,h1⟩
  let k := A.max' hA
  have hkpos : 1 ≤ k := le_max' _ _ h1
  have bound (s : List V) (v : V) (t : List V) (hs : s ≠ []) (hh : Reach G P (s ++ v :: t))
      (ha : G.Adj (s.head hs) v) : s.length ≤ k := by
    apply le_max'
    refine mem_filter.mpr ⟨mem_range.mpr ?_, Or.inr ⟨s,v,t,hs,rfl,hh,ha⟩⟩
    have hh' := hh.perm.length_eq
    simp only [List.length_append, List.length_cons] at hh'
    omega
  have perm {Q : List V} (hh : Reach G P Q) : (Q.take k).Perm (P.take k) := by
    induction hh with
    | base => rfl
    | @rot s v t h hs ha ih =>
      have hle : s.length ≤ k := bound s v t hs h ha
      rw [List.take_append] at ih ⊢
      simp only [List.length_reverse, List.take_of_length_le hle,
        List.take_of_length_le (show s.reverse.length ≤ k by simpa)] at ih ⊢
      exact ((List.reverse_perm s).append_right _).trans ih
  have hends : ends G P ⊆ (P.take k).toFinset := by
    intro z hz
    obtain ⟨l, hl⟩ := mem_ends.mp hz
    apply List.mem_toFinset.mpr <| (perm hl).mem_iff.mp ?_
    have hkez : k = k - 1 + 1 := by omega
    rw [hkez]
    simp
  by_cases hle : k ≤ 1
  · exact Or.inl <| (card_le_card hends).trans <| (List.toFinset_card_le _).trans <|
      (by simp [List.length_take]; omega)
  right
  obtain ⟨_, hk | hk⟩ := mem_filter.mp (A.max'_mem hA)
  · exact (hle (le_of_eq hk)).elim
  obtain ⟨s,v,t,hs,hks,hh,ha⟩ := hk
  change k = s.length at hks
  have heq : ((s ++ v :: t).take k) = s := by rw [hks]; simp
  obtain ⟨p, hp, hsin⟩ := close_rot s v t (hh.perm.nodup_iff.mpr hn) (hh.chain hc) hs ha (by omega)
  refine ⟨v,p,hp,hends.trans <| Finset.Subset.trans ?_ hsin⟩
  intro a ha
  simpa [heq] using (List.mem_toFinset.mpr ((perm hh).symm.mem_iff.mp (List.mem_toFinset.mp ha)))

end Erdos184Prep.Posa
