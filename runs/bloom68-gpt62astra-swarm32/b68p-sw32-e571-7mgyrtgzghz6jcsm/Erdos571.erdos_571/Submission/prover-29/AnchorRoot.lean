import Submission.AnchorBase

/-! # Independent roots in the two-anchor operation -/

namespace Erdos571.Anchor
open SimpleGraph

variable {R U : Type} (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ)

private theorem old_is_root (v : R ⊕ U) (r : Roots R) (h : old T m v = Sum.inl r) :
    ∃ r' : R, v = Sum.inl r' := by
  cases v with
  | inl u => exact ⟨u,rfl⟩
  | inr u => contradiction

private theorem first_pt_root (e : T.edgeSet) (i : Fin (m+1)) (r : Roots R)
    (h : pt T c m e i.castSucc = Sum.inl r) : ∃ r' : R, src T c e = Sum.inl r' := by
  cases i using Fin.cases with
  | zero =>
    apply old_is_root T m _ r
    simpa using h
  | succ i =>
    rw [Fin.castSucc_succ] at h
    simp [inter] at h

private theorem last_pt_root (e : T.edgeSet) (i : Fin (m+1)) (r : Roots R)
    (h : pt T c m e i.succ = Sum.inl r) : ∃ r' : R, dst T c e = Sum.inl r' := by
  cases i using Fin.lastCases with
  | last =>
    apply old_is_root T m _ r
    simpa only [Fin.succ_last,pt_last] using h
  | cast i => simp [inter] at h

/-- Every generated edge has an unrooted endpoint. -/
theorem roots_independent (hr : ∀ r s : R, ¬T.Adj (.inl r) (.inl s)) (r s : Roots R) :
    ¬(graph T c m).Adj (.inl r) (.inl s) := by
  intro he
  rw [graph, fromEdgeSet_adj] at he
  obtain ⟨⟨u | ⟨e,i⟩, hp⟩, -⟩ := he
  · simp [edgeMap, old] at hp
  · change s(pt T c m e i.castSucc, pt T c m e i.succ) = s(Sum.inl r, Sum.inl s) at hp
    rcases Sym2.eq_iff.mp hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
    all_goals
      obtain ⟨r',hr'⟩ := first_pt_root T c m e i _ ha
      obtain ⟨s',hs'⟩ := last_pt_root T c m e i _ hb
      exact hr r' s' (hr' ▸ hs' ▸ adj_src_dst T c e)

end Erdos571.Anchor
