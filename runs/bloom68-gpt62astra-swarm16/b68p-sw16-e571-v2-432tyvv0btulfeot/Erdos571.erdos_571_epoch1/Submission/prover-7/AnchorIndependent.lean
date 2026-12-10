import Submission.AnchorGraph

/-! Independence of old and new roots under the anchored operator. -/

namespace Erdos571.AnchorGraph

open SimpleGraph

variable {V R A : Type*}

theorem isBipartite_of_proper {H : SimpleGraph V} {c : V → Bool} (hc : Proper H c) :
    H.IsBipartite := by
  let f (v : V) : Fin 2 := if c v then 1 else 0
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  have hne := hc hxy
  cases hx : c x <;> cases hy : c y <;> simp_all [f]

variable (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool)

private lemma old_root_preimage (k : ℕ) (v : R ⊕ A) (r : NewRoot R)
    (h : old T c k v = .inl r) : ∃ t : R, v = .inl t := by
  cases v with
  | inl t => exact ⟨t,rfl⟩
  | inr a => cases h

private lemma atStep_root_index (k : ℕ) (e : OE T c) (i : Fin (k+2)) (r : NewRoot R)
    (h : atStep T c k e i = .inl r) : i.val = 0 ∨ i.val = k+1 := by
  unfold atStep at h
  split_ifs at h with h₀ h₁
  · exact Or.inl h₀
  · exact Or.inr h₁
  · cases h

/-- The extra apices are adjacent only to free vertices. -/
theorem root_independent (h : ∀ r t : R, ¬T.Adj (.inl r) (.inl t)) (k : ℕ) (r t : NewRoot R) :
    ¬(graph T c k).Adj (.inl r) (.inl t) := by
  intro hrt
  obtain ⟨e,he⟩ := (adj_iff _ _ _).mp hrt
  rcases e with a|⟨e,i⟩
  · rcases Sym2.eq_iff.mp he with ⟨_,hb⟩|⟨_,hb⟩ <;> cases hb
  · have hn (u v : NewRoot R) (hu : atStep T c k e i.castSucc = .inl u)
        (hv : atStep T c k e i.succ = .inl v) : False := by
      have hu' := atStep_root_index _ _ _ e i.castSucc _ hu
      have hv' := atStep_root_index _ _ _ e i.succ _ hv
      simp only [Fin.val_castSucc,Fin.val_succ] at hu' hv'
      have h₀ : k = 0 := by omega
      subst k
      have hi : i = 0 := Fin.ext (by simp)
      subst i
      change old T c 0 e.val.1 = .inl u at hu
      change old T c 0 e.val.2 = .inl v at hv
      obtain ⟨r',hr⟩ := old_root_preimage _ _ _ _ _ hu
      obtain ⟨t',ht⟩ := old_root_preimage _ _ _ _ _ hv
      exact h r' t' (hr ▸ ht ▸ e.property.1)
    rcases Sym2.eq_iff.mp he with ⟨hu,hv⟩|⟨hu,hv⟩ <;> exact hn _ _ hu hv

end Erdos571.AnchorGraph
