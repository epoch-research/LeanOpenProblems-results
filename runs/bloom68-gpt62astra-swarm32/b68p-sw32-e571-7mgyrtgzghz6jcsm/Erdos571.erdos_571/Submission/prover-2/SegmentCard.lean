import FormalConjecturesUtil

/-! Counting edge sets obtained by subdividing named edges and adjoining anchor edges. -/

namespace Erdos571

open SimpleGraph Function

theorem pathStep_injective {k : ℕ} {V : Type*} (p : Fin (k+1) → V) (hp : Injective p) :
    Injective (fun i : Fin k => s(p i.castSucc, p i.succ)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact Fin.ext (congrArg (@Fin.val (k+1)) (hp h₁))
  · have h₁' := congrArg Fin.val (hp h₁)
    have h₂' := congrArg Fin.val (hp h₂)
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁' h₂'
    omega

theorem namedSegments_injective {k : ℕ} {E V : Type*} (path : E → Fin (k+1) → V)
    (hpath : ∀ e, Injective (path e))
    (hmid : ∀ {e f : E} {i j : Fin (k+1)}, 0 < i.val → i.val < k →
      path e i = path f j → e = f)
    (hone : k = 1 → Injective (fun e : E => s(path e 0, path e (Fin.last k)))) :
    Injective (fun q : E × Fin k => s(path q.1 q.2.castSucc, path q.1 q.2.succ)) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  change s(path e i.castSucc, path e i.succ) = s(path f j.castSucc, path f j.succ) at h
  have he : e = f := by
    by_cases hk : k = 1
    · subst k
      have hi : i = 0 := Subsingleton.elim ..
      have hj : j = 0 := Subsingleton.elim ..
      subst i j
      exact hone rfl h
    · have hir := i.isLt
      have hmid₁ : 0 < i.val ∨ (i.val + 1 < k) := by omega
      rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        rcases hmid₁ with hmid₁ | hmid₂
      · exact hmid hmid₁ hir ha
      · exact hmid (Nat.zero_lt_succ _) hmid₂ hb
      · exact hmid hmid₁ hir ha
      · exact hmid (Nat.zero_lt_succ _) hmid₂ hb
  subst f
  have hij := pathStep_injective (path e) (hpath e) h
  cases hij
  rfl

theorem natCard_namedEdges {E V : Type*} (name : E → Sym2 V) (hn : Injective name)
    (H : SimpleGraph V) (hr : H.edgeSet = Set.range name) :
    Nat.card H.edgeSet = Nat.card E := hr ▸ Nat.card_range_of_injective hn

theorem natCard_two_edge_lists {E F V : Type*} [Finite E] [Finite F]
    (n : E → Sym2 V) (m : F → Sym2 V) (hn : Injective n) (hm : Injective m)
    (hd : ∀ e f, n e ≠ m f) (G : SimpleGraph V)
    (hr : G.edgeSet = Set.range n ∪ Set.range m) :
    Nat.card G.edgeSet = Nat.card E + Nat.card F := by
  let enum : E ⊕ F → Sym2 V := Sum.elim n m
  have he : Injective enum := by
    intro u v h
    cases u with
    | inl e =>
      cases v with
      | inl e' => exact congrArg Sum.inl (hn h)
      | inr f => exact (hd e f h).elim
    | inr f =>
      cases v with
      | inl e => exact (hd e f h.symm).elim
      | inr f' => exact congrArg Sum.inr (hm h)
  have hr' : G.edgeSet = Set.range enum := by rw [hr]; ext z; simp [enum, Set.mem_range]
  rw [natCard_namedEdges enum he G hr', Nat.card_sum]

end Erdos571