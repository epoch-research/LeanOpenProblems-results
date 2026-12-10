import Submission.HeavyTree
import Submission.HeavyPacking

/-! # Reading the two halves of each replacement chain

A private chain interior is either a rich-path interior or a tree arm node.
We use an explicit injection of `LiftV` into these disjoint roles; this also
handles the case of zero tree arm length. -/

namespace E571.Heavy

abbrev LeftNodes (H : Diagram) := Unit ⊕ H.V
abbrev Slots (H : Diagram) (k ell : ℕ) := LeftNodes H ⊕ (Node H ell ⊕ H.E × Fin k)

private def role (H : Diagram) (k ell : ℕ) : LiftV H (k+ell) → Slots H k ell
  | .inl false => .inl (.inl ())
  | .inl true => .inr (.inl (root H ell))
  | .inr (.inl v) => if H.side v then .inr (.inl (branch H ell v)) else .inl (.inr v)
  | .inr (.inr (e,i)) => if h : i.val < k then .inr (.inr (e,⟨i.val,h⟩))
    else .inr (.inl (arm H ell e ⟨i.val-k,by omega⟩))

private def unrole (H : Diagram) (k ell : ℕ) : Slots H k ell → LiftV H (k+ell)
  | .inl (.inl _) => .inl false
  | .inl (.inr v) => .inr (.inl v)
  | .inr (.inl (.inl _)) => .inl true
  | .inr (.inl (.inr (.inl v))) => .inr (.inl v)
  | .inr (.inl (.inr (.inr (e,i)))) => .inr (.inr (e,⟨k+i.val,by omega⟩))
  | .inr (.inr (e,i)) => .inr (.inr (e,⟨i.val,by omega⟩))

private theorem role_inj (H : Diagram) (k ell : ℕ) : Function.Injective (role H k ell) := by
  apply Function.LeftInverse.injective (g := unrole H k ell)
  rintro (b | (v | ⟨e,i⟩))
  · cases b <;> rfl
  · cases hb : H.side v <;> simp [role,hb,unrole,branch]
  · by_cases h : i.val < k
    · simp [role,h,unrole]
    · simp [role,h,unrole,arm, Nat.add_sub_of_le (show k ≤ i.val by omega)]

def read {H : Diagram} {k ell : ℕ} {V : Type} (l : LeftNodes H → V) (g : Node H ell → V)
    (p : H.E → Seq V (k+1)) : Slots H k ell → V :=
  Sum.elim l (Sum.elim g fun t => mid (p t.1) t.2)

/-- Realize each chain by a `k+1`-path from the left, followed by `ell` steps
 from the common-rich terminal back to the right branch. -/
theorem assemble {V : Type} {G : SimpleGraph V} (H : Diagram) (k ell : ℕ)
    (l : LeftNodes H → V) (g : Node H ell → V) (p : H.E → Seq V (k+1))
    (hinj : Function.Injective (read l g p))
    (hl : ∀ v, G.Adj (l (.inl ())) (l (.inr v)))
    (hr : ∀ v, G.Adj (g (root H ell)) (g (branch H ell v)))
    (harm : ∀ e i, i < ell → G.Adj (g (armAt H ell e i)) (g (armAt H ell e (i+1))))
    (hp : ∀ e, IsPath G (p e)) (hx : ∀ e, first (p e) = l (.inr (H.l e)))
    (hy : ∀ e, last (p e) = g (armAt H ell e 0)) : Lift H (k+ell) G := by
  let send := (read l g p) ∘ (role H k ell)
  refine ⟨⟨send,hinj.comp (role_inj H k ell)⟩, ?_, ?_⟩
  · intro v
    change G.Adj (send _) (send _)
    cases hv : H.side v <;> simp [send,role,read,hv,hl,hr]
  · have tailAt (e : H.E) (i : ℕ) (hi : i ≤ ell) :
        send (chainAt H (k+ell) e (k+1+i)) = g (armAt H ell e i) := by
      by_cases h : i < ell
      · have hs : k+1+i ≤ k+ell := by omega
        simp [chainAt,send,role,read,hs,armAt,h]
      · have he : i = ell := by omega
        subst i
        have hs : ¬ k+1+ell ≤ k+ell := by omega
        simp [chainAt,send,role,read,hs,H.side_r]
    have preAt (e : H.E) (t : ℕ) (ht : t ≤ k+1) :
        send (chainAt H (k+ell) e t) = p e ⟨t,by omega⟩ := by
      by_cases he : t = k+1
      · subst t; exact (tailAt e 0 (Nat.zero_le ell)).trans (hy e).symm
      cases t with
      | zero => simpa [chainAt,send,role,read,H.side_l,first] using (hx e).symm
      | succ i =>
        have hi : i < k := by omega
        have hs : i+1 ≤ k+ell := by omega
        simp [chainAt,send,role,read,hs,hi,mid]
    intro e t ht
    change G.Adj (send _) (send _)
    by_cases h : t < k+1
    · rw [preAt e t h.le, preAt e (t+1) h]
      exact (hp e).2 ⟨t,h⟩
    · let i := t-(k+1)
      have hi : i < ell := by dsimp [i]; omega
      have he : t = k+1+i := by dsimp [i]; omega
      rw [he, show k+1+i+1 = k+1+(i+1) by omega, tailAt e i hi.le, tailAt e (i+1) hi]
      exact harm e i hi

end E571.Heavy
