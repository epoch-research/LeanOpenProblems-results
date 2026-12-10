import Submission.LiftDefs

namespace Erdos571.Rooted
open SimpleGraph

/-- Edge-indexed bipartite graph with edges oriented from false to true. -/
structure OG (V E : Type) where
  l : E → V
  r : E → V
  side : V → Bool
  hl : ∀ e, side (l e) = false
  hr : ∀ e, side (r e) = true
  inj : Function.Injective (fun e => s(l e, r e))

abbrev OG.G {V E : Type} (T : OG V E) := Lift.base T.l T.r

structure OMap {V E U F : Type} (T : OG V E) (H : OG U F) where
  v : V ↪ U
  e : E ↪ F
  left : ∀ b, H.l (e b) = v (T.l b)
  right : ∀ b, H.r (e b) = v (T.r b)
  color : ∀ a, H.side (v a) = T.side a

def OMap.trans {V E U F W B : Type} {T : OG V E} {H : OG U F} {P : OG W B}
    (f : OMap T H) (g : OMap H P) : OMap T P where
  v := f.v.trans g.v
  e := f.e.trans g.e
  left b := by simp [g.left, f.left]
  right b := by simp [g.right, f.right]
  color a := by simp [g.color, f.color]

/-- Pull back a subgraph of an indexed graph, with the same edge orientation. -/
def OG.pull {V E U F : Type} (H : OG U F) (v : V ↪ U) (e : E ↪ F)
    (l r : E → V) (hl : ∀ i, H.l (e i) = v (l i)) (hr : ∀ i, H.r (e i) = v (r i)) : OG V E where
  l := l
  r := r
  side w := H.side (v w)
  hl i := by rw [← hl]; exact H.hl _
  hr i := by rw [← hr]; exact H.hr _
  inj := by
    intro i j h
    apply e.injective
    apply H.inj
    dsimp only
    rw [hl, hr, hl, hr]
    exact congrArg (Sym2.map v) h

/-- No edge of this graph has both endpoints among the roots. -/
def OG.Touches {R A B : Type} (T : OG (R ⊕ A) B) : Prop :=
  ∀ b, (∃ a, T.l b = .inr a) ∨ (∃ a, T.r b = .inr a)

def incl {R A Z : Type} (z : Z) : R ⊕ A → R ⊕ Z × A
  | .inl r => .inl r
  | .inr a => .inr (z,a)

def forgetZ {R A Z : Type} : R ⊕ Z × A → R ⊕ A
  | .inl r => .inl r
  | .inr za => .inr za.2

@[simp] theorem forgetZ_incl {R A Z : Type} (z : Z) (w : R ⊕ A) : forgetZ (incl z w) = w := by cases w <;> rfl

/-- The `Z`-fold rooted power only shares the root vertices. -/
def OG.blow {R A B : Type} (T : OG (R ⊕ A) B) (Z : Type) (ht : T.Touches) : OG (R ⊕ Z × A) (Z × B) where
  l e := incl e.1 (T.l e.2)
  r e := incl e.1 (T.r e.2)
  side w := T.side (forgetZ w)
  hl e := by simp [T.hl]
  hr e := by simp [T.hr]
  inj := by
    rintro ⟨z, b⟩ ⟨z', b'⟩ hi
    change s(incl z (T.l b), incl z (T.r b)) = s(incl z' (T.l b'), incl z' (T.r b')) at hi
    have hh := congrArg (Sym2.map forgetZ) hi
    have bb : b = b' := T.inj (by simpa using hh)
    subst b'
    rcases Sym2.eq_iff.mp hi with ⟨h,h'⟩ | ⟨h,h'⟩
    · have hz : z = z' := by
        rcases ht b with ⟨a,ha⟩ | ⟨a,ha⟩
        · simpa [ha,incl] using h
        · simpa [ha,incl] using h'
      simp [hz]
    · have hbad : T.l b = T.r b := by simpa using congrArg forgetZ h
      have := congrArg T.side hbad
      simp [T.hl,T.hr] at this

end Erdos571.Rooted
