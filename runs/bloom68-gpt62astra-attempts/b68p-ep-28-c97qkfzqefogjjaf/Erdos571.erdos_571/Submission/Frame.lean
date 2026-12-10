import Mathlib

namespace E571
open SimpleGraph

/-- A bipartite incidence pattern, with its specified bipartition. -/
structure Shape where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  color : V → Bool
  src : E → V
  dst : E → V
  src_color : ∀ e, color (src e) = false
  dst_color : ∀ e, color (dst e) = true
  simple : Function.Injective (fun e => (src e, dst e))
attribute [instance] Shape.fv Shape.fe

structure Template where
  R : Type
  U : Type
  E : Type
  [fr : Fintype R]
  [fu : Fintype U]
  [fe : Fintype E]
  color : R ⊕ U → Bool
  src : E → R ⊕ U
  dst : E → R ⊕ U
  src_color : ∀ e, color (src e) = false
  dst_color : ∀ e, color (dst e) = true
  simple : Function.Injective (fun e => (src e, dst e))
  touched : ∀ e, (∃ u, src e = .inr u) ∨ (∃ u, dst e = .inr u)
attribute [instance] Template.fr Template.fu Template.fe

def Template.atCopy (P : Template) {I : Type*} (i : I) : P.R ⊕ P.U → P.R ⊕ (I × P.U)
  | .inl r => .inl r
  | .inr u => .inr (i,u)

def Template.forget (P : Template) {I : Type*} : P.R ⊕ (I × P.U) → P.R ⊕ P.U
  | .inl r => .inl r
  | .inr iu => .inr iu.2

@[simp] theorem Template.forget_atCopy (P : Template) {I : Type*} (i : I) (v : P.R ⊕ P.U) :
    P.forget (P.atCopy i v) = v := by cases v <;> rfl

def Template.power (P : Template) (t : ℕ) : Shape where
  V := P.R ⊕ (Fin t × P.U)
  E := Fin t × P.E
  color v := P.color (P.forget v)
  src i := P.atCopy i.1 (P.src i.2)
  dst i := P.atCopy i.1 (P.dst i.2)
  src_color _ := by simp [P.src_color]
  dst_color _ := by simp [P.dst_color]
  simple := by
    rintro ⟨i,e⟩ ⟨j,f⟩ h
    have h₁ : P.atCopy i (P.src e) = P.atCopy j (P.src f) := congrArg Prod.fst h
    have h₂ : P.atCopy i (P.dst e) = P.atCopy j (P.dst f) := congrArg Prod.snd h
    have hs := congrArg P.forget h₁
    have hd := congrArg P.forget h₂
    simp only [Template.forget_atCopy] at hs hd
    have hef := P.simple (Prod.ext hs hd)
    subst f
    suffices i = j by simp [this]
    rcases P.touched e with ⟨u,hu⟩ | ⟨u,hu⟩
    · simpa [hu, Template.atCopy] using h₁
    · simpa [hu, Template.atCopy] using h₂

def Shape.graph (S : Shape) : SimpleGraph S.V where
  Adj x y := (∃ e, S.src e = x ∧ S.dst e = y) ∨ (∃ e, S.src e = y ∧ S.dst e = x)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨e,rfl,h⟩ | ⟨e,rfl,h⟩ <;> simpa [S.dst_color,S.src_color] using congrArg S.color h⟩

def Shape.Mount (S : Shape) {W : Type} (G : SimpleGraph W) (c : W → Bool) : Prop :=
  ∃ (f : S.V ↪ W) (b : Bool), (∀ v, c (f v) = (S.color v ^^ b)) ∧ ∀ e, G.Adj (f (S.src e)) (f (S.dst e))

open scoped Classical in
def Shape.Upper (S : Shape) (x : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool),
    (∀ v w, G.Adj v w → c v ≠ c w) → ¬ S.Mount G c →
    (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card W : ℝ) ^ (1+x)

/-- Two apices, original vertices, and `k` private inner vertices for each edge. -/
abbrev Shape.Port (S : Shape) (k : ℕ) := Bool ⊕ (S.V ⊕ (S.E × Fin k))

def Shape.slot (S : Shape) (k : ℕ) (e : S.E) (i : ℕ) : S.Port k :=
  if i = 0 then .inr (.inl (S.src e)) else if h : i-1 < k then .inr (.inr (e, ⟨i-1,h⟩)) else .inr (.inl (S.dst e))

def Shape.Anchored (S : Shape) (k : ℕ) {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ f : S.Port k ↪ W, (∀ v, G.Adj (f (.inl (S.color v))) (f (.inr (.inl v)))) ∧
    (∀ e (i : ℕ), i ≤ k → G.Adj (f (S.slot k e i)) (f (S.slot k e (i+1))))

open scoped Classical in
def Shape.AnchorUpper (S : Shape) (k : ℕ) (y : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W), ¬ S.Anchored k G →
    (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card W : ℝ) ^ (1+y)

def Shape.RegBound (S : Shape) (k : ℕ) (y : ℝ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ (C : ℝ) (d₀ : ℕ), 0 < C ∧
    ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
    d₀ ≤ d → (∀ w, d ≤ G.degree w ∧ G.degree w ≤ K*d) → ¬ S.Anchored k G →
    (d : ℝ) ≤ C * (Fintype.card W : ℝ)^y

end E571
