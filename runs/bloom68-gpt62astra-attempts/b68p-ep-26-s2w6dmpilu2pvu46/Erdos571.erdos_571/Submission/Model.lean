import FormalConjecturesUtil

/-! Finite bipartite edge patterns, their clean rooted powers, and path layouts. -/

namespace E571
open SimpleGraph Finset Function
noncomputable section

structure Pattern where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  l : E → V
  r : E → V
  col : V → Bool
  cl : ∀ e, col (l e) = false
  cr : ∀ e, col (r e) = true
attribute [instance] Pattern.fv Pattern.fe

def Pattern.Into (P : Pattern) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : P.V ↪ V, ∀ e, G.Adj (f (P.l e)) (f (P.r e))

def Pattern.Rigid (P : Pattern) : Prop := ∀ c : P.V → Bool, (∀ e, c (P.l e) ≠ c (P.r e)) →
  (c = P.col ∨ c = fun v ↦ !(P.col v))

def Forces (P : Pattern) (s : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    C * (Fintype.card V : ℝ) ^ (1+s) < G.edgeFinset.card → P.Into G

structure Cell where
  R : Type
  U : Type
  E : Type
  [fr : Fintype R]
  [fu : Fintype U]
  [fe : Fintype E]
  l : E → R ⊕ U
  r : E → R ⊕ U
  col : R ⊕ U → Bool
  cl : ∀ e, col (l e) = false
  cr : ∀ e, col (r e) = true
  inj : Injective fun e ↦ (l e,r e)
  privateEnd : ∀ e, (∃ u, l e = Sum.inr u) ∨ (∃ u, r e = Sum.inr u)
attribute [instance] Cell.fr Cell.fu Cell.fe

def Cell.lift (F : Cell) {t : ℕ} (i : Fin t) : F.R ⊕ F.U → F.R ⊕ (Fin t × F.U) :=
  Sum.map id fun u ↦ (i,u)

def Cell.pow (F : Cell) (t : ℕ) : Pattern where
  V := F.R ⊕ (Fin t × F.U)
  E := Fin t × F.E
  l := fun (i,e) ↦ F.lift i (F.l e)
  r := fun (i,e) ↦ F.lift i (F.r e)
  col := fun x ↦ F.col (Sum.map id Prod.snd x)
  cl := fun (i,e) ↦ by convert F.cl e using 2; dsimp only; cases F.l e <;> rfl
  cr := fun (i,e) ↦ by convert F.cr e using 2; dsimp only; cases F.r e <;> rfl

def Pattern.graph (P : Pattern) : SimpleGraph P.V :=
  SimpleGraph.fromRel fun x y ↦ ∃ e, x=P.l e ∧ y=P.r e

abbrev CV (P : Pattern) (k : ℕ) := Bool ⊕ (P.V ⊕ (P.E × Fin k))

def cpos (P : Pattern) (k : ℕ) (e : P.E) (i : Fin (k+2)) : CV P k :=
  if h : i.val = 0 then .inr (.inl (P.l e)) else if h' : i.val=k+1 then .inr (.inl (P.r e))
  else .inr (.inr (e, ⟨i.val-1, by have := i.isLt; omega⟩))

def Cabled (P : Pattern) (k : ℕ) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : CV P k ↪ V,
    (∀ a : P.V, G.Adj (f (.inl (P.col a))) (f (.inr (.inl a)))) ∧
    ∀ e (i : Fin (k+1)), G.Adj (f (cpos P k e i.castSucc)) (f (cpos P k e i.succ))

abbrev Word (V : Type) (j : ℕ) := Fin (j+1) → V

def IsPath {V : Type} (G : SimpleGraph V) {j : ℕ} (p : Word V j) : Prop :=
  Injective p ∧ ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

def segment {V : Type} {j : ℕ} (p : Word V j) (a l : ℕ) (h : a+l≤j) : Word V l :=
  fun i ↦ p ⟨a+i, by have := i.isLt; omega⟩

def paths {V : Type} [Fintype V] (G : SimpleGraph V) (j : ℕ) : Finset (Word V j) :=
  by classical exact univ.filter (IsPath G)

def endpoints {V : Type} {j : ℕ} (p : Word V j) := (p 0, p (Fin.last j))

def Avoids {V : Type} {j : ℕ} (p : Word V j) (Z : Finset V) : Prop :=
  ∀ i : Fin (j+1), i.val ≠ 0 → i.val ≠ j → p i ∉ Z

def Robust {V : Type} [Fintype V] (G : SimpleGraph V) (j L : ℕ) (x y : V) : Prop :=
  ∀ Z : Finset V, Z.card ≤ L → L ≤ (show ℕ from by classical exact ((paths G j).filter
    (fun p ↦ endpoints p = (x,y) ∧ Avoids p Z)).card)

def Cap {V : Type} {j : ℕ} (S : Finset (Word V j)) (M : ℕ) : Prop :=
  ∀ xy : V × V, (show ℕ from by classical exact (S.filter (fun p ↦ endpoints p = xy)).card) ≤ M

def WindowCap {V : Type} {j : ℕ} (S : Finset (Word V j)) (m M : ℕ) : Prop :=
  ∀ (a l : ℕ) (h : a + l ≤ j), 0 < l → l ≤ m → Cap (by classical exact S.image (fun p ↦ segment p a l h)) M

end
end E571
