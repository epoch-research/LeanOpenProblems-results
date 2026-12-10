import Mathlib

/-! Interfaces for the two-capped subdivision argument. Paths have a specified order. -/
namespace E571
open SimpleGraph Finset Function

structure Pat where
  l : ℕ
  r : ℕ
  e : ℕ
  left : Fin e → Fin l
  right : Fin e → Fin r

def Pat.Simple (P : Pat) := Function.Injective (fun e : Fin P.e ↦ (P.left e, P.right e))

abbrev Pat.Vert (P : Pat) := Fin P.l ⊕ Fin P.r
abbrev Seq (V : Type) (j : ℕ) := Fin (j+1) → V

def win {V : Type} {n : ℕ} (p : Seq V n) (i j : ℕ) (h : i+j ≤ n) : Seq V j :=
  fun u ↦ p ⟨i+u.val, by omega⟩

def Path {V : Type} (G : SimpleGraph V) {j : ℕ} (p : Seq V j) : Prop :=
  Injective p ∧ ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

noncomputable def fiber {V : Type} {j : ℕ} (S : Finset (Seq V j)) (x y : V) :=
  open Classical in S.filter fun p ↦ p 0 = x ∧ p (Fin.last j) = y

noncomputable def rich {V : Type} {j : ℕ} (S : Finset (Seq V j)) (f : ℕ) :=
  open Classical in S.filter fun p ↦ f < (fiber S (p 0) (p (Fin.last j))).card

noncomputable def admissible {V : Type} [Fintype V] (G : SimpleGraph V)
    (good : ∀ j, Finset (Seq V j)) (j : ℕ) : Finset (Seq V j) :=
  open Classical in univ.filter fun p ↦ Path G p ∧ ∀ i l (h : i+l ≤ j), 0 < l → l < j → win p i l h ∈ good l

/-- A copy in a two-colored host, up to a single interchange of the sides. -/
def Fits {V : Type} (P : Pat) (G : SimpleGraph V) (col : V → Bool) : Prop :=
  ∃ z : P.Vert ↪ V, (∀ e, G.Adj (z (.inl (P.left e))) (z (.inr (P.right e)))) ∧
    ∃ b : Bool, (∀ i, col (z (.inl i)) = b) ∧ (∀ i, col (z (.inr i)) = !b)

def Proper {V : Type} (G : SimpleGraph V) (col : V → Bool) := ∀ ⦃x y⦄, G.Adj x y → col x ≠ col y

abbrev CapV (P : Pat) (m : ℕ) := Bool ⊕ (P.Vert ⊕ (Fin P.e × Fin m))
abbrev cap {P : Pat} {m : ℕ} (b : Bool) : CapV P m := .inl b
abbrev port {P : Pat} {m : ℕ} (v : P.Vert) : CapV P m := .inr (.inl v)
abbrev mid {P : Pat} {m : ℕ} (e : Fin P.e) (h : Fin m) : CapV P m := .inr (.inr (e,h))

def track (P : Pat) (m : ℕ) (e : Fin P.e) : Seq (CapV P m) (m+1) :=
  Fin.cases (port (.inl (P.left e))) (Fin.lastCases (port (.inr (P.right e))) (mid e))

/-- A private route of length `m+1` for each indexed edge, with two short caps. -/
def Route {V : Type} (P : Pat) (m : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ z : CapV P m ↪ V,
    (∀ i : Fin P.l, G.Adj (z (cap false)) (z (port (.inl i)))) ∧
    (∀ i : Fin P.r, G.Adj (z (cap true)) (z (port (.inr i)))) ∧
    ∀ (e : Fin P.e) (i : Fin (m+1)), G.Adj (z (track P m e i.castSucc)) (z (track P m e i.succ))

/-- Uniform extremal bound in a host with specified bipartition. -/
def Upper (P : Pat) (β : ℝ) : Prop := ∃ C : ℕ, ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → Bool), Proper G col → ¬ Fits P G col →
      (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1+β)

end E571
