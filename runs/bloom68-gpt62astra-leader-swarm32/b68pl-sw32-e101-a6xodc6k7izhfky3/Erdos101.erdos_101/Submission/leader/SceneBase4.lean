import FormalConjecturesUtil

/-! Notation for a direction graph and its two additive inputs. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Scene4

abbrev P := ℝ × ℝ
abbrev V := P × ℝ

def Cap {W : Type*} [AddCommGroup W] [Module ℝ W] (S : Finset W) : Prop :=
  ∀ p v : W, (S.filter fun x ↦ ∃ t : ℝ, x = p + t • v).card ≤ 4

def dir (x y : V) : P := (x.2-y.2)⁻¹ • (x.1-y.1)
def pr (u : P) (x : V) : P := x.1 - x.2 • u
def Adj (B : Finset P) (x y : V) : Prop := x.2 ≠ y.2 ∧ dir x y ∈ B

def mapH {W : Type*} [AddCommGroup W] [Module ℝ W] (h : W × ℝ) (t : W) : W := h.1+h.2 • t

/-- Elekes rich-affine dichotomy after a generic projection. -/
def RichHom (W : Type*) [AddCommGroup W] [Module ℝ W] : Prop :=
  ∀ K : ℕ, 0<K → ∃ C N : ℕ, 0<C ∧ ∀ n ≥ N, ∀ (F : Finset (W×ℝ)) (A B : Finset W),
    F.card ≤ K*n → A.card ≤ K*n → B.card ≤ K*n → n ≤ K*F.card →
    (∀ h ∈ F, h.2 ≠ 0 ∧ n ≤ K*(A.filter fun t ↦ mapH h t ∈ B).card) →
    (∃ a : ℝ, n ≤ C*(F.filter fun h ↦ h.2=a).card) ∨
      ∃ t q : W, n ≤ C*(F.filter fun h ↦ mapH h t=q).card

/-- A cap cannot have many restricted differences in a small set (bipartite BSG). -/
def NoDiff (W : Type*) [AddCommGroup W] [Module ℝ W] : Prop :=
  ∀ K : ℕ, 0<K → ∃ N : ℕ, ∀ n ≥ N, ∀ (X Y T : Finset W),
    X.card ≤ K*n → Y.card ≤ K*n → T.card ≤ K*n → Cap Y →
      K*((X ×ˢ Y).filter fun xy ↦ xy.2-xy.1∈T).card < n^2

end Scene4
