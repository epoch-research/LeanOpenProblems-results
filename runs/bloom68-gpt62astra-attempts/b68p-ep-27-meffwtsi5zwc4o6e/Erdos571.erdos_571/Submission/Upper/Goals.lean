import Submission.Upper.Defs
/-! # Components of the transfer -/
namespace TuranLift
open SimpleGraph Fintype Finset Function

def MomentDichotomy : Prop := ∀ h m : ℕ, ∃ B : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (D : ℕ), (∀ v, G.degree v ≤ D) →
  SmallMom G (h+1) B D ∨ (0 < h ∧ m * bad G (h+1) < mom G (h+1))

noncomputable def stat {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (i j : Fin (k+1))
    (p : V → V → Prop) : ℕ := by classical exact ∑ x : V, ∑ y : V,
      (((walks G k x y) ×ˢ (walks G k x y)).filter fun ab => p (ab.1 i) (ab.2 j)).card

def Rotate : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (h : ℕ) (p : V → V → Prop),
  stat G (h+1) 1 ⟨h,by omega⟩ p = stat G (h+1) 0 (Fin.last (h+1)) p

def Roomy {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (x y : V) (m : ℕ) :=
  ∀ S : Finset V, S.card ≤ m → ∃ p ∈ walks G k x y, Injective p ∧ ∀ i, i ≠ 0 → i ≠ Fin.last k → p i ∉ S

def Layout {V W E : Type} [Fintype V] [Fintype W] [Fintype E] (P : Pattern W E) (h : ℕ) (G : SimpleGraph V) :=
  ∃ f : Bool ⊕ W ↪ V, (∀ w, G.Adj (f (.inl (P.side w))) (f (.inr w))) ∧
    ∀ e, Roomy G (h+1) (f (.inr (P.lo e))) (f (.inr (P.hi e))) (Fintype.card (EV W E h))

def LargeLayout : Prop := ∀ {W E : Type} [Fintype W] [Fintype E] (P : Pattern W E), P.Proper →
  ∀ h : ℕ, 0<h → ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    m * bad G (h+1) < mom G (h+1) → Layout P h G

def ManyGood : Prop := ∀ h K B : ℕ, ∃ M C d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
    SmallMom G (h+1) B (K*d) → Fintype.card V * d^(h+3) ≤ C * (goodPaths G (h+1) M).card

def Layers {V : Type} [Fintype V] (G : SimpleGraph V) (h M : ℕ) (S : Finset (Fin (h+4) → V)) :=
    (∀ p ∈ S, GoodPath G (h+1) M p) ∧
    ∃ x y : V, ∃ col : V → Fin (h+4), ∀ p ∈ S, p 0 = x ∧ p (Fin.last _) = y ∧ ∀ i, col (p i) = i

def LayerSelection : Prop := ∀ h : ℕ, ∃ c : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (M : ℕ),
  ∃ S : Finset (Fin (h+4) → V), Layers G h M S ∧ (goodPaths G (h+1) M).card ≤ c * Fintype.card V ^ 2 * S.card

def ShadowExtraction : Prop := ∀ h M : ℕ, ∃ c : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Fin (h+4) → V)) (D : ℕ), S.Nonempty → Layers G h M S → (∀ v, G.degree v ≤ D) →
    ∃ (W E : Type) (_ : Fintype W) (_ : Fintype E) (P : Pattern W E), P.Simple ∧ P.Proper ∧
      Fintype.card W ≤ 2*D ∧ S.card ≤ c * Fintype.card E ∧ P.expanded h ⊑ G

def Regularization : Prop := ∀ {W : Type} (H : SimpleGraph W) (γ : ℝ), 0 < γ → γ < 1 → RegUpper H γ → Upper H γ

def Transfer : Prop := ∀ {W E : Type} [Fintype W] [Fintype E] (P : Pattern W E) (h : ℕ) (β : ℝ),
  P.Simple → P.Proper → P.Rigid → 0 ≤ β → β < 1 → Upper P.graph β →
    Upper (P.expanded h) (1 / ((h:ℝ)+2-β))

end TuranLift
