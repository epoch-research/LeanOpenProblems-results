import Submission.Petals
import Submission.LightDefs

open SimpleGraph
namespace Erdos571.Anchor

/-- Endpoints with a private linearly ordered list of interior vertices. -/
def along {V : Type*} {h : ℕ} (u w : V) (p : Fin h → V) : Fin (h+2) → V :=
  Fin.cases u (Fin.lastCases w p)

/-- Generic data of a routed graph, with two anchors and private interiors. -/
abbrev ModelV (U E : Type) (h : ℕ) := U ⊕ Bool ⊕ (E × Fin h)

def mNode {U E : Type} {h : ℕ} (l r : E → U) (e : E) : Fin (h+2) → ModelV U E h :=
  along (.inl (l e)) (.inl (r e)) (fun j => .inr (.inr (e,j)))

def Model {U E V : Type} (G : SimpleGraph V) (h : ℕ) (l r : E → U) (side : U → Bool) : Prop :=
  ∃ f : ModelV U E h ↪ V,
    (∀ u : U, G.Adj (f (.inr (.inl (side u)))) (f (.inl u))) ∧
    ∀ (e : E), Walking G (l := h+1) (f ∘ mNode l r e)

/-- The coloring and connectivity data used in the anchored induction. -/
structure Good {R A B : Type} (D : Lower.Pattern R A B) where
  side : R ⊕ A → Bool
  color_edge : ∀ b, side (D.left b) ≠ side (D.right b)
  both : ∀ s : Bool, ∃ a, side (.inr a) = s
  connected : ∀ t : ℕ, 0 < t → (D.power t).Preconnected

def pSide {R A T : Type} (side : R ⊕ A → Bool) : Lower.Pattern.V R A T → Bool :=
  side ∘ Sum.map id Prod.snd

def pLeft {R A B T : Type} (D : Lower.Pattern R A B) (e : T × B) : Lower.Pattern.V R A T :=
  Lower.Pattern.petal e.1 (D.left e.2)

def pRight {R A B T : Type} (D : Lower.Pattern R A B) (e : T × B) : Lower.Pattern.V R A T :=
  Lower.Pattern.petal e.1 (D.right e.2)

end Erdos571.Anchor
