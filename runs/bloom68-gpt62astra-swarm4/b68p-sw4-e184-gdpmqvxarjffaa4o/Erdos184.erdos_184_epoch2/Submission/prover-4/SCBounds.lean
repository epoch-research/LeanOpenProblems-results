import Submission.EGBase

/-! # Quantitative hypotheses for the cover-size exponent iteration -/

namespace EG.SC

/-- A fixed-power reduction measured in average edge density. -/
def Reduces (V : Type*) [DecidableEq V] (C : ℕ) (a : ℝ) : Prop :=
  ∀ (E : Finset (Sym2 V)) (n d : ℕ), simple E → (verts E).card ≤ n → E.card ≤ n*d →
    ∃ F ⊆ E, cost (E \ F) ≤ C*n ∧ (F.card : ℝ) ≤ (C:ℝ)*n*(1+(d:ℝ))^a

/-- Bound with cover exponent `1+e`. -/
def Budget (V : Type*) [DecidableEq V] (e : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (E : Finset (Sym2 V)) (Y : Finset V), simple E → cover E Y →
    (cost E : ℝ) ≤ A*((verts E).card + (Y.card : ℝ)^(1+e))

/-- Greedy deletion of long cycles, in a form that can pay for each deletion. -/
def Peels (V : Type*) [DecidableEq V] : Prop :=
  ∀ (E : Finset (Sym2 V)) (L : ℕ), 0 < L → ∃ H ⊆ E,
    cost (E \ H)*L ≤ 2*E.card ∧
    ∀ l : List V, l.Nodup → 3 ≤ l.length → cycEdges l ⊆ H → l.length ≤ L

end EG.SC
