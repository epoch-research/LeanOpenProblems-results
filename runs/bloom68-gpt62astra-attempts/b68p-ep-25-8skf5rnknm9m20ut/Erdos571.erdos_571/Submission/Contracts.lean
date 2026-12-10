import Submission.Framework

namespace E571
open SimpleGraph Finset Function

/-- An ordinary high-minimum-degree two-layer graph, and prescribed rich links to its first layer. -/
structure Reservoir {V : Type} (G : SimpleGraph V) (h j M : ℕ) where
  s : V
  x : Fin h ↪ V
  adjx : ∀ i, G.Adj s (x i)
  Y : Finset V
  Z : Finset V
  nonemptyY : Y.Nonempty
  nonemptyZ : Z.Nonempty
  minY : ∀ y ∈ Y, M ≤ (open Classical in Z.filter (G.Adj y)).card
  minZ : ∀ z ∈ Z, M ≤ (open Classical in Y.filter (G.Adj z)).card
  link : ∀ i y, y ∈ Y → ∀ B : Finset V, B.card ≤ M → ∃ p : Seq V j,
    Path G p ∧ p 0 = x i ∧ p (.last j) = y ∧
    ∀ t : Fin (j+1), t ≠ 0 → t ≠ .last j → p t ∉ B

def HighExtraction : Prop := ∀ (h j M K B F : ℕ), 0 < h → 2 ≤ j → 0 < M → 0 < K → 0 < B →
  ∃ L D : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool), Proper G col → ∀ d ≥ D, 0 < d → (∀ v, G.degree v ≤ K*d) →
    ∀ good : ∀ i, Finset (Seq V i), (∀ i, 0 < i → i < j → ∀ x y, (fiber (good i) x y).card ≤ F) →
    Fintype.card V * d^j ≤ B * (rich (admissible G good j) L).card → Nonempty (Reservoir G h j M)

def HighRouting : Prop := ∀ (P : Pat) (m j : ℕ), 2 ≤ j → j ≤ m+1 →
  ∃ h M : ℕ, 0 < h ∧ 0 < M ∧ ∀ {V : Type} {G : SimpleGraph V}, Reservoir G h j M → Route P m G

noncomputable def tame {V : Type} [Fintype V] (G : SimpleGraph V) (good : ∀ i, Finset (Seq V i))
    (m : ℕ) : Finset (Seq V (m+3)) := open Classical in
  univ.filter fun p ↦ Path G p ∧ ∀ i l (h : i+l ≤ m+3), 0 < l → l ≤ m+1 → win p i l h ∈ good l

def LowCounting : Prop := ∀ (P : Pat) (m K F : ℕ) (β : ℝ), 0 ≤ β → β < 1 → P.Simple → Upper P β →
  ∃ C : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    0 < d → (∀ v, G.degree v ≤ K*d) → ¬ Route P m G →
    ∀ good : ∀ i, Finset (Seq V i), (∀ i, 0 < i → i ≤ m+1 → ∀ x y, (fiber (good i) x y).card ≤ F) →
    ((tame G good m).card : ℝ) ≤ C * (Fintype.card V : ℝ)^2 * (d : ℝ)^(1+β)

def GoodCounting : Prop := HighExtraction → HighRouting → ∀ (P : Pat) (m K : ℕ), 0 < K →
  ∃ B F D : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool), Proper G col → ∀ d ≥ D, 0 < d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
    ¬ Route P m G → ∃ good : ∀ i, Finset (Seq V i),
      (∀ i, 0 < i → i ≤ m+1 → ∀ x y, (fiber (good i) x y).card ≤ F) ∧
      Fintype.card V * d^(m+3) ≤ B * (tame G good m).card

def RegBound (P : Pat) (m : ℕ) (η : ℝ) : Prop := ∀ K : ℕ, 0 < K → ∃ C : ℕ,
  ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool), Proper G col → ∀ d : ℕ, 0 < d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
    ¬ Route P m G → (d:ℝ) ≤ C * (Fintype.card V : ℝ)^η

def RouteUpper (P : Pat) (m : ℕ) (η : ℝ) : Prop := ∃ C : ℕ, ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Route P m G →
    (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1+η)

def Regularization : Prop := ∀ (P : Pat) (m : ℕ) (η : ℝ), 0 < η → η ≤ 1 → RegBound P m η → RouteUpper P m η

def Transfer : Prop := ∀ (P : Pat) (m : ℕ) (β : ℝ), 0 ≤ β → β < 1 → P.Simple → Upper P β → RouteUpper P m (1/((m:ℝ)+2-β))

end E571
