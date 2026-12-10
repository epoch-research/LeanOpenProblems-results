import Submission.Model
/-! Quantitative interfaces for the proof. Lengths in `Cabled P k` are `k+1`. -/
namespace E571
open SimpleGraph Finset
noncomputable section

abbrev FanV (I E : Type) (r : ℕ) := Unit ⊕ (I ⊕ (E × Fin r))
def fanpos {I E : Type} (ι : E → I) (r : ℕ) (e : E) : Fin (r+1) → FanV I E r :=
  Fin.cases (.inr (.inl (ι e))) (fun z ↦ .inr (.inr (e,z)))

def EndFanStatement := ∀ (I E : Type) [Fintype I] [Fintype E] (ι : E → I) (r j : ℕ),
  r+1 ≤ j → ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (D : ℕ) (x : V) (Y U : Finset V) (S : Finset (Word V j)), (∀ w, G.degree w ≤ D) →
  (∀ f ∈ S, IsPath G f ∧ f 0 = x ∧ f (Fin.last j) ∈ Y ∧ ∀ i, f i ∉ U) →
  N * D^(j-1) < S.card → ∃ g : FanV I E r ↪ V,
    (∀ a, g a ∉ U) ∧ (∀ i : I, G.Adj (g (.inl ())) (g (.inr (.inl i)))) ∧
    (∀ e (z : Fin r), G.Adj (g (fanpos ι r e z.castSucc)) (g (fanpos ι r e z.succ))) ∧
    (∀ e, g (fanpos ι r e (Fin.last r)) ∈ Y)

/-- Rich rectangles at the ends of short paths force the cable. -/
def RoutingStatement := ∀ (P : Pattern) (k j : ℕ), 2 ≤ j → j ≤ k+1 →
  ∃ p : ℕ, 0 < p ∧ ∀ A : ℕ, ∃ L : ℕ, 0 < L ∧ ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V) (X Y : Finset V),
    (∀ w, G.degree w ≤ D) → (∀ x ∈ X, G.Adj v x) → p ≤ X.card → p ≤ Y.card →
    D^(j-1) ≤ A * Y.card → (∀ x ∈ X, ∀ y ∈ Y, Robust G j L x y) → Cabled P k G

/-- Many paths through a fixed anchor give a rich rectangle (threshold-independent). -/
def RectangleStatement := ∀ (j M B p : ℕ) (_hj : 2 ≤ j), 0 < B → 0 < M → 0 < p →
  ∃ A T : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (v : V) (S : Finset (Word V j)), T ≤ D → (∀ w, G.degree w ≤ D) →
    (∀ f ∈ S, IsPath G f ∧ f ⟨1,by omega⟩ = v) → WindowCap S (j-1) M →
    D^j ≤ B*S.card → ∃ X Y : Finset V, (∀ x ∈ X, G.Adj v x) ∧ p ≤ X.card ∧ p ≤ Y.card ∧
    D^(j-1) ≤ A*Y.card ∧ ∀ x ∈ X, ∀ y ∈ Y, ∃ f ∈ S, endpoints f = (x,y)

def CappedStatement := ∀ (P : Pattern) (k K : ℕ), ∃ M T A : ℕ, 0 < A ∧
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), T ≤ d →
    (∀ w, d ≤ G.degree w ∧ G.degree w ≤ K*d) → ¬ Cabled P k G →
    ∃ S : Finset (Word V (k+3)), (∀ f ∈ S, IsPath G f) ∧
      WindowCap S (k+1) M ∧ Fintype.card V*d^(k+3) ≤ A*S.card

/-- Extraction of an almost regular graph, as an injective subgraph of the input. -/
def RegStatement := ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ K : ℕ, ∀ C : ℝ, 0 < C →
  ∃ B : ℝ, 0 < B ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    B*(Fintype.card V : ℝ)^(1+σ) < G.edgeFinset.card →
    ∃ (n d : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
    0 < n ∧ C*(n:ℝ)^σ < d ∧ (∀ w, d ≤ H.degree w ∧ H.degree w ≤ K*d) ∧ H ⊑ G

/-- Recursive construction of the pruned pattern. -/
def CellStepStatement := ∀ (F : Cell) (k : ℕ), 0 < Fintype.card F.E →
    0 < Fintype.card F.U → (∀ t, 0 < t → (F.pow t).Rigid) →
    ∃ F' : Cell, Fintype.card F'.U = Fintype.card F.U + k*Fintype.card F.E ∧
    Fintype.card F'.E = (k+1)*Fintype.card F.E + Fintype.card F.U ∧
    (∀ t, 0 < t → (F'.pow t).Rigid) ∧
    ∀ t, 0 < t → ∀ {V : Type} (G : SimpleGraph V), Cabled (F.pow t) k G → (F'.pow t).Into G

/-- Uniform algebraic lower bound on finite-field orders. -/
def FieldLowerStatement := ∀ (F : Cell) (a b : ℕ), Fintype.card F.U = a → Fintype.card F.E = b →
  0 < a → a ≤ b → ∃ (t p B : ℕ), 0 < t ∧ 2 ≤ p ∧ ∀ l : ℕ, 0 < l → B < p^l →
  ∃ (G : SimpleGraph (Fin (2*(p^l)^b))) (_ : DecidableRel G.Adj),
      ¬ (F.pow t).Into G ∧ (p^l)^(2*b-a) ≤ G.edgeFinset.card

end
end E571
