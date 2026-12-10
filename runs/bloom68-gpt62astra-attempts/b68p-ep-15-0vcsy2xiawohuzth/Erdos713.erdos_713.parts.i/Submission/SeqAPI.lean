import Submission.BudgetAPI

/-! Sequential forms of the counting estimates; all vertex counts include isolates. -/
namespace E713
open SimpleGraph Finset Filter Topology
open scoped Classical
noncomputable section

def TrimBound : Prop := ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), H.Free G →
  ∃ G' ≤ G, DegTrim D G' ∧ ec G ≤ ec G' + ε * size32 (Fintype.card V)

def variance {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ v, ((G.degree v : ℝ) - 2 * Real.sqrt (Fintype.card V))^2

def EdgeLimit (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) : Prop :=
  Tendsto (fun i => ec (G i) / size32 (n i)) atTop (𝓝 1)

def HasLayoutSeq (n : ℕ → ℕ) : Prop :=
  ∃ (G : ∀ i, SimpleGraph (Fin (n i))) (L : ∀ i, Layout (G i)) (D : ℝ),
    (∀ i, H.Free (G i)) ∧ (∀ i, DegTrim D (G i)) ∧ EdgeLimit n G ∧
    Tendsto (fun i => (layoutErr (L i) : ℝ)/(n i : ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun i => variance (G i)/(n i : ℝ)^2) atTop (𝓝 0)

def HasSeedSeq (n : ℕ → ℕ) : Prop :=
  ∃ (m : ℕ → ℕ) (B : ∀ i, SimpleGraph (Fin (m i))), Tendsto m atTop atTop ∧
    Tendsto (fun i => 4*(m i : ℝ)/(n i : ℝ)) atTop (𝓝 1) ∧ (∀ i, F.Free (B i)) ∧
    Tendsto (fun i => 2*ec (B i)/size32 (m i)) atTop (𝓝 1) ∧
    Tendsto (fun i => (excess (B i) 1 : ℝ)/(m i : ℝ)^2) atTop (𝓝 0)

end
end E713
