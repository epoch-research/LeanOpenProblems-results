import Submission.Apex.PathPredicates
import Submission.Apex.BalanceTransform

/-! Interfaces for the critical-path and localization estimates. -/

namespace Apex

open Finset SimpleGraph Erdos571Rooted
open scoped Classical

set_option autoImplicit false

/-- Enough heavy fibres and a large left reservoir force the enlarged graph.
The bad links have length `j+1` and the subdivision paths have length `k+1`. -/
def BadEmbedding {V : Type*} [Fintype V] (F : SimpleGraph V) (χ : ProperColoring F)
    (k j a : ℕ) : Prop :=
  ∃ D M Wmax : ℕ, ∀ {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (Δ : ℕ), 0 < Δ → D ≤ Δ → (∀ v, G.degree v ≤ Δ) →
    ∀ (w : W) (X Y : Finset W) (R : W → W → Prop),
      X ⊆ G.neighborFinset w → Δ ≤ a * X.card → Y.card ≤ Δ^j →
      (∀ x ∈ X, Δ^j ≤ a * (Y.filter (R x)).card) →
      (∀ x y, R x y → ∃ P : Finset (List W), M ≤ P.card ∧
        (∀ p ∈ P, PathFrom G x (j+1) p ∧ p.getLastD x = y) ∧
        (∀ W₀ : Finset W, W₀.card ≤ Wmax → ∃ p ∈ P, Disjoint (CriticalFamily.interior p) W₀)) →
      Nonempty ((BalanceEnlarged F χ k).Copy G)

/-- Finite layout lemma. Two depth-one shrubs supply originals and private
junctions; the deeper shrub supplies originals and the remainder legs. -/
def ShrubAssembly {V : Type*} [Fintype V] (F : SimpleGraph V) (χ : ProperColoring F)
    (k j : ℕ) : Prop :=
  ∃ s N Wmax : ℕ, 0 < N ∧ ∀ {W : Type} [Fintype W] (G : SimpleGraph W)
    (w : W) (X : Finset W) (R : W → W → Prop)
    (TB : Shrub G s ((k+1) % (j+1) + 1)) (TA TJ : Shrub G s 1),
      N ≤ X.card → (∀ x ∈ X, G.Adj w x) →
      Disjoint TB.used ({w} : Finset W) →
      Disjoint TA.used (insert w TB.used) →
      Disjoint TJ.used (insert w (TA.used ∪ TB.used)) →
      Disjoint X (insert w (TJ.used ∪ (TA.used ∪ TB.used))) →
      (∀ u x, x ∈ X → R x (TB.leaf u)) →
      (∀ u x, x ∈ X → R x (TA.leaf u)) →
      (∀ u x, x ∈ X → R x (TJ.leaf u)) →
      (∀ x y, R x y → ∀ W₀ : Finset W, W₀.card ≤ Wmax →
        ∃ p : List W, PathFrom G x (j+1) p ∧ p.getLastD x = y ∧
          Disjoint (CriticalFamily.interior p) W₀) →
      Nonempty ((BalanceEnlarged F χ k).Copy G)

/-- Critical-path pruning in hosts of maximum degree at most `K*d`. -/
def CriticalEstimate {U : Type*} (H : SimpleGraph U) (L : ℕ) (K : ℝ) : Prop :=
  ∀ t : ℕ, 2 ≤ t → t ≤ L → ∀ B : ℕ, 0 < B → ∀ ε : ℝ, 0 < ε →
  ∃ cut : ℕ, ∃ d₀ : ℝ, 0 < d₀ ∧
  ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj], H.Free G →
    ∀ d : ℝ, d₀ ≤ d → (∀ v, (G.degree v : ℝ) ≤ K*d) →
    ∀ Good : ℕ → W → List W → Prop,
    (∀ u, 0 < u → u < t → ∀ x y, (CriticalFamily.fibre Good u x y).card ≤ B) →
    ((criticalPaths G Good t cut).card : ℝ) ≤ ε * (Fintype.card W : ℝ) * d^t

/-- Uniform clean-path mass in a degree window. -/
def CleanMass {U : Type*} (H : SimpleGraph U) (L : ℕ) (K : ℝ) : Prop :=
  ∃ B : ℕ, ∃ d₀ c : ℝ, 0 < B ∧ 0 < d₀ ∧ 0 < c ∧
  ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj], H.Free G →
    ∀ d : ℝ, d₀ ≤ d → (∀ v, d ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ K*d) →
    ∃ Good : ℕ → W → List W → Prop,
    (∀ t, 0 < t → t ≤ L → ∀ x y, (CriticalFamily.fibre Good t x y).card ≤ B) ∧
    c * (Fintype.card W : ℝ) * d^(L+2) ≤ ((cleanPaths G Good L).card : ℝ)

/-- After localizing, private paths give enough edges on at most `2*Δ` vertices.
Here `k+1` is the length of a replacement path, and `B` is the good-fibre cap. -/
def LocalEstimate {V : Type*} [Fintype V] (F : SimpleGraph V) (χ : ProperColoring F)
    (k B : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧
  ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (Δ : ℕ), (∀ v, G.degree v ≤ Δ) → (BalanceEnlarged F χ k).Free G →
    ∀ Good : ℕ → W → List W → Prop,
    (∀ t, 0 < t → t ≤ k+1 → ∀ x y, (CriticalFamily.fibre Good t x y).card ≤ B) →
    (cleanPaths G Good (k+1)).card ≤ C * (Fintype.card W)^2 * extremalNumber (2*Δ) F

end Apex
