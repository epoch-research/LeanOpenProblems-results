import Submission.Proof.Work.SplitRoot32

/-! # The exact original-label low quotient-rank submask -/

noncomputable section
namespace Erdos1083.SecLow28
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 Module Submodule
open scoped Classical
variable {d e L : ℕ} {i : SplitInput RealCanon d e 0 L} {X Y : Finset (Space i.A.V)}

abbrev core (T : Charts i X Y 0 0) (S : Set (Pt (width d 0))) :=
  LinearMap.BilinForm.orthogonal (AmbientForm i.A) (span ℝ ((chart T.blue i.hdim).F '' S))

def low (T : Charts i X Y 0 0) (S : Set (Pt (width d 0)))
    (E : Finset (Space i.A.V × Space i.A.V)) :=
  E.filter fun z ↦ finrank ℝ (z.1.map (core T S).mkQ) ≤ 1

/-- The ordinary small-quotient price on the original parent, before any data. -/
def LowRule (d e L : ℕ) (ε C : ℝ) : Prop :=
  ∀ (i : SplitInput RealCanon d e 0 L) {X Y : Finset (Space i.A.V)} (T : Charts i X Y 0 0)
    (S : Set (Pt (width d 0))), S ⊆ T.blueRoot → (d-e)+d-1 ≤ RealRank.dim S →
    ∀ E : Finset (Space i.A.V × Space i.A.V), E ⊆ (splitFamily RealCanon d e 0 L).flags i →
      E ⊆ X ×ˢ Y → (∀ z ∈ E, T.by' z.2 ∈ S) →
      ((low T S E).card : ℝ) ≤ C * price (d-e) d i.R ε

end Erdos1083.SecLow28
