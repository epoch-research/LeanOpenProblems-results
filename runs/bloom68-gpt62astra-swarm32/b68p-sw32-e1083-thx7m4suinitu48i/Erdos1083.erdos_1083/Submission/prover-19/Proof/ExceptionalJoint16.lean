import Submission.Proof.Work.JointCalls19
import Submission.Proof.NarrowInputs16

/-! .                                                                           -/

namespace Erdos1083.ExceptionalJoint16
open Module (finrank)
open Finset QuadraticMap PolarClaims5 PolarJoint19

theorem low_rank_selected {d e L : ℕ} {ε : ℝ} (he : 0 < e) (ht : e+1 < d) (hL : 2 ≤ L)
    (hε : 0 < ε) (calls : SplitGate d e 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (K : Space V), finrank ℝ K ≤ e+1 → ∀ (R : ℕ), 1 ≤ R →
      ∀ (X Y Z : Finset (Space V)), Good (RealCanon (associated Q)) d e R X →
      Good (RealCanon (associated Q)) d 0 R Y → Z ⊆ X →
      (∀ U ∈ Z, Perp (associated Q) U U ∧ finrank ℝ U = e+1) →
      (∀ U ∈ Z, finrank ℝ (U.map K.mkQ) ≤ 1) →
      ∀ E ⊆ ordinary (associated Q) d e 0 R L X Y,
        (∀ z ∈ E, z.1 ∈ Z ∧ z.2 ≤ LinearMap.BilinForm.orthogonal (associated Q) K) →
        (E.card : ℝ) ≤ C * price (d-e) d R ε :=
  NarrowInputs16.low_rank_selected he ht hL hε.le
    (calls.promoted (e+1) 0 ht (by omega) (by omega) L hL ε hε)
    (by simpa only [Nat.sub_zero] using calls.starTerm .witt (by omega) 0 (by omega) ε hε)
    (calls.smaller (d-e) 0 0 (by omega) (by omega) (by omega) L hL ε hε)

theorem nonnull_star_selected {d e : ℕ} {ε : ℝ} (hed : e < d) (hε : 0 < ε)
    (calls : SplitGate d e 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (R : ℕ), 1 ≤ R → ∀ (X Y : Finset (Space V)), Good (RealCanon (associated Q)) d e R X →
      Good (RealCanon (associated Q)) d 0 R Y → ∀ L, ∀ E ⊆ ordinary (associated Q) d e 0 R L X Y,
      (∃ K : Space V, finrank ℝ K = e+1 ∧ ∀ z ∈ E, K ≤ z.1 ∧ finrank ℝ z.1 = e+2) →
      (E.card : ℝ) ≤ C * price (d-e) d R ε :=
  NarrowInputs16.nonnull_star_selected hed hε.le
    (by simpa only [Nat.sub_zero] using calls.starTerm .witt hed 0 (by omega) ε hε)
    (fun r hr ↦ calls.starTerm .neg hed r hr ε hε)

#print axioms low_rank_selected
#print axioms nonnull_star_selected
end Erdos1083.ExceptionalJoint16
