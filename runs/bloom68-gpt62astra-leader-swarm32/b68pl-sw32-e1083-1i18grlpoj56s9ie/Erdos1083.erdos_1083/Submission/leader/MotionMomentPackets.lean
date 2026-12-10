import Submission.PolynomialPackets
import Submission.MotionMoment3

/-! # Physical polynomial packets for the rich-motion quadratic moment -/
namespace Erdos1083.PolynomialPackets
open Finset Module Submodule
variable {E σ K : Type*} [Field K] [Fintype σ]

/-- Supply a local point chart and its hereditary density bound at the physical cutoff.
No metric or general-position assumption is needed for compiling the partition. -/
theorem packets_of_rows (P : Finset E) (z : E → σ → K) (B : ℝ) (c : ℕ) (hc : 0 < c)
    (hd : ∀(D k : ℕ), 0 < D → 0 < k → B ≤ (k:ℝ)*D → ∀T ⊆ P, T.card ≤ 2*k*D^2 →
      T.card ≤ c*k*finrank K (span K ((fun i => BaseSupport.row D (z i)) '' (T:Set E)))) :
    MotionMoment3.Packets P (Deltas z) B c := partition_of_row_bound P z B c hc hd

/-- Same output for an auxiliary ambient field used in curve-cap/dimension estimates. -/
theorem packets_of_rows_over (F : Type*) [Field F] [Algebra K F] (P : Finset E)
    (z : E → σ → K) (B : ℝ) (c : ℕ) (hc : 0 < c)
    (hd : ∀(D k : ℕ), 0 < D → 0 < k → B ≤ (k:ℝ)*D → ∀T ⊆ P, T.card ≤ 2*k*D^2 →
      T.card ≤ c*k*finrank F (span F ((fun i => BaseSupport.row D (algebraMap K F ∘ z i)) '' (T:Set E)))) :
    MotionMoment3.Packets P (Deltas z) B c := partition_over_extension F P z B c hc hd

section
open MvPolynomial
attribute [local instance] Classical.propDecidable
omit [Fintype σ] in
/-- All selectors assembled at once; matches the `MatrixTranslatedSplit`-style convention. -/
theorem Deltas.family {z : E→σ→K} {D : ℕ} {X : Finset E} (h : Deltas z D X) :
    ∃p:X→MvPolynomial σ K, (∀i,(p i).totalDegree ≤ D) ∧
      ∀i j:X, eval (z i.val) (p j) = if i.val=j.val then 1 else 0 := by
  choose p hp he using h
  exact ⟨p,hp,fun i j => he j i⟩
end
end Erdos1083.PolynomialPackets
