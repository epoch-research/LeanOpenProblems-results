import Submission.TriTailRow

/-! A generic physical trace input and its application to adaptive squared tails.
Nothing in this bridge estimates four-cycles or presupposes a frame indexing. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section
variable {ι : Type*}

/-- Fixed-word, single-slot trace bound. All test bounds are required only for
`i ∈ rows`. The arbitrary complex units act by `zpow` on the original integer;
there is one external normalization, not an average over `V` or over the rows. -/
def PhysicalTrace (rows : Finset ι) (p : ι → ℝ) (s : ι → ℕ) [(i : ι) → NeZero (s i)]
    (h : ι → ℤ) (V : Finset ℤ) (N : ℕ) (B τ J : ℝ) (f : ℤ → ℂ) : Prop :=
  ∀ (c : (i : ι) → ZMod (s i) → ℂ) (ξ : ι → ℂ),
    (∀ i ∈ rows, ‖ξ i‖ = 1) →
    (∀ i ∈ rows, ∀ k, ‖(s i : ℂ)⁻¹ * ZMod.dft (c i) k‖ ≤ τ) →
    (∀ i ∈ rows, ∀ r, ‖c i r‖ ≤ B) →
    ‖(∑ i ∈ rows, (p i : ℂ) * (∑ x ∈ V, delta f (h i) x * c i (x : ZMod (s i)) * (ξ i)^x)) /
      (N:ℂ)‖^4 ≤ J

/-- The same input works for every rowwise choice of real slopes and signs on
varying positive moduli. There is no selector-dependent reweighting or peak premise.
Even nonnegativity of `p` is unnecessary for this fourth-power statement. -/
theorem weighted_tail_fourth_le (rows : Finset ι) (p : ι → ℝ) (s : ι → ℕ)
    [(i : ι) → NeZero (s i)] (h : ι → ℤ) {W : ℕ} (N : ℕ) [NeZero N]
    (K B τ J : ℝ) (f : BoundedWord W) (e : ι → ℤˣ) (θ : ι → ℝ)
    (hW : (W:ℝ) ≤ K*N) (hK : 1 ≤ K) (hs : ∀ i ∈ rows, s i ≤ N)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hB : 20*K^2/τ ≤ B)
    (traceBound : PhysicalTrace rows p s h (Bias.box W) N B τ J f.val) :
    let A := fun i => table (Bias.box W) N (s i) (e i) (delta f.val (h i)) (θ i)
    (∑ i ∈ rows, p i * l2 (A i - top (e i) (A i) τ)^2)^4 ≤ J := by
  intro A
  let c (i : ι) (r : ZMod (s i)) := conj ((A i - top (e i) (A i) τ) r)
  let ξ (i : ι) := turn (-(e i : ℤ)*θ i/s i)
  let E (i : ι) := l2 (A i - top (e i) (A i) τ)^2
  let raw (i : ι) := ∑ x ∈ Bias.box W, delta f.val (h i) x * c i x * (ξ i)^x
  have row (i : ι) (hi : i ∈ rows) :=
    physical_tail_row N (s i) K f (h i) (e i) (θ i) τ hW hK (hs i hi) hτ hτ'
  have H := traceBound c ξ (fun i hi => (row i hi).1) (fun i hi => (row i hi).2.1)
    (fun i hi r => ((row i hi).2.2.1 r).trans hB)
  have hid (i : ι) (hi : i ∈ rows) : (E i : ℂ) = raw i / (N:ℂ) := (row i hi).2.2.2
  have sum_id : ((∑ i ∈ rows, p i * E i : ℝ) : ℂ) =
      (∑ i ∈ rows, (p i:ℂ)*raw i)/(N:ℂ) := by
    rw [Complex.ofReal_sum, sum_div]
    exact sum_congr rfl fun i hi => by rw [Complex.ofReal_mul, hid i hi, mul_div_assoc]
  change ‖(∑ i ∈ rows, (p i:ℂ)*raw i)/(N:ℂ)‖^4 ≤ J at H
  rwa [← sum_id, Complex.norm_real, Real.norm_eq_abs, (show Even 4 by decide).pow_abs] at H

end
end Erdos773.TriCRT
