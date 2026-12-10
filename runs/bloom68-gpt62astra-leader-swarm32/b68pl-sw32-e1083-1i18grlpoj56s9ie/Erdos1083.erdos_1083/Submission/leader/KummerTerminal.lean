import Submission.TerminalSampling
import Submission.WeightedDegree

/-!
# Terminal charge for the visible/hidden Kummer lift

The weight is `1` on visible coordinates and `D` on hidden ones. The upstairs
coefficient is the sum of the ordinary degrees of the minimal components of the
whole pullback. Neither that coefficient nor the dimension is a free parameter.
The only sampling input is a rank lower bound in the affine-recovered physical
coordinates; the chart or trace comes from the classification of the actual prime.
-/

namespace Erdos1083.KummerTerminal
open MvPolynomial KummerPieces TerminalSampling

noncomputable section

/-- Canonical weight on a visible/hidden split (including empty coordinate types). -/
abbrev weight (V H : Type*) (D : ℕ) : V ⊕ H → ℕ :=
  Sum.elim (fun _ : V => 1) (fun _ : H => D)

theorem weight_pos (V H : Type*) {D : ℕ} (hD : 1 ≤ D) : ∀ i, 0 < weight V H D i
  | .inl _ => Nat.zero_lt_one
  | .inr _ => hD

theorem weight_prod (V H : Type*) [Fintype V] [Fintype H] (D : ℕ) :
    (∏ i, weight V H D i) = D ^ Fintype.card H := by
  simp [Fintype.prod_sum_type, weight]

theorem weight_offset (V H : Type*) [Fintype V] [Fintype H] (D : ℕ) :
    (∑ i, (weight V H D i - 1)) = Fintype.card H * (D - 1) := by
  simp [Fintype.sum_sum_type, weight]

theorem weight_offset_le (V H : Type*) [Fintype V] [Fintype H] (D : ℕ) :
    (∑ i, (weight V H D i - 1)) ≤ Fintype.card H * D := by
  rw [weight_offset]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

/-- Quotienting the ambient polynomial algebra cannot raise transcendence degree. -/
theorem dim_le_card {E σ : Type*} [Field E] [Fintype σ] (P : Ideal (MvPolynomial σ E)) :
    Affine.dim E P ≤ Fintype.card σ := by
  have h := trdeg_le_of_surjective (Ideal.Quotient.mkₐ E P) (Ideal.Quotient.mkₐ_surjective E P)
  simpa [Affine.dim] using Cardinal.toNat_le_toNat h (trdeg_lt_aleph0_of_finiteType (R := E))

/-- Uniform over the scale, the prime, the samples, and the terminal dimension. -/
abbrev coeff (visible hidden C mult : ℕ) : ℕ := boundCoeff (visible + hidden) hidden C mult

variable {E V H ρ : Type*} [Field E]
local notation "S" => MvPolynomial (V ⊕ H) E

/-- An unramified shift only needs to avoid the hidden coordinate hyperplanes,
and even this requirement disappears at `D = 1`. -/
theorem offBranch_iff (P : Ideal S) (D : ℕ) :
    (∀ i, weight V H D i ≠ 1 → X i ∉ P) ↔ (D ≠ 1 → ∀ i : H, X (.inr i) ∉ P) := by
  constructor
  · intro h hD i; exact h (.inr i) hD
  · intro h i hi
    cases i with
    | inl _ => exact (hi rfl).elim
    | inr i => exact h hi i

variable [Fintype V] [Fintype H]

/-- Canonical reduced degree of the full Kummer preimage. -/
abbrev liftDegree (D : ℕ) (P : Ideal S) : ℕ :=
  Affine.liftWeight (lift (weight V H D)).toRingHom Affine.degree P

variable [IsAlgClosed E] [CharZero E]
variable (P : Ideal (MvPolynomial (V ⊕ H) E)) [P.IsPrime] {D C mult bag toll s : ℕ}
local notation "w" => weight V H D
local notation "j" => Affine.dim E P
local notation "B" => coeff (Fintype.card V) (Fintype.card H) C mult

variable (hD : 1 ≤ D) (hIw : ∀ i, weight V H D i ≠ 1 → X i ∉ P)
variable (r : ρ → MvPolynomial (V ⊕ H) E) (hr : ∀ i, (r i).totalDegree ≤ 1) (hs : s ≤ C * D)
include hD hIw hr hs

/-- Charge `toll` per label. The regular projection and deficient trace are over
`NormField.funcField E P` in both alternatives. The finite-scale upstairs bound,
offset, ambient bound and Kummer index are all discharged here. -/
theorem charge (hreg : bag * toll ≤ mult * Hilb (physical P r) s)
    (cases : Nonempty (LightChart P w j) ∨
      (Nonempty (LightTrace P w (j - 1)) ∧ bag * toll ≤ mult * D ^ (j - 1))) :
    bag * (D ^ Fintype.card H * toll) ≤ B * liftDegree D P * D ^ j := by
  have hw := weight_pos V H hD
  have h := TerminalSampling.charge P w hw hIw hD (dim_le_card P) (weight_offset_le V H D) hs
    (Affine.kummer_values_upper P w hw) r hr hreg cases
  simpa only [weight_prod, Fintype.card_sum] using h

/-- The same inequality in the product order of the projected-descent terminal charge. -/
theorem charge_ht (hreg : bag * toll ≤ mult * Hilb (physical P r) s)
    (cases : Nonempty (LightChart P w j) ∨
      (Nonempty (LightTrace P w (j - 1)) ∧ bag * toll ≤ mult * D ^ (j - 1))) :
    D ^ Fintype.card H * toll * bag ≤ B * D ^ j * liftDegree D P := by
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using charge P hD hIw r hr hs hreg cases

/-- Point sampling has unit toll; multiplicity is retained in the uniform coefficient. -/
theorem point_charge (hreg : bag ≤ mult * Hilb (physical P r) s)
    (cases : Nonempty (LightChart P w j) ∨
      (Nonempty (LightTrace P w (j - 1)) ∧ bag ≤ mult * D ^ (j - 1))) :
    bag * D ^ Fintype.card H ≤ B * liftDegree D P * D ^ j := by
  simpa only [Nat.mul_one] using charge P (toll := 1) hD hIw r hr hs
    (by simpa only [Nat.mul_one] using hreg) (by simpa only [Nat.mul_one] using cases)

/-- Ray sampling reserves the full toll `D` for each label, including repeated rays. -/
theorem ray_charge (hreg : bag * D ≤ mult * Hilb (physical P r) s)
    (cases : Nonempty (LightChart P w j) ∨
      (Nonempty (LightTrace P w (j - 1)) ∧ bag * D ≤ mult * D ^ (j - 1))) :
    bag * (D ^ Fintype.card H * D) ≤ B * liftDegree D P * D ^ j :=
  charge P hD hIw r hr hs hreg cases

end
end Erdos1083.KummerTerminal
