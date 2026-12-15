import Submission.GPY.FiniteStepFourier
import Submission.GPY.BilinearLargeSieve

/-!
# Maximal bilinear large sieve for separable finite cutoffs

For arbitrary integer labels `u_i`, `v_j`, the cutoff depends only on their
sum modulo a finite period.  Finite Fourier inversion separates the two
labels; the uniform logarithmic bound for the cutoff coefficients and the
verified unrestricted bilinear large sieve then control the maximum over
all cutoff positions.  This is a genuine unconditional maximal inequality.
A further logarithmic discretization is needed to specialize the labels to
`mn ≤ y`.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

namespace GPY.MaximalCutoffSieve

open GPY.FiniteStepFourier GPY.BilinearLargeSieve

/-- Twisting coefficients by a finite additive character preserves their
norms. -/
noncomputable def twist {P : ℕ} [NeZero P] {N : ℕ}
    (u : Fin N → ℕ) (a : Fin N → ℂ) (r : ZMod P) : Fin N → ℂ :=
  fun i => a i * ZMod.stdAddChar (-(r * (u i : ZMod P)))

theorem norm_twist {P : ℕ} [NeZero P] {N : ℕ}
    (u : Fin N → ℕ) (a : Fin N → ℂ) (r : ZMod P) (i : Fin N) :
    ‖twist u a r i‖ = ‖a i‖ := by
  rw [twist, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

/-- Bilinear character sum with the periodic cutoff imposed on `u_i+v_j`. -/
noncomputable def cutoffSum {P : ℕ} (q L M A B k : ℕ)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (u : Fin L → ℕ) (v : Fin M → ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ i : Fin L, ∑ j : Fin M,
    χ (((A + i.val) * (B + j.val) : ℕ) : ZMod q) * a i * b j *
      step k (((u i + v j : ℕ) : ZMod P))

/-- Exact Fourier separation of the cutoff into twisted bilinear sums. -/
theorem cutoffSum_eq_fourier {P : ℕ} [NeZero P] (q L M A B k : ℕ)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (u : Fin L → ℕ) (v : Fin M → ℕ)
    (χ : DirichletCharacter ℂ q) :
    cutoffSum (P := P) q L M A B k a b u v χ =
      ∑ r : ZMod P, stepCoeff k r *
        bilinearSum q L M A B (twist u a r) (twist v b r) χ := by
  classical
  unfold cutoffSum
  have hsplit (i : Fin L) (j : Fin M) (r : ZMod P) :
      ZMod.stdAddChar (-(r * (((u i + v j : ℕ) : ZMod P)))) =
        ZMod.stdAddChar (-(r * (u i : ZMod P))) *
          ZMod.stdAddChar (-(r * (v j : ZMod P))) := by
    rw [Nat.cast_add, mul_add, neg_add, AddChar.map_add_eq_mul]
  calc
    _ = ∑ i : Fin L, ∑ j : Fin M, ∑ r : ZMod P,
        stepCoeff k r *
          (χ (((A + i.val) * (B + j.val) : ℕ) : ZMod q) *
            twist u a r i * twist v b r j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [step_eq_fourier, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [hsplit]
      dsimp [twist]
      ring
    _ = ∑ r : ZMod P, ∑ i : Fin L, ∑ j : Fin M,
        stepCoeff k r *
          (χ (((A + i.val) * (B + j.val) : ℕ) : ZMod q) *
            twist u a r i * twist v b r j) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M)))
        (t := (Finset.univ : Finset (ZMod P)))]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [bilinearSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]

/-- The norm of any cutoff sum is controlled by the same Fourier majorant,
independently of the cutoff position. -/
theorem norm_cutoffSum_le_fourier {P : ℕ} [NeZero P] (q L M A B k : ℕ) (hk : k ≤ P)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (u : Fin L → ℕ) (v : Fin M → ℕ)
    (χ : DirichletCharacter ℂ q) :
    ‖cutoffSum (P := P) q L M A B k a b u v χ‖ ≤
      ∑ r : ZMod P, stepCoeffWeight r *
        ‖bilinearSum q L M A B (twist u a r) (twist v b r) χ‖ := by
  rw [cutoffSum_eq_fourier]
  calc
    _ ≤ ∑ r : ZMod P, ‖stepCoeff k r *
        bilinearSum q L M A B (twist u a r) (twist v b r) χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_stepCoeff_le_weight k hk r) (norm_nonneg _)

/-- Maximum over all positions in one cyclic period. -/
noncomputable def cutoffMax {P : ℕ} (q L M A B : ℕ)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (u : Fin L → ℕ) (v : Fin M → ℕ)
    (χ : DirichletCharacter ℂ q) : ℝ :=
  (Finset.Icc 0 P).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    (fun k => ‖cutoffSum (P := P) q L M A B k a b u v χ‖)

/-- The same Fourier majorant controls the maximum over cutoff positions. -/
theorem cutoffMax_le_fourier {P : ℕ} [NeZero P] (q L M A B : ℕ)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (u : Fin L → ℕ) (v : Fin M → ℕ)
    (χ : DirichletCharacter ℂ q) :
    cutoffMax (P := P) q L M A B a b u v χ ≤
      ∑ r : ZMod P, stepCoeffWeight r *
        ‖bilinearSum q L M A B (twist u a r) (twist v b r) χ‖ := by
  unfold cutoffMax
  apply Finset.sup'_le
  intro k hk
  exact norm_cutoffSum_le_fourier q L M A B k (Finset.mem_Icc.mp hk).2 a b u v χ


/-- Primitive-character maximal bilinear large sieve for arbitrary separable
cyclic cutoffs, with an explicit logarithmic loss in the period. -/
theorem maximal_cutoff_large_sieve {P : ℕ} [NeZero P] (Q L M A B : ℕ) (hQ : 0 < Q)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (u : Fin L → ℕ) (v : Fin M → ℕ) :
    (∑ qc ∈ family Q, weight qc * cutoffMax (P := P) qc.1 L M A B a b u v qc.2) ≤
      (1 + 2 * (1 + Real.log (P : ℝ))) *
        (Real.sqrt (sieveConstant Q L * (∑ i : Fin L, ‖a i‖ ^ 2)) *
          Real.sqrt (sieveConstant Q M * (∑ j : Fin M, ‖b j‖ ^ 2))) := by
  classical
  let E : ℝ := Real.sqrt (sieveConstant Q L * (∑ i : Fin L, ‖a i‖ ^ 2)) *
    Real.sqrt (sieveConstant Q M * (∑ j : Fin M, ‖b j‖ ^ 2))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hw (qc : Σ q : ℕ, DirichletCharacter ℂ q) : 0 ≤ weight qc := by
    unfold weight
    positivity
  have hbilin (r : ZMod P) :
      (∑ qc ∈ family Q, weight qc *
        ‖bilinearSum qc.1 L M A B (twist u a r) (twist v b r) qc.2‖) ≤ E := by
    have h := bilinear_large_sieve Q L M A B hQ (twist u a r) (twist v b r)
    simpa only [norm_twist, E] using h
  have hswap : (∑ qc ∈ family Q, weight qc *
      (∑ r : ZMod P, stepCoeffWeight r *
        ‖bilinearSum qc.1 L M A B (twist u a r) (twist v b r) qc.2‖)) =
      ∑ r : ZMod P, stepCoeffWeight r *
        (∑ qc ∈ family Q, weight qc *
          ‖bilinearSum qc.1 L M A B (twist u a r) (twist v b r) qc.2‖) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro qc hqc
    ring
  calc
    _ ≤ ∑ qc ∈ family Q, weight qc *
        (∑ r : ZMod P, stepCoeffWeight r *
          ‖bilinearSum qc.1 L M A B (twist u a r) (twist v b r) qc.2‖) := by
      apply Finset.sum_le_sum
      intro qc hqc
      exact mul_le_mul_of_nonneg_left
        (cutoffMax_le_fourier qc.1 L M A B a b u v qc.2) (hw qc)
    _ = ∑ r : ZMod P, stepCoeffWeight r *
        (∑ qc ∈ family Q, weight qc *
          ‖bilinearSum qc.1 L M A B (twist u a r) (twist v b r) qc.2‖) := hswap
    _ ≤ ∑ r : ZMod P, stepCoeffWeight r * E := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left (hbilin r) (stepCoeffWeight_nonneg r)
    _ = (∑ r : ZMod P, stepCoeffWeight r) * E := by rw [Finset.sum_mul]
    _ ≤ (1 + 2 * (1 + Real.log (P : ℝ))) * E :=
      mul_le_mul_of_nonneg_right sum_stepCoeffWeight_le hE

#print axioms maximal_cutoff_large_sieve
#print axioms norm_twist
#print axioms cutoffSum_eq_fourier
#print axioms norm_cutoffSum_le_fourier
#print axioms cutoffMax_le_fourier

end GPY.MaximalCutoffSieve
