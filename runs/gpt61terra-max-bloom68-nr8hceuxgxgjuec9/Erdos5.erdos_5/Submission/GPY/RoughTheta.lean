import Submission.GPY.RoughProgressions

/-!
# Rough-modulus BV for prime-log counts, centered at θ

Removing higher prime powers transfers the unconditional rough-modulus
von Mangoldt estimate to prime-log progression sums.  The main term is the
actual `θ(y)/φ(q)`, so this theorem still does not assume a prime number
theorem.  The roughness restriction remains essential to this argument.
-/

open Filter Finset Real
open scoped Topology BigOperators Classical ArithmeticFunction
set_option maxHeartbeats 6000000
namespace GPY.RoughTheta
open GPY.Detector GPY.ScaleBounds GPY.BVEndpoint GPY.BVViaPsi
open GPY.PrimeMertens GPY.PrimePowersCharacters GPY.RoughConductor GPY.RoughProgressions

/-- Prime-log progression discrepancy centered at the actual total θ. -/
noncomputable def centeredThetaError (y q a : ℕ) : ℝ :=
  thetaPrefix y q a - Chebyshev.theta (y : ℝ) / (q.totient : ℝ)

noncomputable def reducedCenteredThetaError (y q a : ℕ) : ℝ :=
  if Nat.Coprime a q then |centeredThetaError y q a| else 0

noncomputable def centeredThetaMax (T q : ℕ) : ℝ :=
  (endpointIndices T q).sup' (Finset.insert_nonempty _ _)
    (fun ya => reducedCenteredThetaError ya.1 q ya.2)

/-- A single progression loses at most the total mass of higher prime
powers when passing from ψ to θ. -/
theorem abs_thetaPrefix_sub_psiPrefix_le (y q a : ℕ) :
    |thetaPrefix y q a - psiPrefix y q a| ≤ higherPrefix y := by
  classical
  let P := Finset.Ioc 0 y
  let F : ℕ → ℝ := fun n => if n % q = a then higherPrimePowerWeight n else 0
  have heq : thetaPrefix y q a - psiPrefix y q a = -∑ n ∈ P, F n := by
    unfold thetaPrefix psiPrefix
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hc : n % q = a
    · simp only [hc, if_true, F]
      exact theta_sub_vonMangoldt n
    · simp [hc, F]
  have hF0 : 0 ≤ ∑ n ∈ P, F n := by
    apply Finset.sum_nonneg
    intro n hn
    dsimp [F]
    split_ifs <;> simp [higherPrimePowerWeight_nonneg]
  have hle : (∑ n ∈ P, F n) ≤ higherPrefix y := by
    unfold higherPrefix
    apply Finset.sum_le_sum
    intro n hn
    dsimp [F]
    split_ifs
    · rfl
    · exact higherPrimePowerWeight_nonneg _
  rw [heq, abs_neg, abs_of_nonneg hF0]
  exact hle

/-- The two centered progression errors differ by at most twice the higher
prime-power mass, uniformly in the class. -/
theorem abs_centeredTheta_sub_psi_le (y q a : ℕ) (hq : 0 < q) :
    |centeredThetaError y q a - centeredPsiError y q a| ≤ 2 * higherPrefix y := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hhp : 0 ≤ higherPrefix y := higherPrefix_nonneg y
  have hprefix := abs_thetaPrefix_sub_psiPrefix_le y q a
  have hmass : higherPrefix y / (q.totient : ℝ) ≤ higherPrefix y := by
    apply (div_le_iff₀ hφ).2
    nlinarith
  have heq : centeredThetaError y q a - centeredPsiError y q a =
      (thetaPrefix y q a - psiPrefix y q a) + higherPrefix y / (q.totient : ℝ) := by
    unfold centeredThetaError centeredPsiError
    rw [higherPrefix_eq_psi_sub_theta]
    ring
  rw [heq]
  have htriangle := abs_add_le (thetaPrefix y q a - psiPrefix y q a) (higherPrefix y / (q.totient : ℝ))
  rw [abs_of_nonneg (div_nonneg hhp hφ.le)] at htriangle
  linarith

/-- Maximal centered θ and ψ discrepancies differ by a square-root-sized
prime-power correction. -/
theorem centeredThetaMax_le_psi_add (T q : ℕ) (hq : 0 < q) :
    centeredThetaMax T q ≤ centeredPsiMax T q + 2 * higherPrefix T := by
  unfold centeredThetaMax
  apply Finset.sup'_le
  intro ya hya
  have hy : ya.1 ≤ T := by
    rcases Finset.mem_insert.mp hya with hzero | hbox
    · simp [hzero]
    · exact (Finset.mem_Icc.mp (Finset.mem_product.mp hbox).1).2
  have hpsi := Finset.le_sup' (fun z => reducedCenteredPsiError z.1 q z.2) hya
  change reducedCenteredPsiError ya.1 q ya.2 ≤ centeredPsiMax T q at hpsi
  have hm := (abs_centeredTheta_sub_psi_le ya.1 q ya.2 hq).trans
    (mul_le_mul_of_nonneg_left (higherPrefix_mono hy) (by norm_num : (0 : ℝ) ≤ 2))
  have hp0 := centeredPsiMax_nonneg T q
  have hh0 := higherPrefix_nonneg T
  by_cases hc : Nat.Coprime ya.2 q
  · rw [reducedCenteredThetaError, if_pos hc]
    rw [reducedCenteredPsiError, if_pos hc] at hpsi
    have hh : |centeredThetaError ya.1 q ya.2| ≤
        |centeredThetaError ya.1 q ya.2 - centeredPsiError ya.1 q ya.2| +
          |centeredPsiError ya.1 q ya.2| := by
      have heq : centeredThetaError ya.1 q ya.2 =
          (centeredThetaError ya.1 q ya.2 - centeredPsiError ya.1 q ya.2) +
            centeredPsiError ya.1 q ya.2 := by ring
      calc
        _ = |(centeredThetaError ya.1 q ya.2 - centeredPsiError ya.1 q ya.2) +
            centeredPsiError ya.1 q ya.2| := congrArg abs heq
        _ ≤ _ := abs_add_le (centeredThetaError ya.1 q ya.2 - centeredPsiError ya.1 q ya.2)
          (centeredPsiError ya.1 q ya.2)
    linarith
  · simp only [reducedCenteredThetaError, if_neg hc]
    linarith

/-- Unconditional maximal prime-log equidistribution over rough moduli,
centered at the actual θ sum. -/
theorem rough_centeredTheta_power_BV (α : ℝ) (hα : 0 < α) (hα' : α < 1 / 2) (B : ℕ) :
    ∃ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      (∑ q ∈ roughModuli ⌊logScale T ^ D⌋₊ ⌊(T : ℝ) ^ α⌋₊,
        centeredThetaMax T q) ≤ C * (T : ℝ) / logScale T ^ B := by
  obtain ⟨D, C, hC, hψ⟩ := rough_centeredPsi_power_BV α hα hα' B
  obtain ⟨E, hE, hEbound⟩ := higherPrefix_le_sqrt
  refine ⟨D, C + 1, by linarith, ?_⟩
  have hsmall := eventually_powerLevel_sqrt_error α hα' B (2 * E) (by positivity)
  filter_upwards [hψ, hsmall] with T hψT hsmallT
  let Q := ⌊(T : ℝ) ^ α⌋₊
  let J := ⌊logScale T ^ D⌋₊
  let P := roughModuli J Q
  have hsub : P ⊆ Finset.Icc 1 Q := Finset.filter_subset _ _
  have hcard : (P.card : ℝ) ≤ Q := by
    have h := Finset.card_le_card hsub
    have h' : P.card ≤ Q := by simpa using h
    exact_mod_cast h'
  have hhp : 0 ≤ higherPrefix T := higherPrefix_nonneg T
  have hcorr : (Q : ℝ) * (2 * higherPrefix T) ≤ (T : ℝ) / logScale T ^ B := by
    calc
      _ ≤ (Q : ℝ) * (2 * (E * Real.sqrt (T : ℝ))) := by
        gcongr
        exact hEbound T
      _ = (Q : ℝ) * ((2 * E) * Real.sqrt (T : ℝ)) := by ring
      _ ≤ _ := hsmallT
  have hsum : (∑ q ∈ P, centeredThetaMax T q) ≤
      (∑ q ∈ P, centeredPsiMax T q) + (Q : ℝ) * (2 * higherPrefix T) := by
    calc
      _ ≤ ∑ q ∈ P, (centeredPsiMax T q + 2 * higherPrefix T) := by
        apply Finset.sum_le_sum
        intro q hq
        exact centeredThetaMax_le_psi_add T q (Finset.mem_Icc.mp (hsub hq)).1
      _ = (∑ q ∈ P, centeredPsiMax T q) + (P.card : ℝ) * (2 * higherPrefix T) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hcard (by positivity)) _
  calc
    _ ≤ (∑ q ∈ P, centeredPsiMax T q) + (Q : ℝ) * (2 * higherPrefix T) := hsum
    _ ≤ C * (T : ℝ) / logScale T ^ B + (T : ℝ) / logScale T ^ B := add_le_add hψT hcorr
    _ = _ := by ring

#print axioms abs_thetaPrefix_sub_psiPrefix_le
#print axioms abs_centeredTheta_sub_psi_le
#print axioms centeredThetaMax_le_psi_add
#print axioms rough_centeredTheta_power_BV
end GPY.RoughTheta
