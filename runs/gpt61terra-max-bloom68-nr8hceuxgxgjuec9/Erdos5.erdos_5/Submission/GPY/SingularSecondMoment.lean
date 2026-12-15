import Submission.GPY.GallagherLower

/-!
# A uniform second moment for finite singular-series cutoffs

Each local factor is within `O_k(1/p)` of one, while its exact mean is one.
Consequently its second mean is `1 + O_k(p⁻²)`.  The CRT then gives a
second-moment bound for every fixed cutoff with a constant independent of the
cutoff.  This is an ingredient toward the upper tail in Gallagher's theorem.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.SingularSecondMoment

open GPY.SingularLocal GPY.SingularCRT GPY.SingularBoxes GPY.SingularDistinct
open GPY.SubsetCounting GPY.SingularSubsets GPY.SingularConvergence GPY.SingularLower
open GPY.GallagherLower

/-- A convenient uniform constant in the local factor estimate. -/
noncomputable def localConstant (k : ℕ) : ℝ := (2 : ℝ) ^ k * k

theorem localConstant_nonneg (k : ℕ) : 0 ≤ localConstant k := by
  unfold localConstant
  positivity

theorem localConstant_ge (k : ℕ) : (k : ℝ) ≤ localConstant k := by
  unfold localConstant
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Uniform pointwise estimate for a normalized local factor.  The real
parameter `r` is the number of occupied residue classes. -/
theorem normalized_factor_abs_le (k : ℕ) {q r : ℝ} (hq : 2 ≤ q)
    (hr0 : 0 ≤ r) (hrq : r ≤ q) (hrk : r ≤ k) :
    |(1 - r / q) / (1 - 1 / q) ^ k - 1| ≤ localConstant k / q := by
  let u : ℝ := 1 / q
  let D : ℝ := (1 - u) ^ k
  let v : ℝ := 1 - r / q
  have hqp : 0 < q := by linarith
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu2 : u ≤ 1 / 2 := by
    dsimp [u]
    apply (div_le_iff₀ hqp).2
    linarith
  have hDhalf : (1 / 2 : ℝ) ^ k ≤ D := by
    dsimp [D]
    apply pow_le_pow_left₀ (by norm_num)
    linarith
  have hDp : 0 < D := lt_of_lt_of_le (by positivity) hDhalf
  have hD1 : D ≤ 1 := by
    dsimp [D]
    exact pow_le_one₀ (by linarith) (by linarith)
  have hv0 : 0 ≤ v := by
    dsimp [v]
    exact sub_nonneg.mpr ((div_le_one hqp).2 hrq)
  have hv1 : v ≤ 1 := by dsimp [v]; have := div_nonneg hr0 hqp.le; linarith
  have hvk : 1 - (k : ℝ) / q ≤ v := by
    dsimp [v]
    have := div_le_div_of_nonneg_right hrk hqp.le
    linarith
  have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hKD : 1 ≤ (2 : ℝ) ^ k * D := by
    have h := mul_le_mul_of_nonneg_left hDhalf (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)
    linarith
  have hquad := (one_sub_pow_quadratic u hu0 (by linarith) k).1
  have hC : 0 ≤ localConstant k := localConstant_nonneg k
  have hCu : 0 ≤ localConstant k * u := mul_nonneg hC hu0
  have hkl : (k : ℝ) ≤ localConstant k := localConstant_ge k
  have hDlow : 1 - (k : ℝ) * u ≤ D := by dsimp [D]; linarith
  have hmul : 0 ≤ ((k : ℝ) * u) * ((2 : ℝ) ^ k * D - 1) := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hu0) (by linarith)
  have hupperD : (1 / D) ≤ 1 + localConstant k * u := by
    apply (div_le_iff₀ hDp).2
    dsimp [localConstant]
    nlinarith
  have hupper : v / D ≤ 1 + localConstant k * u := by
    exact (div_le_div_of_nonneg_right hv1 hDp.le).trans hupperD
  have hvlower : v ≤ v / D := by
    apply (le_div_iff₀ hDp).2
    nlinarith
  have hlower : 1 - localConstant k * u ≤ v / D := by
    have : (k : ℝ) / q ≤ localConstant k * u := by
      dsimp [u]
      simpa only [mul_one_div] using div_le_div_of_nonneg_right hkl hqp.le
    linarith
  have heq : (1 - r / q) / (1 - 1 / q) ^ k = v / D := by rfl
  rw [heq, abs_le]
  have hCu_eq : localConstant k * u = localConstant k / q := by dsimp [u]; ring
  rw [← hCu_eq]
  constructor <;> linarith

/-- The pointwise local estimate for arbitrary ordered residue tuples. -/
theorem localFactor_abs_le (k q : ℕ) (hq : 2 ≤ q) (x : Fin k → Fin q) :
    |localFactor k x - 1| ≤ localConstant k / (q : ℝ) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ (occupied k x).card := Nat.cast_nonneg _
  have hrq : ((occupied k x).card : ℝ) ≤ q := by
    have h : (occupied k x).card ≤ q := by
      simpa using (Finset.card_le_univ (occupied k x))
    exact_mod_cast h
  have hrk : ((occupied k x).card : ℝ) ≤ k := by
    have h : (occupied k x).card ≤ k := by
      simpa [occupied] using (Finset.card_image_le (s := Finset.univ) (f := x))
    exact_mod_cast h
  have h := normalized_factor_abs_le k hqR hr0 hrq hrk
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  convert h using 1 <;> unfold localFactor freeClasses <;> simp only [Fintype.card_fin] <;>
    congr 2 <;> field_simp

/-- The same bound for unordered finite sets of shifts. -/
theorem setLocalFactor_abs_le (q : ℕ) (hq : 2 ≤ q) (S : Finset ℕ) :
    |setLocalFactor q S - 1| ≤ localConstant S.card / (q : ℝ) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ (setResidues q S).card := Nat.cast_nonneg _
  have hrq : ((setResidues q S).card : ℝ) ≤ q := by
    have hs : setResidues q S ⊆ Finset.range q := by
      intro a ha
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (Nat.mod_lt n (by omega))
    have hc := Finset.card_le_card hs
    simp only [Finset.card_range] at hc
    exact_mod_cast hc
  have hrk : ((setResidues q S).card : ℝ) ≤ S.card := by
    exact_mod_cast (Finset.card_image_le (s := S) (f := fun h => h % q))
  have h := normalized_factor_abs_le S.card hqR hr0 hrq hrk
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  convert h using 1 <;> unfold setLocalFactor <;> congr 2 <;> field_simp

/-- The mean square of one local factor is at most `1 + Cₖ²/q²`. -/
theorem sum_localFactor_sq_le (k q : ℕ) (hq : 2 ≤ q) :
    (∑ x : Fin k → Fin q, localFactor k x ^ 2) ≤
      (q : ℝ) ^ k * (1 + (localConstant k / (q : ℝ)) ^ 2) := by
  classical
  let c : ℝ := localConstant k / (q : ℝ)
  have hc : 0 ≤ c := div_nonneg (localConstant_nonneg k) (Nat.cast_nonneg q)
  have heach (x : Fin k → Fin q) :
      localFactor k x ^ 2 ≤ 2 * localFactor k x - 1 + c ^ 2 := by
    have ha := localFactor_abs_le k q hq x
    change |localFactor k x - 1| ≤ c at ha
    have hs := (sq_le_sq₀ (abs_nonneg (localFactor k x - 1)) hc).2 ha
    rw [sq_abs] at hs
    nlinarith
  have hsum : (∑ x : Fin k → Fin q, localFactor k x) = (q : ℝ) ^ k := by
    simpa using (sum_localFactor (α := Fin q) k (by simpa using hq))
  calc
    _ ≤ ∑ x : Fin k → Fin q, (2 * localFactor k x - 1 + c ^ 2) :=
      Finset.sum_le_sum (fun x hx => heach x)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      dsimp [c]
      ring

#print axioms normalized_factor_abs_le
#print axioms localFactor_abs_le
#print axioms setLocalFactor_abs_le
#print axioms sum_localFactor_sq_le

end GPY.SingularSecondMoment
