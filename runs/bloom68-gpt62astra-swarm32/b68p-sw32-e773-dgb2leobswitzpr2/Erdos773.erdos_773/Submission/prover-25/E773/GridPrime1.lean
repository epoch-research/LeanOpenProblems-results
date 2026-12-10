import Submission.E773.Ensemble
import Submission.E773.GridModel1

/-! # Prime-band arithmetic for the common grid

A common divisor of the two coordinates of a Gaussian integer has its square dividing the
norm. Single representatives have prime norm, and a product of distinct representatives has
squarefree norm. Thus both orientations of the single and pair charts have primitive steps.
-/

namespace E773.Grid1

/-- The short radius is the square of the ensemble level. -/
@[simp] theorem short_eq_sq (l : ℕ) : short l = l^2 := rfl

/-- The long scale in terms of the short radius used by the grid comparisons. -/
@[simp] theorem bigN_eq_short_pow (l : ℕ) : bigN l = (short l)^50000 := by
  simp [bigN, short, ← pow_mul]

/-- The ensemble and the grid use the same integer norm. -/
theorem gNorm_eq_D (b : Ang) : gNorm b = D b := rfl

private theorem cast_D_toNat (b : Ang) : ((D b).toNat : ℤ) = gNorm b :=
  Int.toNat_of_nonneg (gNorm_nonneg b)

/-- A common divisor of the two coordinates has its square dividing the norm. -/
theorem isCoprime_of_squarefree_gNorm {z : Ang} (h : Squarefree (gNorm z)) : IsCoprime z.1 z.2 := by
  apply IsRelPrime.isCoprime
  intro d hx hy
  apply h d
  simpa only [gNorm, sq] using dvd_add (mul_dvd_mul hx hx) (mul_dvd_mul hy hy)

variable {l : ℕ} {B : PrimeBand l} {b c : Ang}

theorem rep_gNorm_prime (hb : b ∈ B.reps) : Prime (gNorm b) := by
  simpa only [cast_D_toNat] using Nat.prime_iff_prime_int.mp (B.prime b hb)

theorem rep_gNorm_pos (hb : b ∈ B.reps) : 0 < gNorm b :=
  Int.pos_iff_toNat_pos.mpr (B.prime b hb).pos

theorem rep_gNorm_le_short (hb : b ∈ B.reps) : gNorm b ≤ (short l : ℤ) :=
  (B.band b hb).2

theorem rep_gNorm_ge_32 (hM : 128 ≤ short l) (hb : b ∈ B.reps) : 32 ≤ gNorm b := by
  have h := (B.band b hb).1
  change 32 ≤ D b
  omega

theorem rep_gNorm_mul_le_short_sq (hb : b ∈ B.reps) (hc : c ∈ B.reps) :
    gNorm b * gNorm c ≤ (short l : ℤ)^2 := by
  rw [sq]
  exact mul_le_mul (rep_gNorm_le_short hb) (rep_gNorm_le_short hc) (gNorm_nonneg c)
    (Int.natCast_nonneg _)

theorem rep_gNorm_mul_ge_32 (hM : 128 ≤ short l) (hb : b ∈ B.reps) (hc : c ∈ B.reps) :
    32 ≤ gNorm b * gNorm c :=
  (rep_gNorm_ge_32 hM hb).trans
    (le_mul_of_one_le_right (gNorm_nonneg b) (Int.add_one_le_iff.mpr (rep_gNorm_pos hc)))

/-- Distinct representatives have distinct positive prime norms, hence coprime norms in `ℤ`. -/
theorem rep_gNorm_isCoprime (hb : b ∈ B.reps) (hc : c ∈ B.reps) (hbc : b ≠ c) :
    IsCoprime (gNorm b) (gNorm c) := by
  have hne : (D b).toNat ≠ (D c).toNat := by
    intro he
    refine hbc (B.norm_inj b hb c hc ?_)
    simpa only [cast_D_toNat, gNorm_eq_D] using congrArg (Nat.cast : ℕ → ℤ) he
  have hcop := (Nat.coprime_primes (B.prime b hb) (B.prime c hc)).2 hne
  simpa only [cast_D_toNat] using hcop.isCoprime

theorem rep_isCoprime (hb : b ∈ B.reps) : IsCoprime b.1 b.2 :=
  isCoprime_of_squarefree_gNorm (rep_gNorm_prime hb).squarefree

theorem rep_gBar_isCoprime (hb : b ∈ B.reps) : IsCoprime (gBar b).1 (gBar b).2 :=
  (rep_isCoprime hb).neg_right

/-- In particular the inverse orientation of the pair chart is primitive. -/
theorem rep_gMult_isCoprime (hb : b ∈ B.reps) (hc : c ∈ B.reps) (hbc : b ≠ c) :
    IsCoprime (gMult b c).1 (gMult b c).2 := by
  apply isCoprime_of_squarefree_gNorm
  rw [gNorm_gMult, squarefree_mul_iff]
  exact ⟨(rep_gNorm_isCoprime hb hc hbc).isRelPrime, (rep_gNorm_prime hb).squarefree,
    (rep_gNorm_prime hc).squarefree⟩

/-- The exact primitive-coordinate hypothesis of `pair_grid`. -/
theorem rep_gMult_gBar_isCoprime (hb : b ∈ B.reps) (hc : c ∈ B.reps) (hbc : b ≠ c) :
    IsCoprime (gMult (gBar b) (gBar c)).1 (gMult (gBar b) (gBar c)).2 := by
  rw [← gBar_gMult]
  exact (rep_gMult_isCoprime hb hc hbc).neg_right

/-- A good modulus is coprime to the representative's grid index. -/
theorem rep_q_isCoprime {q : ℕ} (hb : b ∈ B.reps) (hq : ¬ (D b).toNat ∣ q) :
    IsCoprime (q : ℤ) (gNorm b) := by
  have hcop := (B.prime b hb).coprime_iff_not_dvd.mpr hq
  simpa only [cast_D_toNat] using hcop.symm.isCoprime

/-- Goodness descends to the denominator of any lift dividing the common modulus. -/
theorem rep_den_isCoprime {q : ℕ} {p : Lift} (hb : b ∈ B.reps) (hq : ¬ (D b).toNat ∣ q)
    (hd : p.den ∣ q) : IsCoprime (gNorm b) (p.den : ℤ) :=
  (rep_q_isCoprime hb hq).symm.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hd)

theorem rep_q_isCoprime_mul {q : ℕ} (hb : b ∈ B.reps) (hc : c ∈ B.reps)
    (hqb : ¬ (D b).toNat ∣ q) (hqc : ¬ (D c).toNat ∣ q) :
    IsCoprime (q : ℤ) (gNorm b * gNorm c) :=
  (rep_q_isCoprime hb hqb).mul_right (rep_q_isCoprime hc hqc)

/-- The nine consecutive arithmetic hypotheses of `pair_grid` (also `pair_grid_scale`). -/
theorem pair_grid_prime_inputs {q : ℕ} {p p' : Lift} (hM : 128 ≤ short l)
    (hb : b ∈ B.reps) (hc : c ∈ B.reps) (hbc : b ≠ c)
    (hqb : ¬ (D b).toNat ∣ q) (hqc : ¬ (D c).toNat ∣ q) (hd : p.den ∣ q) (hd' : p'.den ∣ q) :
    IsCoprime (gNorm b) (p.den : ℤ) ∧ IsCoprime (gNorm c) (p'.den : ℤ) ∧
    0 < gNorm b ∧ 0 < gNorm c ∧ gNorm b ≤ (short l : ℤ) ∧ gNorm c ≤ (short l : ℤ) ∧
    IsCoprime (gMult (gBar b) (gBar c)).1 (gMult (gBar b) (gBar c)).2 ∧
    32 ≤ gNorm b * gNorm c ∧ IsCoprime (q : ℤ) (gNorm b * gNorm c) :=
  ⟨rep_den_isCoprime hb hqb hd, rep_den_isCoprime hc hqc hd', rep_gNorm_pos hb, rep_gNorm_pos hc,
    rep_gNorm_le_short hb, rep_gNorm_le_short hc, rep_gMult_gBar_isCoprime hb hc hbc,
    rep_gNorm_mul_ge_32 hM hb hc, rep_q_isCoprime_mul hb hc hqb hqc⟩

/-- The five consecutive arithmetic hypotheses of the single model/physical comparison. -/
theorem single_physical_prime_inputs {q : ℕ} {p : Lift} (hM : 128 ≤ short l)
    (hb : b ∈ B.reps) (hq : ¬ (D b).toNat ∣ q) (hd : p.den ∣ q) :
    IsCoprime (gNorm b) (p.den : ℤ) ∧ gNorm b ≤ (short l : ℤ) ∧ IsCoprime b.1 b.2 ∧
    32 ≤ gNorm b ∧ IsCoprime (q : ℤ) (gNorm b) :=
  ⟨rep_den_isCoprime hb hq hd, rep_gNorm_le_short hb, rep_isCoprime hb,
    rep_gNorm_ge_32 hM hb, rep_q_isCoprime hb hq⟩

end E773.Grid1
