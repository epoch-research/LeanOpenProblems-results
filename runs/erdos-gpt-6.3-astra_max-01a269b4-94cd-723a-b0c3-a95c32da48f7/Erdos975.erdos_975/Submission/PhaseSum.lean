import Submission.PhaseMass

/-!
# Cancellation on the divisors of a single integer

Pair adjacent exponents of each prime, retaining the saving for the
remaining primes by induction. A Lipschitz cutoff costs only a term
proportional to the logarithm of the prime. This leads to a bound
involving the logarithm of the integer and the prime cost.
-/

noncomputable section
open Filter Finset Polynomial Real
open scoped ArithmeticFunction.sigma

namespace Erdos975

def IsTwist (g : ℕ → ℂ) : Prop :=
  (∀ d : ℕ, 0 < d → ‖g d‖ ≤ 1) ∧ ∀ p d : ℕ, 0 < p → 0 < d → g (p*d) = g p * g d

def phaseCost (g : ℕ → ℂ) (p : ℕ) : ℝ := 1 - (g p).re

def phaseSum (g : ℕ → ℂ) (w : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  ∑ d ∈ m.divisors, g d * ↑(w (x + log d))

variable {g : ℕ → ℂ} {w : ℝ → ℝ} {m k p : ℕ} {L δ : ℝ}

lemma phaseCost_mem (hg : IsTwist g) {p : ℕ} (hp : p.Prime) :
    phaseCost g p ∈ Set.Icc (0 : ℝ) 2 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm (g p)).trans (hg.1 p hp.pos))
  unfold phaseCost; constructor <;> linarith

private lemma phase_pair (hg : IsTwist g) (hp : p.Prime) :
    ‖1 + g p‖ ≤ 2 - phaseCost g p / 2 := by
  have h := (phaseCost_mem hg hp).2
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hg.1 p hp.pos) 2
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, ← Complex.sq_norm,
    one_mul, Complex.conj_re]
  unfold phaseCost
  nlinarith [sq_nonneg (1 - (g p).re)]

private lemma norm_sum_card {s : Finset ℕ} {A : ℕ → ℂ} {B : ℝ}
    (h : ∀ j ∈ s, ‖A j‖ ≤ B) : ‖∑ j ∈ s, A j‖ ≤ #s * B := by
  refine (norm_sum_le ..).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s _ B h

lemma phaseSum_le (hg : IsTwist g) (hw : ∀ x, |w x| ≤ 1) (m : ℕ) (x : ℝ) :
    ‖phaseSum g w m x‖ ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply]
  refine le_trans (norm_sum_card (B := 1) ?_) (mul_one _).le
  intro d hd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_one₀ (hg.1 _ (Nat.pos_of_mem_divisors hd)) (abs_nonneg _) (hw _)

private lemma norm_adjacent (hk : 0 < k) {A : ℕ → ℂ} {R D : ℝ} (hD : 0 ≤ D)
    (hR : ∀ j : ℕ, ‖A j‖ ≤ R) (hp : ∀ j : ℕ, ‖A j + A (j+1)‖ ≤ 2*R-D) :
    ‖∑ j ∈ range (k+1), A j‖ ≤ (k+1 : ℝ) * (R-D/4) := by
  have he : 2 * ∑ j ∈ range (k+1), A j =
      (∑ j ∈ range k, (A j + A (j+1))) + (A 0 + A k) := by
    rw [sum_add_distrib, two_mul]
    nth_rw 1 [sum_range_succ]
    rw [sum_range_succ' A k]; abel
  have h : 2 * ‖∑ j ∈ range (k+1), A j‖ ≤ k * (2*R-D) + (R+R) := by
    rw [← Complex.norm_two, ← norm_mul, he]
    refine (norm_add_le ..).trans (add_le_add ?_ ((norm_add_le ..).trans (add_le_add (hR _) (hR _))))
    simpa using norm_sum_card (s := range k) (A := fun j => A j + A (j+1)) (fun j _ => hp j)
  nlinarith [le_mul_of_one_le_left hD (show (1 : ℝ) ≤ k by exact_mod_cast hk)]

private lemma sum_by_power (hp : p.Prime) (hc : (p^k).Coprime m) (F : ℕ → ℂ) :
    (∑ d ∈ (p^k*m).divisors, F d) =
      ∑ j ∈ range (k+1), ∑ d ∈ m.divisors, F (p^j*d) := by
  have he : (p^k*m).divisors =
      ((p^k).divisors ×ˢ m.divisors).image (fun u => u.1 * u.2) := by
    rw [Nat.divisors_mul]; rfl
  have hinj := card_image_iff.mp (he ▸ (hc.card_divisors_mul.trans (card_product _ _).symm))
  rw [he,sum_image hinj,sum_product,Nat.sum_divisors_prime_pow hp]

private lemma adjacent_diff (hg : IsTwist g) (hp : p.Prime)
    (hw : ∀ x y : ℝ, 0 ≤ y → |w (x+y) - w x| ≤ L*y) (x : ℝ) (j m : ℕ) :
    ‖(∑ d ∈ m.divisors, g (p^(j+1)*d) * ↑(w (x + log (p^(j+1)*d : ℕ)))) -
      g p * ∑ d ∈ m.divisors, g (p^j*d) * ↑(w (x + log (p^j*d : ℕ)))‖ ≤
      σ 0 m * (L * log p) := by
  rw [mul_sum,← sum_sub_distrib,ArithmeticFunction.sigma_zero_apply]
  refine norm_sum_card fun d hd => ?_
  have h₁ := Nat.pos_of_mem_divisors hd
  have h₂ : 0 < p^j*d := Nat.mul_pos (Nat.pow_pos hp.pos) h₁
  have h₃ : 0 < p := hp.pos
  rw [pow_succ',mul_assoc, hg.2 _ _ hp.pos h₂, ← mul_assoc (g p), ← mul_sub, ← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
  · rw [norm_mul]
    exact mul_le_one₀ (hg.1 _ hp.pos) (norm_nonneg _) (hg.1 _ h₂)
  rw [Nat.cast_mul p,log_mul (by positivity) (by positivity), add_comm (log (p : ℝ)), ← add_assoc]
  exact hw _ _ hp.log_pos.le

private def remain (g : ℕ → ℂ) (L δ : ℝ) (m : ℕ) :=
  2 * L * log m / δ - primeCost (phaseCost g) m / 8

private lemma phase_power (hg : IsTwist g) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hw : ∀ x y : ℝ, 0 ≤ y → |w (x+y) - w x| ≤ L*y)
    (hp : p.Prime) (hk : 0 < k) (hm : 0 < m) (hc : (p^k).Coprime m)
    (ih : ∀ y : ℝ, ‖phaseSum g w m y‖ ≤ σ 0 m * (δ + exp (remain g L δ m))) (x : ℝ) :
    ‖phaseSum g w (p^k*m) x‖ ≤ σ 0 (p^k*m) * (δ + exp (remain g L δ (p^k*m))) := by
  let A (j : ℕ) := ∑ d ∈ m.divisors, g (p^j*d) * ↑(w (x + log (p^j*d : ℕ)))
  let a := phaseCost g p
  let E := exp (remain g L δ m)
  have ha : 0 ≤ a := (phaseCost_mem hg hp).1
  have hE : 0 < E := exp_pos _
  have hp' := hp.pos
  have hAj (j : ℕ) : ‖A j‖ ≤ σ 0 m * (δ + E) := by
    have he : A j = g (p^j) * phaseSum g w m (x + log (p^j : ℕ)) := by
      rw [phaseSum,mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hd' := Nat.pos_of_mem_divisors hd
      have hgd := hg.2 (p^j) d (by positivity) hd'
      rw [hgd, Nat.cast_mul, log_mul (by positivity) (by positivity), ← add_assoc,mul_assoc]
    rw [he,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg.1 _ (by positivity))).trans (ih _)
  have hrem : remain g L δ m + (2 * L * log p / δ - a/8) ≤ remain g L δ (p^k*m) := by
    have h₁ := le_mul_of_one_le_left hp.log_pos.le (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    unfold remain
    have he : primeCost (phaseCost g) (p^k) = phaseCost g p := by
      rw [primeCost,Nat.primeFactors_prime_pow hk.ne' hp, sum_singleton]
    rw [primeCost_mul hc, he,
      Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_pow,log_pow]
    rw [mul_add, add_div]
    unfold a
    linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*L by positivity)) hδ.le]
  rw [phaseSum,sum_by_power hp hc,ArithmeticFunction.sigma_zero_apply,hc.card_divisors_mul,
    Nat.divisors_prime_pow hp,card_map,card_range,← ArithmeticFunction.sigma_zero_apply,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,mul_assoc]
  by_cases h : a/8 ≤ 2*L*log p/δ
  · have hle : E ≤ exp (remain g L δ (p^k*m)) := exp_le_exp.mpr (by linarith)
    refine (norm_sum_card (s := range (k+1)) (A := A) (fun j _ => hAj j)).trans ?_
    rw [card_range, Nat.cast_add,Nat.cast_one]
    gcongr
  have hvs : L * log p ≤ a/2 * δ := by
    linarith [(div_lt_iff₀ hδ).mp (lt_of_not_ge h), mul_nonneg ha hδ.le]
  have hadj (j : ℕ) : ‖A j + A (j+1)‖ ≤ 2 * (σ 0 m * (δ+E)) - σ 0 m * (a/2 * E) := by
    have hd : ‖A (j+1) - g p * A j‖ ≤ σ 0 m * (L*log p) := adjacent_diff hg hp hw x j m
    calc
      _ = ‖(1+g p) * A j + (A (j+1) - g p * A j)‖ := by congr 1; ring
      _ ≤ (2 - a/2) * (σ 0 m * (δ+E)) + σ 0 m * (a/2 * δ) := by
        refine (norm_add_le ..).trans (add_le_add ?_ (hd.trans (mul_le_mul_of_nonneg_left hvs (by positivity))))
        rw [norm_mul]
        exact mul_le_mul (phase_pair hg hp) (hAj j) (norm_nonneg _)
          ((norm_nonneg _).trans (phase_pair hg hp))
      _ = _ := by ring
  refine (norm_adjacent hk (by positivity) hAj hadj).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h' : E * (1-a/8) ≤ exp (remain g L δ (p^k*m)) := by
    calc
      _ ≤ E * exp (-(a/8)) := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(a/8))]) hE.le
      _ = exp (remain g L δ m + -(a/8)) := (exp_add ..).symm
      _ ≤ _ := by
        have h₀ : 0 ≤ 2 * L * log p / δ := div_nonneg (mul_nonneg (by positivity) hp.log_pos.le) hδ.le
        rw [exp_le_exp]; linarith
  linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (σ 0 m) (α := ℝ))]

/-- A pointwise bound for multiplicative phases in a logarithmic window.
In particular the relative error tends to zero as soon as `L * log m`
stays bounded and the sum of `1 - Re g(p)` over `p ∣ m` tends to infinity. -/
theorem phaseSum_bound (hg : IsTwist g) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hw₀ : ∀ x : ℝ, |w x| ≤ 1)
    (hw : ∀ x y : ℝ, 0 ≤ y → |w (x+y) - w x| ≤ L*y) (m : ℕ) (x : ℝ) :
    ‖phaseSum g w m x‖ ≤ σ 0 m * (δ + exp (2 * L * log m / δ - primeCost (phaseCost g) m / 8)) := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [phaseSum]
    by_cases hm' : m = 1
    · refine (phaseSum_le hg hw₀ m x).trans (le_mul_of_one_le_right (by positivity) ?_)
      simp [hm',primeCost,hδ.le]
    let p := m.minFac
    let k := m.factorization p
    let d := ordCompl[p] m
    have hp : p.Prime := Nat.minFac_prime hm'
    have hk : 0 < k := (hp.dvd_iff_one_le_factorization hm.ne').mp (Nat.minFac_dvd _)
    have hd : 0 < d := Nat.ordCompl_pos p hm.ne'
    have he : p^k*d = m := Nat.ordProj_mul_ordCompl_eq_self _ _
    have hlt : d < m := (lt_mul_of_one_lt_left hd (one_lt_pow₀ hp.one_lt hk.ne')).trans_eq he
    have hc : (p^k).Coprime d := (Nat.coprime_ordCompl hp hm.ne').pow_left k
    rw [← he]
    exact phase_power hg hL hδ hw hp hk hd hc (ih d hlt) x

end Erdos975
