import Submission.Mertens
import Submission.Scales

/-!
# Semiprime contribution to the quadratic inequality

Each box is a product of two independent bands of primes. The smaller
band gives a strict saving by the two-frequency inequality at `±t`.
For the larger one, apply the sparse large sieve on the full set of
ordinates. This forces quadratic mass away from the prime support.
-/
noncomputable section
namespace Erdos972.Spectral.Sparse
open Erdos972.Analytic Erdos972.Selberg Finset Complex
open scoped ComplexConjugate

variable {a b B c u v X Y A z p q : ℕ} {S : Finset ℝ}

/-- The frequency conditions used in the semiprime comparison. -/
structure SparseSet (a b Y : ℕ) (S : Finset ℝ) : Prop where
  size : #S < Y
  root : 0 ∉ S
  good : Good b ((Y:ℝ)^10) (hi a Y) (insert 0 S)
  large : ∀ t ∈ S, 1010000 ≤ Real.log b * |t| ∧ 2*|t| ≤ hi a Y

private lemma mult_test (h₀ : 0 ∉ S) (A b B c X u v : ℕ) :
    (∑ p ∈ band A u, ∑ q ∈ band c v, w p * w q *
      (test (insert 0 S) (dualAt b B X) (p*q)).re) =
      (∑ p ∈ band A u, w p) * (∑ q ∈ band c v, w q) * Real.log b +
      (∑ t ∈ S, conj (poly B X t) * (poly A u t * poly c v t)).re := by
  simp only [test_zero h₀,add_re,ofReal_re,mul_add,sum_add_distrib]
  congr 1
  · rw [sum_mul_sum,sum_mul]; simp only [sum_mul]
  simp only [← re_ofReal_mul, ← re_sum]
  congr 1
  have he (t : ℝ) : conj (poly B X t) * (poly A u t * poly c v t) =
      ∑ p ∈ band A u, ∑ q ∈ band c v, ↑(w p*w q) * (conj (poly B X t) * osc (t*Real.log (p*q))) := by
    unfold poly
    rw [sum_mul_sum,mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hp' := (mem_band.mp hp).2.pos
    have hq' := (mem_band.mp hq).2.pos
    rw [Real.log_mul (by positivity) (by positivity),mul_add,osc_add,ofReal_mul]; ring
  simp only [he,mul_sum,Nat.cast_mul]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]

private lemma mult_norm (ha : Setup a Y A u) (hb : Setup a Y b v) (hx : Setup a Y b X)
    (hB : B ≤ b) (hab : Real.log b = 101*Real.log A) (hc : c ≤ b) (hy : 3 ≤ Y) (hs : SparseSet a b Y S) :
    ‖∑ t ∈ S, conj (poly B X t)*(poly A u t * poly c v t)‖ ≤
      (73/100) * Real.log A * (Real.log b)^2 := by
  have ha₀ := Real.log_nonneg (by exact_mod_cast Nat.le_of_lt ha.width : (1:ℝ) ≤ A)
  obtain ⟨_,_,_,hf',_,hu'⟩ := hx.build
  have h₁ := score_upto hB eps_pos.le eps_le hf' hs.good hs.root hx.width
    (hu' _ (by positivity) (by exact_mod_cast hs.size))
  obtain ⟨_,_,_,hf,_,hu⟩ := hb.build
  have h₂ := score_upto hc eps_pos.le eps_le hf hs.good hs.root hb.width
    (hu _ (by positivity) (by exact_mod_cast hs.size))
  have h₃ : ∑ t ∈ S, ‖poly B X t‖ * ‖poly c v t‖ ≤ (1+2*eps)*(Real.log b)^2 := by
    have h : ∑ t ∈ S, 2 * (‖poly B X t‖ * ‖poly c v t‖) ≤
        ∑ t ∈ S, (energy B X t + energy c v t) := by
      refine sum_le_sum fun t _ => ?_
      unfold energy
      linarith only [sq_nonneg (‖poly B X t‖ - ‖poly c v t‖)]
    rw [← mul_sum,sum_add_distrib] at h
    unfold score at h₁ h₂
    linarith only [h₁,h₂,h]
  refine (norm_sum_le ..).trans ?_
  refine le_trans (b := 72/100 * Real.log A * ∑ t ∈ S, ‖poly B X t‖ * ‖poly c v t‖) ?_
    ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [norm_mul,norm_mul,norm_conj,mul_left_comm]
    have h₀ := (hs.large t ht).1
    rw [hab] at h₀
    have h := ha.point (t := t) hy (by linarith only [h₀]) (hs.large t ht).2
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · unfold eps
    linarith only [mul_nonneg ha₀ (sq_nonneg (Real.log b))]

/-- Contribution of an independent product of prime bands to the dual test. -/
lemma box (ha : Setup a Y A u) (hb : Setup a Y b v) (hx : Setup a Y b X)
    (hB : B ≤ b) (hab : Real.log b = 101*Real.log A) (hc : c ≤ b) (hy : 3 ≤ Y) (hs : SparseSet a b Y S)
    (hu : 0 < u) (hv : 0 < v) (hc' : 0 < c)
    (h₁ : logLoss ≤ Real.log A / 100) (h₂ : 98/100 * Real.log b ≤ Real.log c - logLoss) :
    (3/100) * Real.log A * (Real.log b)^3 ≤
      ∑ p ∈ band A u, ∑ q ∈ band c v, w p * w q *
        ‖test (insert 0 S) (dualAt b B X) (p*q)‖^2 := by
  let M := (∑ p ∈ band A u, w p) * (∑ q ∈ band c v, w q)
  let R := ∑ t ∈ S, conj (poly B X t) * (poly A u t * poly c v t)
  have ha₀ := Real.log_nonneg (by exact_mod_cast Nat.le_of_lt ha.width : (1:ℝ) ≤ A)
  have hb₀ := Real.log_nonneg (by exact_mod_cast Nat.le_of_lt hb.width : (1:ℝ) ≤ b)
  have hm : 96/100 * Real.log A * Real.log b ≤ M := by
    have he := mul_le_mul (show 99/100*Real.log A ≤ ∑ p ∈ band A u, w p by
        linarith only [band_lower (Nat.le_of_lt ha.width) hu,h₁])
      (h₂.trans (band_lower hc' hv)) (by positivity) (sum_nonneg fun _ _ => w_nonneg _)
    linarith only [mul_nonneg ha₀ hb₀, he]
  have hr : -(73/100 * Real.log A * (Real.log b)^2) ≤ R.re := by
    have hh : -R.re ≤ ‖R‖ := by simpa using re_le_norm (-R)
    exact neg_le.mp (hh.trans (mult_norm ha hb hx hB hab hc hy hs))
  have h := mult_test hs.root A b B c X u v
  change _ = M * Real.log b + R.re at h
  calc
    _ ≤ 2*(Real.log b/10)*(M*Real.log b+R.re) - M*(Real.log b/10)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log b)),
        mul_le_mul_of_nonneg_right hr hb₀, mul_nonneg ha₀ (pow_nonneg hb₀ 3)]
    _ ≤ _ := by
      rw [← h]
      unfold M
      rw [sum_mul_sum,sum_mul,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun p hp => ?_
      rw [mul_sum,sum_mul,← sum_sub_distrib]
      refine sum_le_sum fun q hq => ?_
      rw [mul_left_comm,← mul_sub]
      exact mul_le_mul_of_nonneg_left (tangent ..) (mul_nonneg (w_nonneg _) (w_nonneg _))

private lemma semiroot (hp : p.Prime) (hq : q.Prime) (hz : 1 ≤ z) (hz' : z^2 ≤ X)
    (hx : 20 ≤ Real.log X) (h₁ : X ≤ p^4) (h₂ : X < q^2) :
    H z ≤ 10 * root z (p*q) := by
  have hzq : z < q := by
    by_contra! he
    exact h₂.not_ge ((Nat.pow_le_pow_left he 2).trans hz')
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hz'
  have hzx := (Nat.le_self_pow (by decide : 2 ≠ 0) z).trans hz'
  rw [root_semiprime hp hq hzq]
  by_cases h : p ≤ z
  · have hu : 0 < z/p := Nat.div_pos h hp.pos
    have hu' : Real.log (↑(z/p:ℕ):ℝ) ≤ Real.log z - Real.log p := by
      have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
      rw [← Real.log_div (by positivity) hp₀.ne']
      apply Real.log_le_log (by positivity)
      rw [le_div_iff₀ hp₀]
      exact_mod_cast Nat.div_mul_le_self _ _
    have h₃ := Real.log_le_log (by positivity : 0 < (X:ℝ))
      (by exact_mod_cast h₁ : (X:ℝ) ≤ p^4)
    rw [Real.log_pow] at h₃
    norm_num at h₃
    have h₄ := Real.log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hzx : (z:ℝ) ≤ X)
    linarith only [hu',h₃,h₄,H_log hz,H_le z,H_le (z/p),hx]
  rw [Nat.div_eq_of_lt (lt_of_not_ge h),show H 0 = 0 by simp [H]]
  linarith [H_nonneg z]

/-- A selected semiprime is counted by the positive part of the sieve
with density comparable with the expected semiprime density. -/
lemma semivalue (hp : p.Prime) (hq : q.Prime) (hz : 1 ≤ z) (hz' : z^2 ≤ X)
    (hx : 20 ≤ Real.log X) (h₁ : X ≤ p^4) (h₂ : X < q^2) (hb : 1 ≤ b)
    (h₃ : p*q ≤ b*X) (h₄ : b ≤ X) (U : Finset ℝ) (f : ℝ → ℂ) :
    w p * w q * ‖test U f (p*q)‖^2 ≤ 400 * Real.log X * value b X z U f (p*q) := by
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hz'
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hy := H_pos hz
  have hl : 0 < Real.log X := by linarith
  have hm : Real.log X ≤ Real.log (b*(X:ℝ)) := Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.le_mul_of_pos_left X hb)
  have h₅ : Real.log p * Real.log q ≤ 4 * (Real.log X)^2 := by
    have hh : Real.log (p*(q:ℝ)) ≤ Real.log ((X:ℝ)^2) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast h₃.trans (by rw [sq]; exact Nat.mul_le_mul_right X h₄)
    rw [Real.log_mul hp'.ne' hq'.ne', Real.log_pow] at hh
    norm_num at hh
    have h₆ := Real.log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ p)
    have h₇ := Real.log_nonneg (by exact_mod_cast hq.one_le : (1:ℝ) ≤ q)
    nlinarith only [mul_le_mul (by linarith : Real.log p ≤ 2*Real.log X)
      (by linarith : Real.log q ≤ 2*Real.log X) h₇ (by positivity)]
  have hv : Real.log p * Real.log q ≤ 400 * Real.log X * root z (p*q)^2 * rate b X z := by
    have h₆ := pow_le_pow_left₀ hy.le (semiroot hp hq hz hz' hx h₁ h₂) 2
    rw [rate,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right h₅ (sq_nonneg (H z))
    linarith only [hh, mul_le_mul_of_nonneg_left (mul_le_mul h₆ hm hl.le (sq_nonneg _))
      (show 0 ≤ 4 * Real.log X by positivity)]
  simp only [w,coeff,hp,hq,ite_true,value,amplitude,Nat.cast_mul]
  have h₆ := mul_le_mul_of_nonneg_right hv (sq_nonneg (‖test U f (p*q)‖))
  field_simp
  linarith only [h₆]

end Erdos972.Spectral.Sparse
