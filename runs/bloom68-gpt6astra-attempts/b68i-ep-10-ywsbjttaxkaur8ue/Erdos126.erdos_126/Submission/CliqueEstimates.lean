import Submission.KernelEnergy
import Submission.PrimeKernels
import Submission.HeightCompression

/-!
# Global residual estimates for prime-supported cliques

The exact prime-by-prime identities give the logarithmic sum bound and a
positive difference gap. We derive a dyadic trace estimate and the total
score forced by a family of zero-valuation witnesses. These estimates apply
to positive integers and use the actual integer height.
-/

namespace Erdos126Polynomial

open Erdos126Arithmetic Erdos126Kernel

lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

lemma log_pnat_nonneg (a : ℕ+) : 0 ≤ Real.log (a : ℝ) := by
  apply Real.log_nonneg
  exact_mod_cast (Nat.succ_le_of_lt a.pos)

lemma natAbs_sub_cast (a b : ℕ+) :
    (((a : ℤ) - (b : ℤ)).natAbs : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (Int.natCast_natAbs ((a : ℤ) - (b : ℤ)))
  simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] using h

/-- The global sum identity retains the common, nonnegative baseline. -/
theorem global_sum_identity (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S)
    {a b : ℕ+} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    Real.log ((a : ℝ) + (b : ℝ)) =
      (∑ p ∈ S, baseline p a b) + sumOp S kernel a b := by
  calc
    Real.log ((a : ℝ) + (b : ℝ)) =
        ∑ p ∈ S, (padicValNat p ((a : ℕ) + (b : ℕ)) : ℝ) * Real.log p := by
      simpa only [Nat.cast_add] using
        (sum_padicValNat_mul_log_eq S hS _ (hsupport a ha b hb hab)).symm
    _ = _ := by
      unfold sumOp
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      exact sum_pair_identity (hS p hp) hab

/-- The opposite-sign residual is at most the logarithm of the pair sum. -/
theorem sumOp_le_log (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S)
    {a b : ℕ+} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    sumOp S kernel a b ≤ Real.log ((a : ℝ) + (b : ℝ)) := by
  rw [global_sum_identity A S hS hsupport ha hb hab]
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun p _ => baseline_nonneg p a b))

/-- The partial difference factorization bounds the same-sign residual plus baseline. -/
theorem global_sub_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {a b : ℕ+} (hab : a ≠ b) :
    (∑ p ∈ S, baseline p a b) + sumSame S kernel a b ≤
      Real.log |(a : ℝ) - (b : ℝ)| := by
  have hne : (a : ℤ) - (b : ℤ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hab)
  have h := sum_padicValNat_mul_log_le S hS
    ((a : ℤ) - (b : ℤ)).natAbs (Int.natAbs_pos.mpr hne)
  rw [natAbs_sub_cast] at h
  calc
    (∑ p ∈ S, baseline p a b) + sumSame S kernel a b =
        ∑ p ∈ S, (padicValInt p ((a : ℤ) - (b : ℤ)) : ℝ) * Real.log p := by
      unfold sumSame
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      exact (sub_pair_identity (hS p hp) hab).symm
    _ ≤ _ := h

/-- Subtracting cancels the baseline, giving a genuinely positive global gap. -/
theorem residual_gap_ge (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S)
    {a b : ℕ+} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    Real.log ((a : ℝ) + (b : ℝ)) - Real.log |(a : ℝ) - (b : ℝ)| ≤
      sumOp S kernel a b - sumSame S kernel a b := by
  have hsum := global_sum_identity A S hS hsupport ha hb hab
  have hsub := global_sub_le S hS hab
  linarith

theorem residual_gap_pos (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S)
    {a b : ℕ+} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    0 < sumOp S kernel a b - sumSame S kernel a b := by
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast a.pos
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast b.pos
  have hd0 : 0 < |(a : ℝ) - (b : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
  have hlt : |(a : ℝ) - (b : ℝ)| < (a : ℝ) + (b : ℝ) := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hlog := Real.log_lt_log hd0 hlt
  have hgap := residual_gap_ge A S hS hsupport ha hb hab
  linarith

/-- All residual sums in a clique with maximum `N` are bounded by `log N + log 2`. -/
theorem sumOp_le_max (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S)
    (N : ℕ+) (hmax : ∀ a ∈ A, (a : ℕ) ≤ (N : ℕ))
    {a b : ℕ+} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    sumOp S kernel a b ≤ Real.log (N : ℝ) + Real.log 2 := by
  have haN : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmax a ha
  have hbN : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmax b hb
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast a.pos
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast b.pos
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast N.ne_zero
  calc
    sumOp S kernel a b ≤ Real.log ((a : ℝ) + (b : ℝ)) :=
      sumOp_le_log A S hS hsupport ha hb hab
    _ ≤ Real.log ((N : ℝ) * 2) := Real.log_le_log (by positivity) (by linarith)
    _ = _ := Real.log_mul hN0 (by norm_num)

/-- A dyadic interval has at most `1 + s (k+2)` vertices. -/
theorem card_le_dyadic (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S) (k : ℕ)
    (hlo : ∀ a ∈ A, 2 ^ k ≤ (a : ℕ))
    (hhi : ∀ a ∈ A, (a : ℕ) < 2 ^ (k + 1)) :
    A.card ≤ 1 + S.card * (k + 2) := by
  have hd := log_two_pos
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hlo' : ∀ a ∈ A, (2 : ℝ) ^ k ≤ (a : ℝ) := by
    intro a ha
    exact_mod_cast hlo a ha
  have hhi' : ∀ a ∈ A, (a : ℝ) < 2 * (2 : ℝ) ^ k := by
    intro a ha
    have h : (a : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hhi a ha
    simpa only [pow_succ, mul_comm] using h
  have hbound : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      sumOp S kernel a b ≤ ((k : ℝ) + 2) * Real.log 2 := by
    intro a ha b hb hab
    have ha0 : 0 < (a : ℝ) := by exact_mod_cast a.pos
    have hb0 : 0 < (b : ℝ) := by exact_mod_cast b.pos
    have hsum : (a : ℝ) + (b : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      rw [pow_add]
      norm_num
      linarith [hhi' a ha, hhi' b hb]
    calc
      sumOp S kernel a b ≤ Real.log ((a : ℝ) + (b : ℝ)) :=
        sumOp_le_log A S hS hsupport ha hb hab
      _ ≤ Real.log ((2 : ℝ) ^ (k + 2)) := Real.log_le_log (by positivity) hsum
      _ = _ := by rw [Real.log_pow]; push_cast; rfl
  have hgap : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Real.log 2 ≤ sumOp S kernel a b - sumSame S kernel a b := by
    intro a ha b hb hab
    have hd0 : 0 < |(a : ℝ) - (b : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
    have hdiff : |(a : ℝ) - (b : ℝ)| ≤ (2 : ℝ) ^ k := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hlo' a ha, hlo' b hb, hhi' a ha, hhi' b hb]
    have hsum : 2 * |(a : ℝ) - (b : ℝ)| ≤ (a : ℝ) + (b : ℝ) := by
      linarith [hlo' a ha, hlo' b hb]
    have hlog := Real.log_le_log (by positivity : 0 < 2 * |(a : ℝ) - (b : ℝ)|) hsum
    rw [Real.log_mul (by norm_num) hd0.ne'] at hlog
    have hg := residual_gap_ge A S hS hsupport ha hb hab
    linarith
  have ht := trace_bound A S kernel (by positivity : 0 ≤ ((k : ℝ) + 2) * Real.log 2)
    hd hbound hgap
  have hc : (A.card : ℝ) ≤ 1 + (S.card : ℝ) * ((k : ℝ) + 2) := by
    apply (mul_le_mul_iff_right₀ hd).mp
    nlinarith
  exact_mod_cast hc

/-- A zero-valuation witness saves the entire valuation at its own prime. -/
theorem baseline_sum_le_of_witness (S : Finset ℕ) {p : ℕ} (hp : p ∈ S)
    (a b : ℕ+) (hb : padicValNat p (b : ℕ) = 0) :
    (∑ q ∈ S, baseline q a b) ≤
      (∑ q ∈ S, (padicValNat q (a : ℕ) : ℝ) * Real.log q) -
        (padicValNat p (a : ℕ) : ℝ) * Real.log p + Real.log 2 := by
  have h := Finset.sum_le_sum (fun q (_ : q ∈ S) => baseline_le_sub_of_witness p q a b hb)
  have hc : (∑ q ∈ S, if q = 2 then Real.log (2 : ℝ) else 0) ≤ Real.log 2 := by
    simp only [Finset.sum_ite_eq']
    split_ifs <;> linarith [log_two_pos]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', if_pos hp] at h
  simp only [Finset.sum_ite_eq'] at hc
  linarith

/-- The witnesses force total opposite-sign score at least `log a - s log 2`.
Witnesses may repeat; `a` is excluded from their image. -/
theorem witness_score_ge (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hsupport : SumSupported A S) (hs : 1 ≤ S.card)
    (j : S → ℕ+) (hj : ∀ p, j p ∈ A)
    (hjzero : ∀ p : S, padicValNat (p : ℕ) (j p : ℕ) = 0)
    {a : ℕ+} (ha : a ∈ A) (haj : ∀ p, a ≠ j p) :
    Real.log (a : ℝ) - (S.card : ℝ) * Real.log 2 ≤
      ∑ p : S, sumOp S kernel a (j p) := by
  let b : ℝ := ∑ q ∈ S, (padicValNat q (a : ℕ) : ℝ) * Real.log q
  have hb : b ≤ Real.log (a : ℝ) := sum_padicValNat_mul_log_le S hS _ a.pos
  have hs' : 1 ≤ (S.card : ℝ) := by exact_mod_cast hs
  have hper : ∀ p : S, Real.log (a : ℝ) - b +
      (padicValNat (p : ℕ) (a : ℕ) : ℝ) * Real.log (p : ℕ) - Real.log 2 ≤
        sumOp S kernel a (j p) := by
    intro p
    have hbas := baseline_sum_le_of_witness S p.property a (j p) (hjzero p)
    have hsum := global_sum_identity A S hS hsupport ha (hj p) (haj p)
    have ha0 : 0 < (a : ℝ) := by exact_mod_cast a.pos
    have hj0 : 0 < (j p : ℝ) := by exact_mod_cast (j p).pos
    have hlog : Real.log (a : ℝ) ≤ Real.log ((a : ℝ) + (j p : ℝ)) :=
      Real.log_le_log ha0 (by linarith)
    change _ ≤ b - _ + _ at hbas
    linarith
  have htotal := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset S)) => hper p)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_coe] at htotal
  have hweight : (∑ p : S, (padicValNat (p : ℕ) (a : ℕ) : ℝ) *
      Real.log (p : ℕ)) = b := Finset.sum_coe_sort S
        (fun p : ℕ => (padicValNat p (a : ℕ) : ℝ) * Real.log (p : ℝ))
  rw [hweight] at htotal
  change (S.card : ℝ) * Real.log (a : ℝ) - (S.card : ℝ) * b + b -
    (S.card : ℝ) * Real.log 2 ≤ _ at htotal
  nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hb)]

/-- The elementary sign injection, transferred to positive-natural finite sets. -/
theorem card_le_two_pow (A : Finset ℕ+) (S : Finset ℕ)
    (hsupport : SumSupported A S) : A.card ≤ 2 ^ S.card := by
  classical
  have h := Erdos126PrimeBound.card_le_two_pow_of_support (A.image PNat.val) S
    (by
      intro a ha
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
      exact a.pos)
    (by
      intro a ha b hb hab p hp hpd
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact hsupport a' ha' b' hb' (fun h => hab (congrArg PNat.val h)) p hp hpd)
  simpa only [Finset.card_image_of_injective _ PNat.coe_injective] using h

end Erdos126Polynomial
