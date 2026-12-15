import FormalConjecturesUtil

/-!
# A finite Vaughan estimate

We expand Dirichlet convolution against a test function on a finite hyperbola.
Two short coefficient sums use only prefix cancellation; the remaining long
convolution has both coefficients supported above the cutoff.
-/

open Finset Real
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section
namespace Erdos5.Av

local notation "μℝ" => (μ : ArithmeticFunction ℝ)
local notation "ζℝ" => (ζ : ArithmeticFunction ℝ)

private def cut (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

private lemma cut_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    cut U f n = if n ≤ U then f n else 0 := rfl

private lemma sub_apply' (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, sub_eq_add_neg]

private lemma vaughan_identity (U : ℕ) :
    Λ = cut U μℝ * ArithmeticFunction.log - cut U μℝ * (cut U Λ * ζℝ) + cut U Λ +
      (μℝ - cut U μℝ) * ((Λ - cut U Λ) * ζℝ) := by
  symm
  calc
    _ = μℝ * (Λ * ζℝ) - cut U Λ * (μℝ * ζℝ) + cut U Λ := by
      rw [← vonMangoldt_mul_zeta]
      ring
    _ = Λ := by simp

private def corr (X : ℕ) (G : ℕ → ℝ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ Icc 1 X, f n * G n

private lemma corr_mul (X : ℕ) (G : ℕ → ℝ) (f g : ArithmeticFunction ℝ) :
    corr X G (f * g) = ∑ m ∈ Icc 1 X, f m * corr (X / m) (fun n => G (m * n)) g := by
  simp only [corr, ArithmeticFunction.mul_apply, sum_mul, mul_sum, ← mul_assoc, sum_sigma']
  refine sum_nbij' (fun ⟨_, m, n⟩ => ⟨m, n⟩) (fun ⟨m, n⟩ => ⟨m * n, m, n⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, m, n⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    rcases h with ⟨⟨_, hX⟩, rfl, hk⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul hk)
    have hn : 0 < n := Nat.pos_of_ne_zero (right_ne_zero_of_mul hk)
    simp only [mem_sigma, mem_Icc]
    exact ⟨⟨hm, (Nat.le_mul_of_pos_right m hn).trans hX⟩, hn,
      (Nat.le_div_iff_mul_le hm).mpr ((mul_comm n m).le.trans hX)⟩
  · rintro ⟨m, n⟩ h
    simp only [mem_sigma, mem_Icc] at h
    obtain ⟨⟨hm, _⟩, hn, hnX⟩ := h
    have hp : 0 < m * n := Nat.mul_pos hm hn
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hp, (mul_comm m n).le.trans ((Nat.le_div_iff_mul_le hm).mp hnX)⟩, trivial, hp.ne'⟩
  · rintro ⟨k, m, n⟩ h
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at h
    rw [← h.2.1]
  · exact fun _ _ => rfl
  · rintro ⟨k, m, n⟩ h
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at h
    rw [← h.2.1]

private lemma cut_bound {B C : ℝ} (X U : ℕ) (f : ArithmeticFunction ℝ) (F : ℕ → ℝ)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hf : ∀ n ≤ U, |f n| ≤ B) (hF : ∀ n, |F n| ≤ C) :
    |∑ n ∈ Icc 1 X, cut U f n * F n| ≤ U * (B * C) := by
  let S := (Icc 1 X).filter (· ≤ U)
  have hcard : S.card ≤ U := by
    have hs : S ⊆ Icc 1 U := fun n hn =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
    simpa using card_le_card hs
  simp only [cut_apply, ite_mul, zero_mul, ← sum_filter]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul S _ (B * C) ?_).trans ?_)
  · intro n hn
    rw [abs_mul]
    exact mul_le_mul (hf n (mem_filter.mp hn).2) (hF n) (abs_nonneg _) hb
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hb hc)

private lemma log_mono_nat {n m : ℕ} (h : n ≤ m) : log n ≤ log m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using log_natCast_nonneg m
  exact log_le_log (by positivity) (Nat.cast_le.mpr h)

-- Partial summation with increasing weights, keeping the endpoint term separate.
private lemma log_prefix {C : ℝ} (F : ℕ → ℝ) (hc : 0 ≤ C)
    (hF : ∀ n : ℕ, |∑ i ∈ Icc 1 n, F i| ≤ C) {N X : ℕ} (hn : N ≤ X) :
    |corr N F ArithmeticFunction.log| ≤ 2 * log X * C := by
  let S (n : ℕ) := ∑ i ∈ Icc 1 n, F i
  let W (n : ℕ) := ∑ i ∈ Icc 1 n, log i * F i
  have rem (n : ℕ) : |W n - log n * S n| ≤ log n * C := by
    induction n with
    | zero => simp [W, S]
    | succ n ih =>
      have he : W (n + 1) - log (n + 1 : ℕ) * S (n + 1) =
          (W n - log n * S n) - (log (n + 1 : ℕ) - log n) * S n := by
        unfold W S
        rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        ring
      rw [he]
      have hd := sub_nonneg.mpr (log_mono_nat (Nat.le_succ n))
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hd]
      exact (add_le_add ih (mul_le_mul_of_nonneg_left (hF n) hd)).trans_eq (by ring)
  change |W N| ≤ _
  calc
    _ ≤ |W N - log N * S N| + |log N * S N| := by
      simpa only [sub_zero] using abs_sub_le (W N) (log N * S N) 0
    _ ≤ log N * C + log N * C := by
      rw [abs_mul, abs_of_nonneg (log_natCast_nonneg N)]
      exact add_le_add (rem N) (mul_le_mul_of_nonneg_left (hF N) (log_natCast_nonneg N))
    _ = 2 * log N * C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (log_mono_nat hn) (by norm_num)) hc

private lemma mu_bdd (n : ℕ) : |μℝ n| ≤ (1 : ℝ) := by
  rw [intCoe_apply]
  exact_mod_cast (abs_moebius_le_one (n := n))

private lemma mangoldt_bdd {X U : ℕ} (h : U ≤ X) (n : ℕ) (hn : n ≤ U) :
    |Λ n| ≤ log X := by
  rw [abs_of_nonneg vonMangoldt_nonneg]
  exact vonMangoldt_le_log.trans (log_mono_nat (hn.trans h))

private lemma typeI {X U : ℕ} (hux : U ≤ X) (G : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h1 : ∀ m N : ℕ, |∑ n ∈ Icc 1 N, G (m * n)| ≤ C) :
    |corr X G (cut U μℝ * ArithmeticFunction.log)| ≤ U * (1 * (2 * log X * C)) ∧
    |corr X G (cut U μℝ * (cut U Λ * ζℝ))| ≤ U * (1 * (U * (log X * C))) := by
  have hl := log_natCast_nonneg X
  constructor
  · rw [corr_mul]
    apply cut_bound _ _ _ _ zero_le_one (by positivity) (fun n _ => mu_bdd n)
    intro m
    exact log_prefix _ hc (h1 m) (Nat.div_le_self X m)
  · rw [corr_mul]
    apply cut_bound _ _ _ _ zero_le_one (by positivity) (fun n _ => mu_bdd n)
    intro m
    rw [corr_mul]
    apply cut_bound _ _ _ _ hl hc (mangoldt_bdd hux)
    intro n
    unfold corr
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) (h1 (m * n) (X / m / n))
    intro k hk
    have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1
    rw [natCoe_apply, zeta_apply_ne hk0, Nat.cast_one, one_mul, mul_assoc]

private lemma typeII {X U : ℕ} (G : ℕ → ℝ) {D : ℝ}
    (h2 : ∀ a b : ℕ → ℝ, (∀ i ≤ U, a i = 0) → (∀ i ≤ U, b i = 0) →
      (∀ i ≤ X, |a i| ≤ 1) → (∀ i ≤ X, |b i| ≤ log X) →
      |∑ m ∈ Icc 1 X, ∑ n ∈ Icc 1 (X / m), a m * b n * G (m * n)| ≤ D) :
    |corr X G ((μℝ - cut U μℝ) * ((Λ - cut U Λ) * ζℝ))| ≤ D := by
  rw [corr_mul]
  simp only [corr, mul_sum, ← mul_assoc]
  apply h2 (fun i => (μℝ - cut U μℝ) i) (fun i => ((Λ - cut U Λ) * ζℝ) i)
  · intro i hi
    simp only [sub_apply', cut_apply, if_pos hi, sub_self]
  · intro i hi
    rw [coe_mul_zeta_apply]
    refine sum_eq_zero fun d hd => ?_
    have hdi := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
      (Nat.dvd_of_mem_divisors hd)
    simp only [sub_apply', cut_apply, if_pos (hdi.trans hi), sub_self]
  · intro i _
    rw [sub_apply', cut_apply]
    split
    · simp
    · rw [sub_zero]
      exact mu_bdd i
  · intro i hi
    rw [coe_mul_zeta_apply]
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans (b := ∑ d ∈ i.divisors, Λ d) (sum_le_sum ?_) ?_
    · intro d _
      rw [sub_apply', cut_apply]
      split <;> simp [abs_of_nonneg vonMangoldt_nonneg]
    · rw [vonMangoldt_sum]
      exact log_mono_nat hi

-- The small arguments have total Λ-weight at most V log X. The remaining nonprimes
-- have total Λ-weight at most ψ(X) - θ(X), hence at most 2 V log X.
private lemma prime_error {X V : ℕ} (hx : 2 ≤ X) (hvx : V ≤ X) (hroot : X ≤ V ^ 2)
    (G : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C) (h0 : ∀ n, |G n| ≤ C) :
    |corr X G Λ - ∑ p ∈ (Ioc V X).filter Nat.Prime, log p * G p| ≤ 3 * V * log X * C := by
  have hl := log_natCast_nonneg X
  have hs : |corr X G (cut V Λ)| ≤ V * (log X * C) :=
    cut_bound X V Λ G hl hc (mangoldt_bdd hvx) h0
  let R := (Ioc V X).filter (fun n => ¬ Nat.Prime n)
  have hr : ∑ n ∈ R, Λ n ≤ 2 * V * log X := by
    have hcheb := Chebyshev.psi_sub_theta_le (x := X) (by exact_mod_cast (show 1 ≤ X by omega))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at hcheb
    have hsq : √(X : ℝ) ≤ V := sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hroot⟩
    have hsub : R ⊆ (Ioc 0 X).filter (fun n => ¬ Nat.Prime n) := by
      intro n hn
      simp only [R, mem_filter, mem_Ioc] at hn ⊢
      exact ⟨⟨lt_of_le_of_lt (Nat.zero_le _) hn.1.1, hn.1.2⟩, hn.2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans
      (hcheb.trans ?_)
    gcongr
  have hrG : |∑ n ∈ R, Λ n * G n| ≤ 2 * V * log X * C := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ n ∈ R, Λ n * C := by
        refine sum_le_sum fun n _ => ?_
        rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_left (h0 n) vonMangoldt_nonneg
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hr hc
  have hsplit : corr X G Λ = corr X G (cut V Λ) + ∑ n ∈ Ioc V X, Λ n * G n := by
    have hI : (Icc 1 X).filter (fun n => ¬ n ≤ V) = Ioc V X := by
      ext n
      simp only [mem_filter, mem_Icc, mem_Ioc]
      omega
    unfold corr
    rw [← sum_filter_add_sum_filter_not (Icc 1 X) (fun n => n ≤ V) (fun n => Λ n * G n), hI]
    simp only [sum_filter, cut_apply, ite_mul, zero_mul]
  have hp : ∑ n ∈ (Ioc V X).filter Nat.Prime, Λ n * G n =
      ∑ p ∈ (Ioc V X).filter Nat.Prime, log p * G p := by
    exact sum_congr rfl fun n hn => by rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [hsplit, ← sum_filter_add_sum_filter_not (Ioc V X) Nat.Prime (fun n => Λ n * G n),
    hp, add_sub_assoc, add_sub_cancel_left]
  exact (abs_add_le ..).trans ((add_le_add hs hrG).trans_eq (by ring))

/-- Vaughan's inequality for a bounded test function with cancellation on
multiples and a bilinear estimate above the cutoff `U`. -/
theorem vaughan {X U V : ℕ} (hx : 2 ≤ X) (hu : 1 ≤ U) (hv : U ≤ V) (hvx : V ≤ X) (hroot : X ≤ V^2)
    (G : ℕ → ℝ) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h0 : ∀ m, |G m| ≤ C) (h1 : ∀ m N : ℕ, |∑ n ∈ Icc 1 N, G (m*n)| ≤ C)
    (h2 : ∀ a b : ℕ → ℝ, (∀ i ≤ U, a i = 0) → (∀ i ≤ U, b i = 0) →
      (∀ i ≤ X, |a i| ≤ 1) → (∀ i ≤ X, |b i| ≤ log X) →
      |∑ m ∈ Icc 1 X, ∑ n ∈ Icc 1 (X/m), a m * b n * G (m*n)| ≤ D) :
    |∑ p ∈ (Ioc V X).filter Nat.Prime, log p * G p| ≤
      D + 100 * ((U : ℝ)^2 + V) * C * (1 + log X)^2 := by
  have _ := hd  -- Also implied by the bilinear estimate itself.
  have hux := hv.trans hvx
  have hl := log_natCast_nonneg X
  obtain ⟨ha, hb⟩ := typeI hux G hc h1
  have hs : |corr X G (cut U Λ)| ≤ U * (log X * C) :=
    cut_bound X U Λ G hl hc (mangoldt_bdd hux) h0
  have ht := typeII G h2
  have hp := prime_error hx hvx hroot G hc h0
  have he : corr X G Λ = corr X G (cut U μℝ * ArithmeticFunction.log) -
      corr X G (cut U μℝ * (cut U Λ * ζℝ)) + corr X G (cut U Λ) +
      corr X G ((μℝ - cut U μℝ) * ((Λ - cut U Λ) * ζℝ)) := by
    conv => lhs; rw [vaughan_identity U]
    simp only [corr, ArithmeticFunction.add_apply, sub_apply', add_mul, sub_mul,
      sum_add_distrib, sum_sub_distrib]
  calc
    _ ≤ D + ((U : ℝ)^2 + 3 * U + 3 * V) * C * log X := by
      rw [abs_le] at ha hb hs ht hp ⊢
      constructor <;> linarith only [he, ha, hb, hs, ht, hp]
    _ ≤ _ := by
      have hu' : (1 : ℝ) ≤ U := by exact_mod_cast hu
      have hcoef : (U : ℝ)^2 + 3 * U + 3 * V ≤ 100 * ((U : ℝ)^2 + V) := by
        nlinarith [sq_nonneg ((U : ℝ) - 1), show (0 : ℝ) ≤ V by positivity]
      have hlog : log X ≤ (1 + log X)^2 := by nlinarith [sq_nonneg (log X)]
      exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right hcoef hc)
        hlog hl (by positivity))

end Erdos5.Av
