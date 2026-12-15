import Submission.AvBilinear
import Submission.AvVaughan
import Submission.AvHyperbola

/-!
# Prime sum bound for a family of primitive tests

Complete periods cancel in the signed sums along multiples. For the absolute
sums, each period costs at most the original test's mass on one period.
-/

open Finset Real

namespace Erdos5.Av

private lemma whole_period {q : ℕ} (hq : 0 < q) (g : ℕ → ℝ)
    (hp : ∀ x y : ℕ, x ≡ y [MOD q] → g x = g y) (K : ℕ) :
    ∑ i ∈ Ioc K (K+q), g i = ∑ i ∈ range q, g i := by
  rw [← Sift.affine_sum hq (Nat.coprime_one_right q) (K+1) g hp]
  simp only [one_mul]
  refine sum_nbij' (fun i => i - (K+1)) (fun i => K+1+i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Ioc, mem_range] at *; omega
  · intro i hi; simp only [mem_Ioc, mem_range] at *; omega
  · intro i hi; simp only [mem_Ioc] at hi; omega
  · intro i _; omega
  · intro i hi; simp only [mem_Ioc] at hi; congr 1; omega

private lemma period_bounds {q : ℕ} (hq : 0 < q) (g : ℕ → ℝ)
    (hp : ∀ x y : ℕ, x ≡ y [MOD q] → g x = g y) (hz : ∑ i ∈ range q, g i = 0)
    {W : ℝ} (hw : 0 ≤ W) (ha : ∑ i ∈ range q, |g i| ≤ W * q) (K N : ℕ) :
    |∑ i ∈ Ioc K N, g i| ≤ W * q ∧
    ∑ i ∈ Ioc K N, |g i| ≤ W * (↑(N-K) + (q:ℝ)) := by
  have hblock (k : ℕ) : ∑ i ∈ Ioc k (k+q), |g i| ≤ W * q :=
    (whole_period hq (fun i => |g i|) (fun x y h => congrArg abs (hp x y h)) k).trans_le ha
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N ≤ K+q
    · have ht : ∑ i ∈ Ioc K N, |g i| ≤ W * q :=
        (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h)
          (fun _ _ _ => abs_nonneg _)).trans (hblock K)
      exact ⟨(abs_sum_le_sum_abs ..).trans ht,
        ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hw)⟩
    · have hk : K ≤ N-q := by omega
      have hn : N-q+q = N := by omega
      obtain ⟨hi, hj⟩ := ih (N-q) (by omega)
      have hzero := whole_period hq g hp (N-q)
      have hb := hblock (N-q)
      rw [hn, hz] at hzero
      rw [hn] at hb
      constructor
      · rw [← sum_Ioc_consecutive g hk (Nat.sub_le N q), hzero, add_zero]
        exact hi
      · rw [← sum_Ioc_consecutive _ hk (Nat.sub_le N q)]
        refine (add_le_add hj hb).trans_eq ?_
        rw [← Nat.cast_add, show N-q-K+q = N-K by omega, mul_add W]

private lemma family_bounds {S : Finset (Finset ℕ)} {Q : ℕ}
    (hs : ∀ s ∈ S, Primes s ∧ s.Nonempty ∧ md s ≤ Q)
    (f : Finset ℕ → ℕ → ℝ) (hf : ∀ s ∈ S, Test s (f s)) {C : ℝ}
    (h2 : (∑ s ∈ S, (∑ x ∈ range (md s), |f s x|) / (md s : ℝ)) ≤ C)
    (m K N : ℕ) :
    |∑ n ∈ Ioc K N, ∑ s ∈ S, f s (m*n)| ≤ Q * C ∧
    ∑ n ∈ Ioc K N, |∑ s ∈ S, f s (m*n)| ≤ C * (↑(N-K) + (Q:ℝ)) := by
  let w (s) := (∑ x ∈ range (md s), |f s x|) / (md s : ℝ)
  have hb (s) (h : s ∈ S) :
      |∑ n ∈ Ioc K N, f s (m*n)| ≤ w s * Q ∧
      ∑ n ∈ Ioc K N, |f s (m*n)| ≤ w s * (↑(N-K) + (Q:ℝ)) := by
    obtain ⟨hp, hne, hq⟩ := hs s h
    have hd := (hf s h).dilate hp m
    have hw : 0 ≤ w s := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    have hm : ∑ i ∈ range (md s), |f s (m*i)| ≤ w s * md s := by
      by_cases hu : (md s).Coprime m
      · have he := Sift.affine_sum hp.pos hu 0 (fun i => |f s i|)
          (fun x y he => congrArg abs ((hf s h).center.per x y he))
        unfold w
        rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.pos.ne')]
        simpa only [zero_add] using he.le
      · have hz (i : ℕ) : f s (m*i) = 0 :=
          (hf s h).unit _ fun hi => hu (Nat.coprime_mul_iff_right.mp hi).1
        simp only [hz, abs_zero, sum_const_zero]
        exact mul_nonneg hw (Nat.cast_nonneg _)
    obtain ⟨h₁, h₂⟩ := period_bounds hp.pos _ hd.per (hd.mean hp hne) hw hm K N
    have hq' : (md s : ℝ) ≤ Q := Nat.cast_le.mpr hq
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hq' hw),
      h₂.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq') hw)⟩
  constructor
  · rw [sum_comm, mul_comm (Q:ℝ)]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun s h => (hb s h).1)).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  · refine (sum_le_sum fun n _ => abs_sum_le_sum_abs (fun s => f s (m*n)) S).trans ?_
    rw [sum_comm]
    refine (sum_le_sum (fun s h => (hb s h).2)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- Vaughan's estimate with bilinear cancellation for large primitive tests. -/
theorem large_est {S : Finset (Finset ℕ)} {Q J L : ℕ} (hq : 2 ≤ Q) (hj : 1 ≤ J) (hj' : J ≤ Q^20)
    (hl : Q^200 ≤ 2^L) (hs : ∀ s ∈ S, Primes s ∧ s.Nonempty ∧ md s ≤ Q)
    (f : Finset ℕ → ℕ → ℝ) (hf : ∀ s ∈ S, Test s (f s)) {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h1 : ∀ s ∈ S, ∑ x ∈ range (md s), |f s x| ≤ A * md s)
    (h2 : (∑ s ∈ S, (∑ x ∈ range (md s), |f s x|) / (md s : ℝ)) ≤ C) :
    |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p * ∑ s ∈ S, f s p| ≤
      100 * (L+1 : ℕ) * (Q:ℝ)^200 * (200 * log Q) * (10 * A * J + C / J) +
      200 * (Q:ℝ)^151 * C * (1 + 200 * log Q)^2 := by
  let G (x : ℕ) := ∑ s ∈ S, f s x
  have hq1 : 1 ≤ Q := by omega
  have hx : 2 ≤ Q^200 := hq.trans (Nat.le_self_pow (by decide) Q)
  have hu : 1 ≤ Q^40 := hq1.trans (Nat.le_self_pow (by decide) Q)
  have hv : Q^40 ≤ Q^150 := pow_le_pow_right₀ hq1 (by decide)
  have hvx : Q^150 ≤ Q^200 := pow_le_pow_right₀ hq1 (by decide)
  have hroot : Q^200 ≤ (Q^150)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hq1 (by decide)
  have hju : J ≤ Q^40 := hj'.trans (pow_le_pow_right₀ hq1 (by decide))
  have hqu : (Q:ℝ) ≤ (Q^40:ℕ) / (J:ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (show 0 < J from hj))]
    have h : Q * J ≤ Q^40 := calc
      _ ≤ Q * Q^20 := Nat.mul_le_mul_left Q hj'
      _ = Q^21 := (mul_comm Q _).trans (pow_succ Q 20).symm
      _ ≤ _ := pow_le_pow_right₀ hq1 (by decide)
    exact_mod_cast h
  have hprefix (m N : ℕ) : |∑ n ∈ Icc 1 N, G (m*n)| ≤ Q * C := by
    rw [show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc (0:ℕ) N]
    exact (family_bounds hs f hf h2 m 0 N).1
  have hpoint (m : ℕ) : |G m| ≤ Q * C := by simpa using hprefix m 1
  have hrow (m K N : ℕ) :
      ∑ n ∈ Ioc K N, |G (m*n)| ≤ C * (↑(N-K) + (Q^40:ℕ) / (J:ℝ)) :=
    (family_bounds hs f hf h2 m K N).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hqu) hc)
  have hb := log_natCast_nonneg (Q^200)
  have h8 : Q^8 ≤ Q^40 := pow_le_pow_right₀ hq1 (by decide)
  have hrect (M N : ℕ) (hm : Q^40 ≤ M) (hn : Q^40 ≤ N) :=
    bilinear hq1 (h8.trans hm) (h8.trans hn) (fun s h => ⟨(hs s h).1, (hs s h).2.2⟩)
      f hf ha hb h1
  have hII := hyperbola hu (hv.trans hvx) hj hju hl G (A := 10 * A) (by positivity)
    hb hc hrow hrect
  have h := vaughan hx hu hv hvx hroot G (mul_nonneg (Nat.cast_nonneg Q) hc)
    (D := 100 * (L+1 : ℕ) * ((Q^200 : ℕ):ℝ) * log (Q^200 : ℕ) * (10 * A * J + C / J))
    (by positivity) hpoint hprefix hII
  simp only [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  have h80 : ((Q:ℝ)^40)^2 ≤ (Q:ℝ)^150 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast hq1) (by decide)
  calc
    _ ≤ 100 * ((Q:ℝ)^150 + (Q:ℝ)^150) * (Q * C) := by gcongr
    _ = _ := by ring

end Erdos5.Av
