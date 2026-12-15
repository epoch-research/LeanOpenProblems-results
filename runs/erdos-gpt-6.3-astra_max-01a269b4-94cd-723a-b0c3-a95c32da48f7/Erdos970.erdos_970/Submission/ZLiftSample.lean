import Submission.ZLiftBase

/-! # Sampling a whole set of successful primes

Average the tests over the primes already successful for `u` and apply the
sampling guarantee to this *one* array.  Its large sampled average and the
mass bound on a sparse sample leave many primes with large response for the
same sample.  Reduction of the translation then gives certificate hits.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.Lift
open Real Finset

/-- A test vanishes on the diagonal `p ∣ m`, and off it the discrepancy
has absolute value at most one. -/
private theorem test_le (hf : FDisc) {a : ℕ} {T P : ℝ} {S : Finset ℕ}
    (hS : ∀ m ∈ S, 0 < m) {w : ℕ → ℕ → ℝ} (hw : HTest a T P S w)
    (x : ℝ) (u : ℤ) {p : ℕ} (hp : p ∈ block P) {m : ℕ} (hm : m ∈ S) :
    |w p m * disc x u m p (res u p)| ≤ T^(2*a+2) := by
  obtain ⟨hsize, hzero⟩ := hw p hp m hm
  by_cases h : p ∣ m
  · simp only [hzero h, zero_mul, abs_zero]
    exact (abs_nonneg _).trans hsize
  · have hprime := (mem_pr.mp hp).1
    have hd := (hf x u m p hprime (hS m hm) h).1 _ (res_lt u hprime.pos)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans hsize

/-- `Sparse` at the empty set bounds the whole mass by `T`. -/
private theorem sampled_le {a : ℕ} {T : ℝ} (hT : 0 ≤ T) {S : Finset ℕ}
    {v g : ℕ → ℝ} (hv : Sparse T S v) (hg : ∀ m ∈ S, |g m| ≤ T^(2*a+2)) :
    |∑ m ∈ S, v m * g m| ≤ T^(2*a+3) := by
  have hsum : ∑ m ∈ S, v m ≤ T := by simpa using hv.2 ∅
  calc
    _ ≤ ∑ m ∈ S, |v m * g m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S, v m * T^(2*a+2) := by
      refine sum_le_sum fun m hm ↦ ?_
      rw [abs_mul, abs_of_nonneg (hv.1 m hm)]
      exact mul_le_mul_of_nonneg_left (hg m hm) (hv.1 m hm)
    _ = (∑ m ∈ S, v m) * T^(2*a+2) := (sum_mul ..).symm
    _ ≤ T * T^(2*a+2) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = T^(2*a+3) := (pow_succ' T (2*a+2)).symm

/-- A threshold argument for a real-valued (not necessarily nonnegative)
response. The primes below threshold contribute at most `#A/T^3`. -/
private theorem many_large (a : ℕ) {T P : ℝ} (hT : 2 ≤ T) {A : Finset ℕ}
    {R : ℕ → ℝ} (hA : P/T ≤ (A.card:ℝ))
    (hsize : ∀ p ∈ A, |R p| ≤ T^(2*a+3))
    (havg : (A.card:ℝ) * (1/T^2) ≤ ∑ p ∈ A, R p) :
    P/T^(2*a+10) ≤ ((A.filter fun p ↦ 1/T^3 ≤ |R p|).card:ℝ) := by
  have hT0 : 0 < T := by linarith
  let H := fun p ↦ 1/T^3 ≤ |R p|
  let B := A.filter H
  have hlarge : ∑ p ∈ A with H p, R p ≤ (B.card:ℝ) * T^(2*a+3) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp ↦ (le_abs_self _).trans (hsize p (mem_filter.mp hp).1)
  have hsmall : ∑ p ∈ A with ¬H p, R p ≤ (A.card:ℝ) * (1/T^3) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le A (fun p ↦ ¬H p))) (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp ↦ (le_abs_self _).trans (not_le.mp (mem_filter.mp hp).2).le
  have hgap : 1/T^3 + 1/T^3 ≤ 1/T^2 := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show T^3 = T * T^2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [← sum_filter_add_sum_filter_not A H R] at havg
  have hcount : (A.card:ℝ) * (1/T^3) ≤ (B.card:ℝ) * T^(2*a+3) := by
    have h := (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg A.card)).trans
      (havg.trans (add_le_add hlarge hsmall))
    rw [mul_add] at h
    exact le_of_add_le_add_right h
  rw [mul_one_div, div_le_iff₀ (by positivity)] at hcount
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    P ≤ (A.card:ℝ) * T := (div_le_iff₀ hT0).mp hA
    _ ≤ (B.card:ℝ) * T^(2*a+3) * T^3 * T := mul_le_mul_of_nonneg_right hcount hT0.le
    _ = (B.card:ℝ) * T^(2*a+7) := by
      rw [mul_assoc (B.card:ℝ), ← pow_add, mul_assoc, ← pow_succ]
    _ ≤ (B.card:ℝ) * T^(2*a+10) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg _)

private theorem sum_avg (S A : Finset ℕ) (g : ℕ → ℕ → ℝ) (r : ℕ → ℝ) :
    ∑ m ∈ S, r m * ((∑ p ∈ A, g p m) / (A.card:ℝ)) =
      (∑ p ∈ A, ∑ m ∈ S, r m * g p m) / (A.card:ℝ) := by
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]

/-- With the family of samples fixed independently of `u`, choose one that
preserves many hits, using just the residue of `u` modulo its `d`. -/
theorem sample_hits (hf : FDisc) {a : ℕ} {T P x : ℝ} (hT : 2 ≤ T) (hP : 1 < P)
    {S : Finset ℕ} (hS : ∀ m ∈ S, 0 < m) {w : ℕ → ℕ → ℝ} (hw : HTest a T P S w)
    {v : ℕ → ℕ → ℝ}
    (hv : ∀ d : ℕ, Sparse T S (v d) ∧ ∀ m ∈ S, v d m ≠ 0 → m ∣ d)
    (hsamp : ∀ F : ℕ → ℝ, (∀ m ∈ S, |F m| ≤ T^(2*a+2)) →
      1/T ≤ ∑ m ∈ S, F m / m →
      ∃ d ∈ seg (exp (T^13)), 1/T^2 ≤ ∑ m ∈ S, v d m * F m)
    (u : ℤ) (hu : P/T ≤ (((block P).filter fun p ↦
      1/T ≤ resp x u S w (fun m ↦ 1/m) p (res u p)).card:ℝ)) :
    ∃ d ∈ seg (exp (T^13)),
      P/T^(2*a+10) ≤ ((certHits P (cert T P x S w (v d) (res u d)) u).card:ℝ) := by
  have hT0 : 0 < T := by linarith
  have hP0 : 0 < P := by linarith
  let A := (block P).filter fun p ↦ 1/T ≤ resp x u S w (fun m ↦ 1/m) p (res u p)
  have hA : P/T ≤ (A.card:ℝ) := hu
  have hApos : 0 < (A.card:ℝ) := lt_of_lt_of_le (div_pos hP0 hT0) hA
  let g := fun p m ↦ w p m * disc x u m p (res u p)
  have hg : ∀ p ∈ A, ∀ m ∈ S, |g p m| ≤ T^(2*a+2) := fun _ hp _ hm ↦
    test_le hf hS hw x u (mem_filter.mp hp).1 hm
  -- Use the *same* average to test both the reciprocal and the sampled weights.
  let F := fun m ↦ (∑ p ∈ A, g p m) / (A.card:ℝ)
  have hF : ∀ m ∈ S, |F m| ≤ T^(2*a+2) := by
    intro m hm
    dsimp only [F]
    rw [abs_div, abs_of_pos hApos, div_le_iff₀' hApos, ← nsmul_eq_mul, ← sum_const]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ hg p hp m hm)
  have swap (r : ℕ → ℝ) : ∑ m ∈ S, r m * F m =
      (∑ p ∈ A, resp x u S w r p (res u p)) / (A.card:ℝ) := sum_avg S A g r
  have hrecip : 1/T ≤ ∑ m ∈ S, F m / m := by
    calc
      _ ≤ (∑ p ∈ A, resp x u S w (fun m ↦ 1/m) p (res u p)) / (A.card:ℝ) := by
        rw [le_div_iff₀' hApos, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun p hp ↦ (mem_filter.mp hp).2
      _ = ∑ m ∈ S, (1/(m:ℝ)) * F m := (swap (fun m ↦ 1/m)).symm
      _ = _ := sum_congr rfl fun m _ ↦ by rw [mul_comm, mul_one_div]
  obtain ⟨d, hd, havg⟩ := hsamp F hF hrecip
  rw [swap, le_div_iff₀' hApos] at havg
  let R := fun p ↦ resp x u S w (v d) p (res u p)
  have hR : ∀ p ∈ A, |R p| ≤ T^(2*a+3) := fun p hp ↦
    sampled_le hT0.le (hv d).1 (hg p hp)
  refine ⟨d, hd, (many_large a hT hA hR havg).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro p hp
  obtain ⟨hpA, hpR⟩ := mem_filter.mp hp
  have hpP := (mem_filter.mp hpA).1
  refine mem_filter.mpr ⟨hpP, mem_cert.mpr ⟨hpP, res_lt u (mem_pr.mp hpP).1.pos, ?_⟩⟩
  rw [resp_res x u (mem_seg.mp hd).1 w (hv d).2]
  exact hpR

end E970.Zip.Lift
