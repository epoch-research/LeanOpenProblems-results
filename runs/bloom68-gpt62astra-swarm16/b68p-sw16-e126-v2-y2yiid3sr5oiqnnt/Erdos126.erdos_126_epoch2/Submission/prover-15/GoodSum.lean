import Submission.Weights

/-! # Good partners and individual prime weights -/

namespace Erdos126.Poly
private lemma wt_min_gcd {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) :
    min (wt p x) (wt p y) = wt p (x.gcd y) := by
  have hp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  simp only [wt, Nat.factorization_gcd hx.ne' hy.ne', Finsupp.inf_apply,
    Nat.cast_min, min_mul_of_nonneg _ _ hp0]

private lemma wt_two_mul (x p : ℕ) (hx : 0 < x) :
    wt p (2*x) = wt p x + (if p = 2 then Real.log 2 else 0) := by
  simp only [wt, Nat.factorization_mul (by decide : 2 ≠ 0) hx.ne', Finsupp.add_apply,
    Nat.cast_add, Nat.prime_two.factorization, Finsupp.single_apply]
  by_cases h : p=2
  · simp [h, add_mul, add_comm]
  · simp [h, Ne.symm h]

private lemma wt_good_pointwise {M K p x b : ℕ} (hM : 0 < M) (hx : 0 < x) (hb : 0 < b)
    (hp : p.Prime) (h : ¬ Exc M K p x b) :
    wt p (x+b) ≤ min (wt p x) (wt p b) + ht M / K + if p=2 then Real.log 2 else 0 := by
  have h0 : 0 ≤ ht M / K := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*M by omega))
  have h2 : 0 ≤ (if p=2 then Real.log 2 else 0) := by split_ifs <;> positivity
  have hg : min (wt p x) (wt p (x+b)) = min (wt p x) (wt p b) := by
    rw [wt_min_gcd hp hx (by omega), wt_min_gcd hp hx hb, add_comm x b, Nat.gcd_add_self_right]
  by_cases hh : wt p x ≤ wt p (x+b)
  · rw [← hg, min_eq_left hh]
    have hle := le_of_not_gt h
    change wt p (x+b) ≤ wt p (2*x) + ht M / K at hle
    rw [wt_two_mul x p hx] at hle
    linarith
  · rw [← hg, min_eq_right (le_of_not_ge hh)]
    linarith

lemma good_sum (S : Finset ℕ) (M K x b : ℕ) (hm : 0 < M) (_hk : 0 < K)
    (hx : 0 < x) (hb : 0 < b) (hS : ∀ p ∈ S, p.Prime) (hs : (x+b).primeFactors ⊆ S)
    (hg : ∀ p ∈ S, ¬ Exc M K p x b) :
    Real.log ((x+b:ℕ):ℝ) ≤ (∑ p ∈ S, min (wt p x) (wt p b)) + (S.card:ℝ)*(ht M / (K:ℝ)) + Real.log 2 := by
  classical
  rw [← sum_wt_eq S (x+b) (by omega) hs]
  have hle := Finset.sum_le_sum (s:=S) fun p hp ↦ wt_good_pointwise hm hx hb (hS p hp) (hg p hp)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq'] at hle
  by_cases h2 : 2 ∈ S
  · simpa [h2] using hle
  · simp [h2] at hle
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

lemma bounds_of_good (S : Finset ℕ) (x c : ℕ) (hx : 0<x) (hc : 0<c) (D : ℝ)
    (h : Real.log ((x+c:ℕ):ℝ) ≤ ∑ p ∈ S, min (wt p x) (wt p c) + D + Real.log 2) :
    (Real.log x ≤ Real.log c + D + Real.log 2) ∧
    (Real.log c ≤ ∑ p ∈ S, wt p c + D + Real.log 2) ∧
    (∀ p ∈ S, ¬p∣x → wt p c ≤ D+Real.log 2) := by
  have hx' : Real.log x ≤ Real.log ((x+c:ℕ):ℝ) :=
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast Nat.le_add_right x c)
  have hc' : Real.log c ≤ Real.log ((x+c:ℕ):ℝ) :=
    Real.log_le_log (by exact_mod_cast hc) (by exact_mod_cast Nat.le_add_left c x)
  have hsum (U : Finset ℕ) : ∑ q ∈ U, min (wt q x) (wt q c) ≤ ∑ q ∈ U, wt q c :=
    Finset.sum_le_sum fun _ _ => min_le_right ..
  have hle := sum_wt_le S c hc
  refine ⟨by linarith [hsum S], by linarith [hsum S], ?_⟩
  intro p hp hpx
  have hzero : wt p x = 0 := by simp [wt, Nat.factorization_eq_zero_of_not_dvd hpx]
  have hnonneg := wt_nonneg p c
  have hmin : min (wt p x) (wt p c) = 0 := by rw [hzero, min_eq_left hnonneg]
  have hsum' := hsum (S.erase p)
  rw [Finset.sum_erase_eq_sub hp, Finset.sum_erase_eq_sub hp] at hsum'
  linarith
end Erdos126.Poly
