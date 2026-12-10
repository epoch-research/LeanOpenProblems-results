import Submission.PolyBase

/-! # Weight of good partners in a restricted sum -/

noncomputable section

namespace Erdos126.Poly

private lemma wt_support_sum (S : Finset ℕ) (n : ℕ) (h : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, wt p n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_subset_zero_on_sdiff (Nat.support_factorization n ▸ h)
  · intro p hp
    have hh : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
    simp [wt, hh]
  · intros; rfl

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
  rw [wt_support_sum S (x+b) hs]
  have hle := Finset.sum_le_sum (s:=S) fun p hp ↦ wt_good_pointwise hm hx hb (hS p hp) (hg p hp)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq'] at hle
  by_cases h2 : 2 ∈ S
  · simpa [h2] using hle
  · simp [h2] at hle
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

end Erdos126.Poly
