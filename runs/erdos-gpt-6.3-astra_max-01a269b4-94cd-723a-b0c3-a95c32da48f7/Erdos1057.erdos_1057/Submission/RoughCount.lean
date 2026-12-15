import Submission.Weights

namespace Erdos1057
open Finset

private lemma rough_factor_bound {n R : ℕ} (hn : 8 ≤ n) (hR : 0 < R)
    (hR' : R ≤ (n ^ n) ^ 2) : 2 * R.primeFactors.card ≤ n ^ 4 := by
  have hcount : R.primeFactors.card ≤ n * n * 2 := by
    apply (Nat.pow_le_pow_iff_right (show 1 < 2 by omega)).mp
    calc
      2 ^ R.primeFactors.card = ∏ _p ∈ R.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ R.primeFactors, p := prod_le_prod' fun _ hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ R := Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R)
      _ ≤ (n ^ n) ^ 2 := hR'
      _ ≤ ((2 ^ n) ^ n) ^ 2 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ = 2 ^ (n * n * 2) := by rw [pow_mul, pow_mul]
  calc
    _ ≤ 2 * (n * n * 2) := Nat.mul_le_mul_left _ hcount
    _ = 2 ^ 2 * n ^ 2 := by ring
    _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = n ^ 4 := by ring

private lemma rough_sqrt_sum {n R : ℕ} (hn : 8 ≤ n) (hR : 0 < R) (hR' : R ≤ (n ^ n) ^ 2)
    (T : Finset ℕ) (hT : ∀ d, d ∈ T ↔ Rough (n ^ 8) d ∧ d ∣ R) :
    ∑ d ∈ T, 1 / Real.sqrt d ≤ 2 := by
  let Q := R.primeFactors.filter fun q => n ^ 8 < q
  let w (d : ℕ) := 1 / Real.sqrt d
  have hw (d : ℕ) : 0 ≤ w d := by unfold w; positivity
  have hn0 : 0 < n := by omega
  have hQsum : ∑ q ∈ Q, w q ≤ 1 / 2 := by
    calc
      _ ≤ ∑ _q ∈ Q, 1 / (n : ℝ) ^ 4 := by
        refine sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity) ?_
        apply Real.le_sqrt_of_sq_le
        rw [← pow_mul]
        exact_mod_cast (show n ^ 8 < q from (mem_filter.mp hq).2).le
      _ = (Q.card : ℝ) / (n : ℝ) ^ 4 := by rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
        have hc : Q.card ≤ R.primeFactors.card := card_filter_le ..
        exact_mod_cast (Nat.mul_le_mul_left 2 hc).trans (rough_factor_bound hn hR hR')
  -- Removing any prime factor of a nonunit leaves another rough divisor.
  have hcover : T.erase 1 ⊆ (Q ×ˢ T).image (fun z => z.1 * z.2) := by
    intro d hd
    obtain ⟨hd1, hdT⟩ := mem_erase.mp hd
    obtain ⟨hr, hdR⟩ := (hT d).mp hdT
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
    have hQ : q ∈ Q := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq, hqd.trans hdR, hR.ne'⟩, hr.2 q hq hqd⟩
    obtain ⟨m, rfl⟩ := hqd
    have hm : m ∣ q * m := dvd_mul_left _ _
    have hmT : m ∈ T := (hT m).mpr ⟨hr.of_dvd hm, hm.trans hdR⟩
    exact mem_image.mpr ⟨(q, m), mem_product.mpr ⟨hQ, hmT⟩, rfl⟩
  have hsum : ∑ d ∈ T.erase 1, w d ≤ 1 / 2 * ∑ d ∈ T, w d := by
    calc
      _ ≤ ∑ d ∈ (Q ×ˢ T).image (fun z => z.1 * z.2), w d :=
        sum_le_sum_of_subset_of_nonneg hcover fun d _ _ => hw d
      _ ≤ ∑ z ∈ Q ×ˢ T, w (z.1 * z.2) := sum_image_le_of_nonneg fun d _ => hw d
      _ = (∑ q ∈ Q, w q) * ∑ d ∈ T, w d := by
        rw [sum_product, sum_mul]
        refine sum_congr rfl fun q _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun d _ => ?_
        simp only [w, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), one_div, mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_right hQsum (sum_nonneg fun d _ => hw d)
  have h1 : 1 ∈ T := (hT 1).mpr ⟨Rough.one _, one_dvd _⟩
  have hw1 : w 1 = 1 := by simp [w]
  change ∑ d ∈ T, w d ≤ 2
  linarith only [hsum, hw1, add_sum_erase T w h1]

/-- Few integers can have a predecessor divisible by a large rough divisor of `R`. -/
theorem few_large_rough {n R X V : ℕ} (hn : 8 ≤ n) (hR : 0 < R) (hR' : R ≤ (n^n)^2) (hV : 1 ≤ V)
    (P : Finset ℕ) (hP : ∀ p ∈ P, 1 < p ∧ p ≤ X ∧ ∃ d : ℕ, Rough (n^8) d ∧ d ∣ R ∧ d ∣ p - 1 ∧ V^2 < d) :
    P.card * V ≤ 2 * X := by
  classical
  let T := R.divisors.filter (Rough (n ^ 8))
  have hT : ∀ d, d ∈ T ↔ Rough (n ^ 8) d ∧ d ∣ R := by
    intro d
    simp [T, Nat.mem_divisors, hR.ne', and_comm]
  let D := T.filter fun d => V ^ 2 < d
  let M (d : ℕ) := (Ioc 0 X).filter fun z => d ∣ z
  have hcard : P.card ≤ ∑ d ∈ D, X / d := by
    calc
      _ ≤ (D.biUnion M).card := by
        apply card_le_card_of_injOn (fun p => p - 1)
        · intro p hp
          obtain ⟨hp1, hpX, d, hr, hdR, hdp, hVd⟩ := hP p hp
          refine mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨(hT d).mpr ⟨hr, hdR⟩, hVd⟩, ?_⟩
          exact mem_filter.mpr ⟨mem_Ioc.mpr
            ⟨Nat.sub_pos_of_lt hp1, (Nat.sub_le p 1).trans hpX⟩, hdp⟩
        · intro a ha b hb hab
          have ha1 := (hP a ha).1
          have hb1 := (hP b hb).1
          change a - 1 = b - 1 at hab
          omega
      _ ≤ ∑ d ∈ D, (M d).card := card_biUnion_le
      _ = _ := sum_congr rfl fun d _ => Nat.Ioc_filter_dvd_card_eq_div X d
  have hsum : ∑ d ∈ D, 1 / Real.sqrt d ≤ 2 := by
    refine le_trans ?_ (rough_sqrt_sum hn hR hR' T hT)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hterm (d : ℕ) (hd : d ∈ D) :
      ((X / d : ℕ) : ℝ) * V ≤ (X : ℝ) * (1 / Real.sqrt d) := by
    have hVd : V ^ 2 < d := (mem_filter.mp hd).2
    have hd0 : 0 < d := (show 0 < V ^ 2 by positivity).trans hVd
    have hroot : (V : ℝ) ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by exact_mod_cast hVd.le)
    rw [mul_one_div, le_div_iff₀ (by positivity), mul_assoc]
    calc
      _ ≤ ((X / d : ℕ) : ℝ) * (Real.sqrt d * Real.sqrt d) := by gcongr
      _ = ((X / d : ℕ) : ℝ) * d := by rw [Real.mul_self_sqrt (by positivity)]
      _ ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X d
  have htotal : (P.card : ℝ) * V ≤ 2 * (X : ℝ) := by
    calc
      _ ≤ (↑(∑ d ∈ D, X / d) : ℝ) * V :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ ≤ (X : ℝ) * ∑ d ∈ D, 1 / Real.sqrt d := by
        rw [Nat.cast_sum, sum_mul, mul_sum]
        exact sum_le_sum hterm
      _ ≤ (X : ℝ) * 2 := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg X)
      _ = _ := mul_comm _ _
  exact_mod_cast htotal

end Erdos1057
