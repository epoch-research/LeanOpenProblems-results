import Submission.Proof.SharpCap

/-! # The squared Sharp sieve score on the integer line

At level `Q`, `weight` is the unnormalized square. Its expansion in divisibility
indicators uses moduli in `[1,Q²]` and has total absolute coefficient at most
`(8Q)²`.
-/

namespace Erdos970.Research.Sheet57
open Finset Brun

/-- The mass of the level-`Q` sieve with every prime through `Q`. -/
noncomputable abbrev G (Q : ℕ) : ℝ := Sharp.mass (Nat.primesLE Q) Q

/-- The unnormalized Sharp score, squared (in particular, not divided by `G Q ^ 2`). -/
noncomputable def weight (Q : ℕ) (i : ℤ) : ℝ :=
  (∑ A ∈ Sharp.family (Nat.primesLE Q) Q,
    Sharp.wt A * ∏ p ∈ A, (if p ∣ i.natAbs then 1 - (p : ℝ) else 1)) ^ 2

private theorem prime_of_family {Q : ℕ} {A : Finset ℕ}
    (hA : A ∈ Sharp.family (Nat.primesLE Q) Q) {p : ℕ} (hp : p ∈ A) : p.Prime :=
  (Nat.mem_primesLE.mp ((Sharp.mem_family.mp hA).1 hp)).2

private theorem dvd_abs_iff (d : ℕ) (i : ℤ) : d ∣ i.natAbs ↔ (d : ℤ) ∣ i :=
  Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs

/-- The square weight is nonnegative at every signed index. -/
theorem weight_nonneg (Q : ℕ) (i : ℤ) : 0 ≤ weight Q i := sq_nonneg _

/-- Every prime test is one on a rough index. -/
theorem weight_of_rough {Q : ℕ} {i : ℤ} (hi : ∀ p ∈ Nat.primesLE Q, ¬ (p : ℤ) ∣ i) :
    weight Q i = (Sharp.mass (Nat.primesLE Q) Q) ^ 2 := by
  apply congrArg (· ^ 2)
  refine sum_congr rfl fun A hA => ?_
  have hprod : (∏ p ∈ A, (if p ∣ i.natAbs then 1 - (p : ℝ) else 1)) = 1 :=
    prod_eq_one fun p hp => if_neg <|
      mt (dvd_abs_iff p i).mp (hi p ((Sharp.mem_family.mp hA).1 hp))
  rw [hprod, mul_one]

/-- The diagonal mass dominates the logarithm at positive levels. -/
theorem Glog {Q : ℕ} (_hQ : 0 < Q) : Real.log ((Q : ℝ) + 1) ≤ G Q :=
  Sharp.log_le_mass (fun _ hp => (Nat.mem_primesLE.mp hp).2) Subset.rfl

private theorem mass_le_cost (Q : ℕ) : G Q ≤ Sharp.cost (Nat.primesLE Q) Q := by
  refine sum_le_sum fun A hA =>
    le_mul_of_one_le_right (Sharp.wt_pos (fun _ => prime_of_family hA)).le ?_
  exact one_le_prod fun p _ => by simp

/-- A polynomial upper bound for the diagonal mass, uniform even at level zero. -/
theorem G_le (Q : ℕ) : G Q ≤ 8 * (Q : ℝ) :=
  (mass_le_cost Q).trans (Sharp.cost_le (fun _ hp => (Nat.mem_primesLE.mp hp).2) Q)

private theorem cost_sq_le (Q : ℕ) : (Sharp.cost (Nat.primesLE Q) Q) ^ 2 ≤ (8 * (Q : ℝ)) ^ 2 := by
  have hG : 0 ≤ G Q := sum_nonneg fun _ hA => (Sharp.wt_pos (fun _ => prime_of_family hA)).le
  exact pow_le_pow_left₀ (hG.trans (mass_le_cost Q))
    (Sharp.cost_le (fun _ hp => (Nat.mem_primesLE.mp hp).2) Q) 2

/-- Mean square on an arbitrary half-open interval of length `m`, with additive boundary cost. -/
theorem weight_sum_le (Q : ℕ) (a : ℤ) (m : ℕ) :
    (∑ i ∈ Ico a (a + m), weight Q i) ≤ (m : ℝ) * G Q + 64 * (Q : ℝ) ^ 2 := by
  have h := Sharp.raw_score_square (s := Nat.primesLE Q) (fun _ hp => (Nat.mem_primesLE.mp hp).2)
    Q 1 (by decide) (by simp) a m
  calc
    _ ≤ (m : ℝ) * G Q + (Sharp.cost (Nat.primesLE Q) Q) ^ 2 := by
      simpa [weight, liv] using h
    _ ≤ (m : ℝ) * G Q + (8 * (Q : ℝ)) ^ 2 := add_le_add le_rfl (cost_sq_le Q)
    _ = _ := by ring

/- Expand the tests, then collect the square by modulus. -/

/-- A term remembers its parent test `A` and the monomial `E ⊆ A` in that test. -/
private abbrev Term := Sigma fun _ : Finset ℕ => Finset ℕ

private def terms (Q : ℕ) : Finset Term :=
  (Sharp.family (Nat.primesLE Q) Q).sigma powerset

private noncomputable def coeff (t : Term) : ℝ := Sharp.wt t.1 * ∏ p ∈ t.2, -(p : ℝ)

private def hit (d : ℕ) (i : ℤ) : ℝ := if d ∣ i.natAbs then 1 else 0

private theorem all_dvd_iff {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime) (n : ℕ) :
    (∀ p ∈ E, p ∣ n) ↔ denom E ∣ n :=
  ⟨prod_primes_dvd n (fun p hp => (hE p hp).prime),
    fun h _ hp => (dvd_prod_of_mem id hp).trans h⟩

private theorem test_expansion {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (i : ℤ) :
    (∏ p ∈ A, (if p ∣ i.natAbs then 1 - (p : ℝ) else 1)) =
      ∑ E ∈ A.powerset, (∏ p ∈ E, -(p : ℝ)) * hit (denom E) i := by
  classical
  calc
    _ = ∏ p ∈ A, (1 + if p ∣ i.natAbs then -(p : ℝ) else 0) := by
      refine prod_congr rfl fun p _ => ?_
      by_cases h : p ∣ i.natAbs <;> simp [h, sub_eq_add_neg]
    _ = _ := by
      rw [prod_one_add]
      refine sum_congr rfl fun E hE => ?_
      have h := all_dvd_iff (fun p hp => hA p (mem_powerset.mp hE hp)) i.natAbs
      simp only [prod_ite_zero, h, hit, mul_ite, mul_one, mul_zero]

private theorem weight_eq_terms (Q : ℕ) (i : ℤ) :
    weight Q i = (∑ t ∈ terms Q, coeff t * hit (denom t.2) i) ^ 2 := by
  rw [weight, terms, sum_sigma]
  apply congrArg (· ^ 2)
  refine sum_congr rfl fun A hA => ?_
  rw [test_expansion (fun _ => prime_of_family hA) i, mul_sum]
  exact sum_congr rfl fun E _ => (mul_assoc ..).symm

/-- Before collecting terms with the same denominator the absolute cost is exact. -/
private theorem terms_abs_sum (Q : ℕ) :
    (∑ t ∈ terms Q, |coeff t|) = Sharp.cost (Nat.primesLE Q) Q := by
  rw [terms, sum_sigma, Sharp.cost]
  refine sum_congr rfl fun A hA => ?_
  have hw := Sharp.wt_pos (fun _ => prime_of_family hA)
  rw [prod_one_add, mul_sum]
  refine sum_congr rfl fun E _ => ?_
  simp only [coeff, abs_mul, abs_of_pos hw, abs_prod, abs_neg, Nat.abs_cast]

private theorem denom_bounds {Q : ℕ} {t : Term} (ht : t ∈ terms Q) :
    0 < denom t.2 ∧ denom t.2 ≤ Q := by
  obtain ⟨hA, hE⟩ := mem_sigma.mp ht
  have hsub := mem_powerset.mp hE
  have hApos : 0 < denom t.1 := prod_pos fun _ hp => (prime_of_family hA hp).pos
  exact ⟨prod_pos (fun _ hp => (prime_of_family hA (hsub hp)).pos),
    (Nat.le_of_dvd hApos (prod_dvd_prod_of_subset _ _ id hsub)).trans (Sharp.mem_family.mp hA).2⟩

private theorem hit_mul (u v : ℕ) (i : ℤ) : hit u i * hit v i = hit (u.lcm v) i := by
  by_cases hu : u ∣ i.natAbs <;> by_cases hv : v ∣ i.natAbs <;>
    simp [hit, Nat.lcm_dvd_iff, hu, hv]

/-- A single set of coefficients works at all signed indices. Combining terms in each lcm
fibre can only decrease the sum of their absolute values. -/
theorem weight_expansion (Q : ℕ) :
    ∃ c : ℕ → ℝ, (∀ i : ℤ, weight Q i = ∑ d ∈ Icc 1 (Q ^ 2),
      c d * (if (d : ℤ) ∣ i then 1 else 0)) ∧
      ∑ d ∈ Icc 1 (Q ^ 2), |c d| ≤ (8 * (Q : ℝ)) ^ 2 := by
  classical
  let T := terms Q ×ˢ terms Q
  let D (x : Term × Term) := Nat.lcm (denom x.1.2) (denom x.2.2)
  let b (x : Term × Term) := coeff x.1 * coeff x.2
  have hD (x) (hx : x ∈ T) : D x ∈ Icc 1 (Q ^ 2) := by
    obtain ⟨hu, hv⟩ := mem_product.mp hx
    obtain ⟨hu0, huQ⟩ := denom_bounds hu
    obtain ⟨hv0, hvQ⟩ := denom_bounds hv
    exact mem_Icc.mpr ⟨Nat.lcm_pos hu0 hv0,
      (Nat.lcm_le_mul hu0 hv0).trans (by simpa only [sq] using Nat.mul_le_mul huQ hvQ)⟩
  let c (d : ℕ) := ∑ x ∈ T with D x = d, b x
  refine ⟨c, ?_, ?_⟩
  · intro i
    calc
      weight Q i = ∑ x ∈ T, b x * hit (D x) i := by
        rw [weight_eq_terms, sq, sum_mul_sum]
        simp only [T, sum_product, b, D, ← hit_mul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..
      _ = ∑ d ∈ Icc 1 (Q ^ 2), ∑ x ∈ T with D x = d, b x * hit (D x) i :=
        (sum_fiberwise_of_maps_to hD _).symm
      _ = _ := by
        refine sum_congr rfl fun d _ => ?_
        dsimp only [c]
        rw [sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.mp hx).2]
        simp only [hit, dvd_abs_iff]
  · calc
      _ ≤ ∑ d ∈ Icc 1 (Q ^ 2), ∑ x ∈ T with D x = d, |b x| :=
        sum_le_sum fun _ _ => abs_sum_le_sum_abs ..
      _ = ∑ x ∈ T, |b x| := sum_fiberwise_of_maps_to hD _
      _ = (Sharp.cost (Nat.primesLE Q) Q) ^ 2 := by
        rw [← terms_abs_sum, sq, sum_mul_sum]
        simp only [T, sum_product, b, abs_mul]
      _ ≤ _ := cost_sq_le Q

end Erdos970.Research.Sheet57
