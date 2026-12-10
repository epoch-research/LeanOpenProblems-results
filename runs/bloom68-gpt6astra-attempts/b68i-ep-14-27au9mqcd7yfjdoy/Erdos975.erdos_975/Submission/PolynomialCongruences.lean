import Submission.DivisorReduction

/-!
# Exact counting of polynomial congruences

For an integer polynomial, roots modulo `q` are counted using integer divisibility,
not divisibility of `Int.toNat`. Thus the root count and periodicity remain valid
at negative and zero polynomial values. No restriction on the degree, primitivity,
or irreducibility is imposed, and no root-count asymptotic is asserted.

The finite counting results use natural-number intervals `[a, a + L)` and real
casts in their error bounds. The small-divisor results explicitly require
positivity where integer values are converted to natural numbers.
-/

open Filter Finset
open scoped Topology

namespace Erdos975.PolynomialCongruences

/-- The number of roots of `f` among the representatives `0, ..., q - 1`.
The convention at `q = 0` is the empty count. -/
def rootCount (f : Polynomial ℤ) (q : ℕ) : ℕ :=
  ((range q).filter fun r : ℕ => (q : ℤ) ∣ f.eval (r : ℤ)).card

/-- Roots of the congruence in the natural-number interval `[a, a + L)`. -/
def intervalCount (f : Polynomial ℤ) (q a L : ℕ) : ℕ :=
  ((Ico a (a + L)).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card

/-- Polynomial evaluation preserves integer congruences, including modulus zero. -/
theorem eval_modEq (f : Polynomial ℤ) {q a b : ℤ} (h : a ≡ b [ZMOD q]) :
    f.eval a ≡ f.eval b [ZMOD q] := by
  apply Int.modEq_iff_dvd.mpr
  exact (Int.modEq_iff_dvd.mp h).trans (Polynomial.sub_dvd_eval_sub b a f)

/-- Evaluation can be reduced modulo the modulus before taking the remainder. -/
theorem eval_emod (f : Polynomial ℤ) (q a : ℤ) :
    f.eval (a % q) % q = f.eval a % q :=
  eval_modEq f (Int.emod_emod a q)

/-- The divisibility definition is equivalent to evaluation over `ZMod q`. -/
theorem dvd_eval_iff_eval_map_zmod_eq_zero (f : Polynomial ℤ) (q : ℕ) (a : ℤ) :
    (q : ℤ) ∣ f.eval a ↔
      (f.map (Int.castRingHom (ZMod q))).eval (a : ZMod q) = 0 := by
  rw [Polynomial.eval_map]
  change (q : ℤ) ∣ f.eval a ↔
    f.eval₂ (Int.castRingHom (ZMod q)) ((Int.castRingHom (ZMod q)) a) = 0
  rw [Polynomial.eval₂_at_apply]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval a) q |>.symm

/-- Divisibility of a polynomial value depends only on the input residue. -/
theorem dvd_eval_nat_mod_iff (f : Polynomial ℤ) (q n : ℕ) :
    (q : ℤ) ∣ f.eval ((n % q : ℕ) : ℤ) ↔ (q : ℤ) ∣ f.eval (n : ℤ) := by
  apply (eval_modEq f _).dvd_iff
  simp only [Int.ModEq, Int.natCast_mod, Int.emod_emod]

/-- Periodicity holds for the integer-valued congruence, regardless of signs. -/
theorem dvd_eval_periodic (f : Polynomial ℤ) (q : ℕ) :
    Function.Periodic (fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)) q := by
  intro n
  apply propext
  apply (eval_modEq f _).dvd_iff
  simp only [Int.ModEq, Nat.cast_add, Int.add_emod_right]

@[simp] theorem rootCount_zero (f : Polynomial ℤ) : rootCount f 0 = 0 := by
  simp [rootCount]

@[simp] theorem rootCount_one (f : Polynomial ℤ) : rootCount f 1 = 1 := by
  simp [rootCount]

/-- The completely elementary bound on the number of roots. -/
theorem rootCount_le (f : Polynomial ℤ) (q : ℕ) : rootCount f q ≤ q :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)

@[simp] theorem intervalCount_zero (f : Polynomial ℤ) (q a : ℕ) :
    intervalCount f q a 0 = 0 := by
  simp [intervalCount]

/-- Every complete block of `q` consecutive inputs has exactly `rootCount f q` roots. -/
theorem intervalCount_period (f : Polynomial ℤ) (q a : ℕ) :
    intervalCount f q a q = rootCount f q := by
  simpa only [intervalCount, rootCount, Nat.count_eq_card_filter_range] using
    Nat.filter_Ico_card_eq_of_periodic a q _ (dvd_eval_periodic f q)

/-- Counts are additive on consecutive intervals. -/
theorem intervalCount_add (f : Polynomial ℤ) (q a L M : ℕ) :
    intervalCount f q a (L + M) =
      intervalCount f q a L + intervalCount f q (a + L) M := by
  simp only [intervalCount, Finset.card_filter]
  simpa only [Nat.add_assoc] using
    (Finset.sum_Ico_consecutive
      (fun n : ℕ => if (q : ℤ) ∣ f.eval (n : ℤ) then 1 else 0)
      (Nat.le_add_right a L) (Nat.le_add_right (a + L) M)).symm

/-- An interval of at most one period contains at most the complete root count. -/
theorem intervalCount_le_rootCount (f : Polynomial ℤ) (q a L : ℕ) (hL : L ≤ q) :
    intervalCount f q a L ≤ rootCount f q := by
  rw [← intervalCount_period f q a]
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _
    (Finset.Ico_subset_Ico le_rfl (Nat.add_le_add_left hL a))

/-- In particular, an incomplete initial set of residues contains at most all roots. -/
theorem incomplete_rootCount_le (f : Polynomial ℤ) (q R : ℕ) (hR : R ≤ q) :
    ((range R).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card ≤ rootCount f q := by
  simpa only [intervalCount, Nat.zero_add, Nat.Ico_zero_eq_range] using
    intervalCount_le_rootCount f q 0 R hR

/-- Exact counting over an arbitrary number of complete periods. -/
theorem intervalCount_mul_period (f : Polynomial ℤ) (q a k : ℕ) :
    intervalCount f q a (k * q) = k * rootCount f q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, intervalCount_add, ih, intervalCount_period, Nat.succ_mul]

/-- Exact complete-block plus final-incomplete-block decomposition. -/
theorem intervalCount_div_mod (f : Polynomial ℤ) (q a L : ℕ) :
    intervalCount f q a L =
      (L / q) * rootCount f q + intervalCount f q (a + (L / q) * q) (L % q) := by
  conv_lhs => rw [← Nat.div_add_mod L q, Nat.mul_comm q (L / q)]
  rw [intervalCount_add, intervalCount_mul_period]

/-- The discrepancy on any interval of natural inputs is at most one root count.
The main term and the error bound are in `ℝ`, not truncated natural arithmetic. -/
theorem intervalCount_sub_le (f : Polynomial ℤ) (q a L : ℕ) (hq : 0 < q) :
    |(intervalCount f q a L : ℝ) - (L : ℝ) * rootCount f q / q| ≤ rootCount f q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hrem : (intervalCount f q (a + L / q * q) (L % q) : ℝ) ≤ rootCount f q := by
    exact_mod_cast intervalCount_le_rootCount f q (a + L / q * q) (L % q)
      (Nat.mod_lt L hq).le
  have hmod : ((L % q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt L hq).le
  have hfrac_nonneg : (0 : ℝ) ≤ ((L % q : ℕ) : ℝ) * rootCount f q / q := by
    positivity
  have hfrac_le : ((L % q : ℕ) : ℝ) * rootCount f q / q ≤ rootCount f q := by
    apply (div_le_iff₀ hq').mpr
    nlinarith [show (0 : ℝ) ≤ rootCount f q from Nat.cast_nonneg _]
  have hdiv : (q : ℝ) * ((L / q : ℕ) : ℝ) + ((L % q : ℕ) : ℝ) = L := by
    exact_mod_cast Nat.div_add_mod L q
  have hmain : (L : ℝ) * rootCount f q / q =
      ((L / q : ℕ) : ℝ) * rootCount f q +
        ((L % q : ℕ) : ℝ) * rootCount f q / q := by
    rw [← hdiv]
    field_simp
  rw [intervalCount_div_mod, Nat.cast_add, Nat.cast_mul, hmain]
  apply abs_le.mpr
  constructor <;> nlinarith [show (0 : ℝ) ≤
    intervalCount f q (a + L / q * q) (L % q) from Nat.cast_nonneg _]

/-- Endpoint version, valid even for an empty interval (`b < a`). -/
theorem count_Ico_sub_le (f : Polynomial ℤ) (q a b : ℕ) (hq : 0 < q) :
    |(((Ico a b).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) -
        ((b - a : ℕ) : ℝ) * rootCount f q / q| ≤ rootCount f q := by
  have hI : Ico a (a + (b - a)) = Ico a b := by
    ext n
    simp only [Finset.mem_Ico]
    omega
  simpa only [intervalCount, hI] using intervalCount_sub_le f q a (b - a) hq

/-- Closed-interval version, with its exact natural-number length. -/
theorem count_Icc_sub_le (f : Polynomial ℤ) (q a b : ℕ) (hq : 0 < q) :
    |(((Icc a b).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) -
        ((b + 1 - a : ℕ) : ℝ) * rootCount f q / q| ≤ rootCount f q := by
  simpa only [Finset.Ico_add_one_right_eq_Icc] using
    count_Ico_sub_le f q a (b + 1) hq

/-- The congruence-counting estimate on `1, ..., N`. No positivity of `f` is needed. -/
theorem count_Icc_one_sub_le (f : Polynomial ℤ) (q N : ℕ) (hq : 0 < q) :
    |(((Icc 1 N).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) -
        (N : ℝ) * rootCount f q / q| ≤ rootCount f q := by
  simpa only [Nat.add_sub_cancel] using count_Icc_sub_le f q 1 N hq

/-- Cumulative integer-polynomial root count. -/
noncomputable def rootSum (f : Polynomial ℤ) (D : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 D, (rootCount f q : ℝ)

/-- The harmonic sum of the integer-polynomial root counts. -/
noncomputable def harmonicRootSum (f : Polynomial ℤ) (D : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 D, (rootCount f q : ℝ) / q

/-- Small divisors of positive natural parts of the polynomial values, with an
independent input endpoint `N` and divisor cutoff `D`. -/
noncomputable def smallDivisorSum (f : Polynomial ℤ) (N D : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (DivisorReduction.smallCount (f.eval (n : ℤ)).toNat D : ℝ)

/-- The sum of the congruence counts; unlike `smallDivisorSum`, this also counts
congruences at nonpositive polynomial values. -/
noncomputable def congruenceSum (f : Polynomial ℤ) (N D : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 D,
    (((Icc 1 N).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ)

/-- A sign-independent bridge to the root-count helper in `DivisorReduction`. -/
theorem rootCount_eq_prefixRootCount_natAbs (f : Polynomial ℤ) (q : ℕ) :
    rootCount f q =
      DivisorReduction.prefixRootCount (fun n => (f.eval (n : ℤ)).natAbs) q := by
  simp only [rootCount, DivisorReduction.prefixRootCount, ← Int.natCast_dvd]

/-- The cumulative root sum likewise agrees with the helper applied to `natAbs`. -/
theorem rootSum_eq_rootSum_natAbs (f : Polynomial ℤ) (D : ℕ) :
    rootSum f D =
      DivisorReduction.rootSum (fun n => (f.eval (n : ℤ)).natAbs) D := by
  simp only [rootSum, DivisorReduction.rootSum, rootCount_eq_prefixRootCount_natAbs]

/-- Passing to `toNat` preserves divisibility only under a nonnegativity hypothesis. -/
theorem dvd_toNat_iff (z : ℤ) (q : ℕ) (hz : 0 ≤ z) :
    q ∣ z.toNat ↔ (q : ℤ) ∣ z := by
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hz]

/-- A bridge to the `toNat` root count when all representatives are nonnegative. -/
theorem rootCount_eq_prefixRootCount_toNat (f : Polynomial ℤ) (q : ℕ)
    (hf : ∀ n < q, 0 ≤ f.eval (n : ℤ)) :
    rootCount f q =
      DivisorReduction.prefixRootCount (fun n => (f.eval (n : ℤ)).toNat) q := by
  unfold rootCount DivisorReduction.prefixRootCount
  congr 1
  apply Finset.filter_congr
  intro n hn
  exact (dvd_toNat_iff _ q (hf n (Finset.mem_range.mp hn))).symm

/-- For a positive integer value, small divisors are exactly its congruences for
positive moduli up to the cutoff. -/
theorem smallCount_eq_congruenceCount_of_pos (z : ℤ) (D : ℕ) (hz : 0 < z) :
    DivisorReduction.smallCount z.toNat D =
      ((Icc 1 D).filter fun q : ℕ => (q : ℤ) ∣ z).card := by
  have hz' : z.toNat ≠ 0 := by omega
  unfold DivisorReduction.smallCount
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hq, hD⟩
    exact ⟨⟨Nat.pos_of_mem_divisors hq, hD⟩,
      (dvd_toNat_iff z q hz.le).mp (Nat.dvd_of_mem_divisors hq)⟩
  · rintro ⟨⟨_, hD⟩, hq⟩
    exact ⟨Nat.mem_divisors.mpr ⟨(dvd_toNat_iff z q hz.le).mpr hq, hz'⟩, hD⟩

/-- Exact interchange of the two congruence-counting sums on any finite input set. -/
theorem sum_congruenceCount_comm (f : Polynomial ℤ) (s : Finset ℕ) (D : ℕ) :
    (∑ n ∈ s, ((Icc 1 D).filter fun q : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card) =
      ∑ q ∈ Icc 1 D, (s.filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

/-- Exact small-divisor/congruence identity under positivity just on the input set. -/
theorem sum_smallCount_eq_sum_congruenceCount (f : Polynomial ℤ) (s : Finset ℕ) (D : ℕ)
    (hf : ∀ n ∈ s, 0 < f.eval (n : ℤ)) :
    (∑ n ∈ s, DivisorReduction.smallCount (f.eval (n : ℤ)).toNat D) =
      ∑ q ∈ Icc 1 D, (s.filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card := by
  rw [← sum_congruenceCount_comm]
  exact Finset.sum_congr rfl fun n hn =>
    smallCount_eq_congruenceCount_of_pos _ D (hf n hn)

/-- Real-cast form of the exact identity. -/
theorem smallDivisorSum_eq_congruenceSum (f : Polynomial ℤ) (N D : ℕ)
    (hf : ∀ n ∈ Icc 1 N, 0 < f.eval (n : ℤ)) :
    smallDivisorSum f N D = congruenceSum f N D := by
  unfold smallDivisorSum congruenceSum
  exact_mod_cast sum_smallCount_eq_sum_congruenceCount f (Icc 1 N) D hf

/-- Summing the uniform congruence error costs exactly the cumulative root count. -/
theorem congruenceSum_sub_le (f : Polynomial ℤ) (N D : ℕ) :
    |congruenceSum f N D - (N : ℝ) * harmonicRootSum f D| ≤ rootSum f D := by
  unfold congruenceSum harmonicRootSum rootSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  simpa only [mul_div_assoc] using
    count_Icc_one_sub_le f q N (Finset.mem_Icc.mp hq).1

/-- The requested small-divisor estimate, requiring positivity only up to `N`. -/
theorem smallDivisorSum_sub_le (f : Polynomial ℤ) (N D : ℕ)
    (hf : ∀ n ∈ Icc 1 N, 0 < f.eval (n : ℤ)) :
    |smallDivisorSum f N D - (N : ℝ) * harmonicRootSum f D| ≤ rootSum f D := by
  rw [smallDivisorSum_eq_congruenceSum f N D hf]
  exact congruenceSum_sub_le f N D

/-- Explicit-sum form under positivity at every positive input. -/
theorem sum_smallCount_sub_le (f : Polynomial ℤ)
    (hf : ∀ n : ℕ, 1 ≤ n → 0 < f.eval (n : ℤ)) (N D : ℕ) :
    |(∑ n ∈ Icc 1 N, (DivisorReduction.smallCount (f.eval (n : ℤ)).toNat D : ℝ)) -
        (N : ℝ) * ∑ q ∈ Icc 1 D, (rootCount f q : ℝ) / q| ≤
      ∑ q ∈ Icc 1 D, (rootCount f q : ℝ) :=
  smallDivisorSum_sub_le f N D (fun n hn => hf n (Finset.mem_Icc.mp hn).1)

/-- With `D = N`, the new two-parameter sum is the existing helper `smallSum`. -/
theorem smallDivisorSum_diagonal (f : Polynomial ℤ) (N : ℕ) :
    smallDivisorSum f N N =
      DivisorReduction.smallSum (fun n => (f.eval (n : ℤ)).toNat) N := rfl

/-- The finite bound in the notation of `DivisorReduction`. -/
theorem smallSum_sub_le (f : Polynomial ℤ)
    (hf : ∀ n : ℕ, 1 ≤ n → 0 < f.eval (n : ℤ)) (N : ℕ) :
    |DivisorReduction.smallSum (fun n => (f.eval (n : ℤ)).toNat) N -
        (N : ℝ) * harmonicRootSum f N| ≤ rootSum f N :=
  sum_smallCount_sub_le f hf N N

/-- The small-divisor estimate on any half-open natural-number interval. This
applies directly to a positive tail, with no assumptions on earlier values. -/
theorem sum_smallCount_Ico_sub_le (f : Polynomial ℤ) (a b D : ℕ)
    (hf : ∀ n ∈ Ico a b, 0 < f.eval (n : ℤ)) :
    |(∑ n ∈ Ico a b, (DivisorReduction.smallCount (f.eval (n : ℤ)).toNat D : ℝ)) -
        ((b - a : ℕ) : ℝ) * harmonicRootSum f D| ≤ rootSum f D := by
  have hs : (∑ n ∈ Ico a b,
      (DivisorReduction.smallCount (f.eval (n : ℤ)).toNat D : ℝ)) =
      ∑ q ∈ Icc 1 D,
        (((Ico a b).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) := by
    exact_mod_cast sum_smallCount_eq_sum_congruenceCount f (Ico a b) D hf
  rw [hs]
  unfold harmonicRootSum rootSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  simpa only [mul_div_assoc] using count_Ico_sub_le f q a b (Finset.mem_Icc.mp hq).1

/-- At a nonpositive value `toNat` has no divisors, so it can only lose congruences. -/
theorem smallCount_le_congruenceCount (z : ℤ) (D : ℕ) :
    DivisorReduction.smallCount z.toNat D ≤
      ((Icc 1 D).filter fun q : ℕ => (q : ℤ) ∣ z).card := by
  by_cases hz : 0 < z
  · rw [smallCount_eq_congruenceCount_of_pos z D hz]
  · have hz' : z.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hz)
    simp [hz', DivisorReduction.smallCount]

/-- Trivial cutoff bound, including the case `z = 0`. -/
theorem congruenceCount_le (z : ℤ) (D : ℕ) :
    ((Icc 1 D).filter fun q : ℕ => (q : ℤ) ∣ z).card ≤ D := by
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Interchanging the two finite sums in real-cast notation. -/
theorem congruenceSum_eq_sum_value_counts (f : Polynomial ℤ) (N D : ℕ) :
    congruenceSum f N D =
      ∑ n ∈ Icc 1 N,
        (((Icc 1 D).filter fun q : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) := by
  unfold congruenceSum
  exact_mod_cast (sum_congruenceCount_comm f (Icc 1 N) D).symm

/-- An explicit exceptional-prefix correction. It also covers zeros in the
prefix: a zero value contributes all `D` positive moduli to the congruence sum,
but contributes no divisors to `smallDivisorSum`. -/
theorem congruenceSum_sub_smallDivisorSum_bounds (f : Polynomial ℤ) (n₀ N D : ℕ)
    (hf : ∀ n : ℕ, n₀ ≤ n → 0 < f.eval (n : ℤ)) :
    0 ≤ congruenceSum f N D - smallDivisorSum f N D ∧
      congruenceSum f N D - smallDivisorSum f N D ≤ (n₀ : ℝ) * D := by
  have hdiff : congruenceSum f N D - smallDivisorSum f N D =
      ∑ n ∈ Icc 1 N,
        ((((Icc 1 D).filter fun q : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) -
          (DivisorReduction.smallCount (f.eval (n : ℤ)).toNat D : ℝ)) := by
    rw [congruenceSum_eq_sum_value_counts, smallDivisorSum, Finset.sum_sub_distrib]
  rw [hdiff]
  constructor
  · apply Finset.sum_nonneg
    intro n _
    apply sub_nonneg.mpr
    exact_mod_cast smallCount_le_congruenceCount (f.eval (n : ℤ)) D
  · let bad := (Icc 1 N).filter fun n => n < n₀
    have hbad : bad.card ≤ n₀ := by
      apply (Finset.card_le_card (show bad ⊆ range n₀ from ?_)).trans_eq
        (Finset.card_range n₀)
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    calc
      (∑ n ∈ Icc 1 N,
          ((((Icc 1 D).filter fun q : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) -
            (DivisorReduction.smallCount (f.eval (n : ℤ)).toNat D : ℝ))) ≤
          ∑ n ∈ Icc 1 N, if n < n₀ then (D : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : n < n₀
        · rw [if_pos hn]
          have hc : (((Icc 1 D).filter fun q : ℕ =>
              (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) ≤ D := by
            exact_mod_cast congruenceCount_le (f.eval (n : ℤ)) D
          have hs : (0 : ℝ) ≤ DivisorReduction.smallCount (f.eval (n : ℤ)).toNat D := by
            positivity
          linarith
        · rw [if_neg hn, smallCount_eq_congruenceCount_of_pos _ D (hf n (by omega))]
          simp
      _ = (bad.card : ℝ) * D := by
        rw [← Finset.sum_filter]
        simp only [bad, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n₀ : ℝ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hbad) (Nat.cast_nonneg D)

/-- Finite small-divisor estimate for a polynomial positive from `n₀` onward.
The correction is explicit and is `O(N)` on the diagonal `D = N`. -/
theorem smallDivisorSum_sub_le_of_pos_from (f : Polynomial ℤ) (n₀ N D : ℕ)
    (hf : ∀ n : ℕ, n₀ ≤ n → 0 < f.eval (n : ℤ)) :
    |smallDivisorSum f N D - (N : ℝ) * harmonicRootSum f D| ≤
      rootSum f D + (n₀ : ℝ) * D := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (congruenceSum_sub_le f N D)
  obtain ⟨h0, hbound⟩ := congruenceSum_sub_smallDivisorSum_bounds f n₀ N D hf
  have hcorr : (0 : ℝ) ≤ (n₀ : ℝ) * D := by positivity
  apply abs_le.mpr
  constructor <;> linarith

/-- Diagonal form of the exceptional-prefix estimate for the existing `smallSum`. -/
theorem smallSum_sub_le_of_pos_from (f : Polynomial ℤ) (n₀ : ℕ)
    (hf : ∀ n : ℕ, n₀ ≤ n → 0 < f.eval (n : ℤ)) (N : ℕ) :
    |DivisorReduction.smallSum (fun n => (f.eval (n : ℤ)).toNat) N -
        (N : ℝ) * harmonicRootSum f N| ≤ rootSum f N + (n₀ : ℝ) * N :=
  smallDivisorSum_sub_le_of_pos_from f n₀ N N hf

/-- An explicit `O(N)` hypothesis on the *integer* root sum makes the counting
error negligible. Eventual positivity is enough, including arbitrary negative
or zero values in the exceptional prefix. -/
theorem smallSum_error_tendsto_zero (f : Polynomial ℤ) (K : ℝ)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ))
    (hroot : ∀ᶠ N : ℕ in atTop, rootSum f N ≤ K * N) :
    Tendsto (fun N : ℕ =>
      (DivisorReduction.smallSum (fun n => (f.eval (n : ℤ)).toNat) N -
          (N : ℝ) * harmonicRootSum f N) / ((N : ℝ) * Real.log N))
      atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hpos
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun N : ℕ => (K + n₀) / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero_norm' _ hup
  filter_upwards [hroot, eventually_ge_atTop (2 : ℕ)] with N hr hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hden : (0 : ℝ) ≤ (N : ℝ) * Real.log N := (mul_pos hNpos hlogpos).le
  have hnum : |DivisorReduction.smallSum (fun n => (f.eval (n : ℤ)).toNat) N -
        (N : ℝ) * harmonicRootSum f N| ≤ (K + n₀) * N := by
    calc
      _ ≤ rootSum f N + (n₀ : ℝ) * N := smallSum_sub_le_of_pos_from f n₀ hn₀ N
      _ ≤ K * N + (n₀ : ℝ) * N := by linarith
      _ = (K + n₀) * N := by ring
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hden]
  calc
    _ ≤ ((K + n₀) * N) / ((N : ℝ) * Real.log N) :=
      div_le_div_of_nonneg_right hnum hden
    _ = (K + n₀) / Real.log N := by field_simp

/-- Equivalently, the normalized small-divisor sum differs from the normalized
harmonic root sum by a quantity tending to zero. -/
theorem smallSum_normalized_sub_tendsto_zero (f : Polynomial ℤ) (K : ℝ)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ))
    (hroot : ∀ᶠ N : ℕ in atTop, rootSum f N ≤ K * N) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.smallSum (fun n => (f.eval (n : ℤ)).toNat) N /
          ((N : ℝ) * Real.log N) - harmonicRootSum f N / Real.log N)
      atTop (𝓝 0) := by
  apply (smallSum_error_tendsto_zero f K hpos hroot).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  field_simp

/-- Conditional normalized small-divisor asymptotic. Both number-theoretic
root-sum hypotheses are explicit assumptions; this is not an assertion of them
or of the full divisor asymptotic in Erdős 975. -/
theorem smallSum_tendsto_of_root_sums (f : Polynomial ℤ) (K κ : ℝ)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ))
    (hroot : ∀ᶠ N : ℕ in atTop, rootSum f N ≤ K * N)
    (hharmonic : Tendsto (fun N : ℕ => harmonicRootSum f N / Real.log N)
      atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.smallSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log N)) atTop (𝓝 κ) := by
  have h := (smallSum_normalized_sub_tendsto_zero f K hpos hroot).add hharmonic
  simpa only [sub_add_cancel, zero_add] using h

/-- Under the linear root-sum bound, convergence of the two normalized sums is
equivalent, even when the polynomial is only eventually positive. -/
theorem smallSum_limit_iff_harmonicRootSum (f : Polynomial ℤ) (K κ : ℝ)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ))
    (hroot : ∀ᶠ N : ℕ in atTop, rootSum f N ≤ K * N) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.smallSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log N)) atTop (𝓝 κ) ↔
      Tendsto (fun N : ℕ => harmonicRootSum f N / Real.log N) atTop (𝓝 κ) := by
  constructor
  · intro h
    have hd := h.sub (smallSum_normalized_sub_tendsto_zero f K hpos hroot)
    simpa only [sub_sub_cancel, sub_zero] using hd
  · exact smallSum_tendsto_of_root_sums f K κ hpos hroot

end Erdos975.PolynomialCongruences
