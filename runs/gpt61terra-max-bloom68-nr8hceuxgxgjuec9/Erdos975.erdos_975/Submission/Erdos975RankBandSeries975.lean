import Mathlib

/-!
# The final rank–band series

For `k = ⌊r*t/b⌋` the term `D^r * (A/k)^k` is dominated, uniformly for
`r,t ≥ 1`, by a product of two geometric sequences.  This includes `k = 0`:
Lean's convention gives `(A/0)^0 = 1`.  The (deliberately generous) explicit
constant is

`L * exp (A*L)`, where `L = (4 * max D 1)^b`.

The parameter `b > 0` is arbitrary; `b = 100` is the denominator occurring
in the Erdős–Tao–Elsholtz pigeonhole step.  No number-theoretic hypothesis
is used in this file.
-/

open Finset
open scoped BigOperators

namespace Erdos975RankBandSeries975

/-- The analytic term for a rank and a band, with integer floor. -/
noncomputable def rankBandTerm (A D : ℝ) (b r t : ℕ) : ℝ :=
  D ^ r * (A / (((r * t) / b : ℕ) : ℝ)) ^ ((r * t) / b)

/-- If `r*t < b`, the floor is zero and the normalized factor is exactly
one (even when `A = 0`). -/
lemma rankBandTerm_of_floor_zero (A D : ℝ) (b r t : ℕ) (h : r * t < b) :
    rankBandTerm A D b r t = D ^ r := by
  simp [rankBandTerm, Nat.div_eq_of_lt h]

/-- A fully explicit geometric-majorant constant. -/
noncomputable def rankBandConstant (A D : ℝ) (b : ℕ) : ℝ :=
  let L : ℝ := (4 * max D 1) ^ b
  L * Real.exp (A * L)

/-- An exponential dominates every normalized power, uniformly even at
`k = 0`.  This is the elementary substitute for Stirling's formula. -/
theorem normalized_power_le_exp (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L) (k : ℕ) :
    L ^ k * (A / (k : ℝ)) ^ k ≤ Real.exp (A * L) := by
  by_cases hk : k = 0
  · subst k
    simpa using Real.one_le_exp (mul_nonneg hA hL)
  · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hz : 0 ≤ L * (A / (k : ℝ)) := by positivity
    have hle : L * (A / (k : ℝ)) ≤ Real.exp (L * (A / (k : ℝ))) := by
      linarith [Real.add_one_le_exp (L * (A / (k : ℝ)))]
    calc
      L ^ k * (A / (k : ℝ)) ^ k = (L * (A / (k : ℝ))) ^ k := (mul_pow _ _ _).symm
      _ ≤ Real.exp (L * (A / (k : ℝ))) ^ k := pow_le_pow_left₀ hz hle k
      _ = Real.exp ((k : ℝ) * (L * (A / (k : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (A * L) := by congr 1; field_simp

/-- `r+t ≤ 2rt` for positive natural ranks and bands. -/
lemma add_le_twice_mul (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    r + t ≤ 2 * (r * t) := by
  nlinarith [Nat.mul_le_mul_left r ht, Nat.mul_le_mul_right t hr]

/-- The floor loss costs at most one factor `L`. -/
lemma floor_pow_bound (b r t : ℕ) (hb : 0 < b) (x : ℝ) (hx : 1 ≤ x) :
    x ^ (r * t) ≤ (x ^ b) ^ ((r * t) / b) * x ^ b := by
  have hquot : r * t < ((r * t) / b + 1) * b :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  have hpow := pow_le_pow_right₀ hx (Nat.le_of_lt hquot)
  calc
    x ^ (r * t) ≤ x ^ (((r * t) / b + 1) * b) := hpow
    _ = (x ^ b) ^ ((r * t) / b) * x ^ b := by
      rw [mul_comm, pow_mul, pow_succ]

/-- The requested double-index term is bounded by a product of geometric
sequences, with an explicit constant and no exceptional `k = 0` case. -/
theorem rankBandTerm_le_geometric (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (b r t : ℕ) (hb : 0 < b) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    rankBandTerm A D b r t ≤
      rankBandConstant A D b * ((1 / 2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ t) := by
  let d : ℝ := max D 1
  let L : ℝ := (4 * d) ^ b
  let k : ℕ := (r * t) / b
  have hd : 1 ≤ d := le_max_right _ _
  have hD' : D ≤ d := le_max_left _ _
  have hd0 : 0 ≤ d := by linarith
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hDpow : D ^ r ≤ d ^ (r * t) := by
    calc
      D ^ r ≤ d ^ r := pow_le_pow_left₀ hD hD' r
      _ ≤ d ^ (r * t) := pow_le_pow_right₀ hd (by nlinarith)
  have h2pow : (2 : ℝ) ^ r * (2 : ℝ) ^ t ≤ (4 : ℝ) ^ (r * t) := by
    calc
      (2 : ℝ) ^ r * (2 : ℝ) ^ t = (2 : ℝ) ^ (r + t) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (2 * (r * t)) :=
        pow_le_pow_right₀ (by norm_num) (add_le_twice_mul r t hr ht)
      _ = (4 : ℝ) ^ (r * t) := by rw [pow_mul]; norm_num
  have hproduct : D ^ r * (2 : ℝ) ^ r * (2 : ℝ) ^ t ≤ L ^ k * L := by
    calc
      D ^ r * (2 : ℝ) ^ r * (2 : ℝ) ^ t = D ^ r * ((2 : ℝ) ^ r * (2 : ℝ) ^ t) := by ring
      _ ≤ d ^ (r * t) * (4 : ℝ) ^ (r * t) :=
        mul_le_mul hDpow h2pow (by positivity) (by positivity)
      _ = (4 * d) ^ (r * t) := by rw [mul_pow]; ring
      _ ≤ ((4 * d) ^ b) ^ ((r * t) / b) * (4 * d) ^ b :=
        floor_pow_bound b r t hb (4 * d) (by linarith)
      _ = L ^ k * L := rfl
  have hnormalized : L ^ k * (A / (k : ℝ)) ^ k ≤ Real.exp (A * L) :=
    normalized_power_le_exp A L hA hL0 k
  have hmain : (D ^ r * (A / (k : ℝ)) ^ k) * ((2 : ℝ) ^ r * (2 : ℝ) ^ t) ≤
      L * Real.exp (A * L) := by
    calc
      _ = (D ^ r * (2 : ℝ) ^ r * (2 : ℝ) ^ t) * (A / (k : ℝ)) ^ k := by ring
      _ ≤ (L ^ k * L) * (A / (k : ℝ)) ^ k := by
        apply mul_le_mul_of_nonneg_right hproduct
        positivity
      _ = L * (L ^ k * (A / (k : ℝ)) ^ k) := by ring
      _ ≤ L * Real.exp (A * L) := mul_le_mul_of_nonneg_left hnormalized hL0
  have hden : 0 < (2 : ℝ) ^ r * (2 : ℝ) ^ t := by positivity
  change D ^ r * (A / (k : ℝ)) ^ k ≤ L * Real.exp (A * L) * (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ t
  calc
    _ ≤ L * Real.exp (A * L) / ((2 : ℝ) ^ r * (2 : ℝ) ^ t) :=
      (le_div_iff₀ hden).mpr hmain
    _ = _ := by simp only [div_pow, one_pow]; ring

/-- Geometric tail starting at `n`, as an honest summable series. -/
lemma geometric_tail_summable (n : ℕ) :
    Summable (fun i : ℕ ↦ ((1 / 2 : ℝ) ^ (i + n))) := by
  simpa only [pow_add] using summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ n)

lemma geometric_tail_tsum (n : ℕ) :
    (∑' i : ℕ, ((1 / 2 : ℝ) ^ (i + n))) = 2 * ((1 / 2 : ℝ) ^ n) := by
  simp_rw [pow_add]
  rw [summable_geometric_two.tsum_mul_right, tsum_geometric_two]

/-- The majorant is summable on ranks `r ≥ 2` and bands `t ≥ 1`. -/
lemma geometric_majorant_summable (H : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      H * (((1 / 2 : ℝ) ^ (p.1 + 2)) * ((1 / 2 : ℝ) ^ (p.2 + 1)))) := by
  have hg : Summable (fun p : ℕ × ℕ ↦
      ((1 / 2 : ℝ) ^ (p.1 + 2)) * ((1 / 2 : ℝ) ^ (p.2 + 1))) :=
    (geometric_tail_summable 2).mul_of_nonneg (geometric_tail_summable 1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  exact hg.mul_left H

/-- The two geometric tails have product `1/2`. -/
lemma geometric_majorant_tsum (H : ℝ) :
    (∑' p : ℕ × ℕ,
      H * (((1 / 2 : ℝ) ^ (p.1 + 2)) * ((1 / 2 : ℝ) ^ (p.2 + 1)))) = H / 2 := by
  have hg : Summable (fun p : ℕ × ℕ ↦
      ((1 / 2 : ℝ) ^ (p.1 + 2)) * ((1 / 2 : ℝ) ^ (p.2 + 1))) :=
    (geometric_tail_summable 2).mul_of_nonneg (geometric_tail_summable 1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  rw [hg.tsum_mul_left, ← (geometric_tail_summable 2).tsum_mul_tsum
    (geometric_tail_summable 1) hg, geometric_tail_tsum, geometric_tail_tsum]
  norm_num; ring

/-- Absolute convergence of the rank/band series (ranks are shifted by two,
indices by one).  In fact `A` and `D` may be arbitrary signed reals. -/
theorem rankBandTerm_summable (A D : ℝ) (b : ℕ) (hb : 0 < b) :
    Summable (fun p : ℕ × ℕ ↦ rankBandTerm A D b (p.1 + 2) (p.2 + 1)) := by
  have hdom (p : ℕ × ℕ) :
      ‖rankBandTerm A D b (p.1 + 2) (p.2 + 1)‖ ≤
        rankBandConstant |A| |D| b *
          (((1 / 2 : ℝ) ^ (p.1 + 2)) * ((1 / 2 : ℝ) ^ (p.2 + 1))) := by
    have h := rankBandTerm_le_geometric |A| |D| (abs_nonneg A) (abs_nonneg D) b
      (p.1 + 2) (p.2 + 1) hb (by omega) (by omega)
    have heq : ‖rankBandTerm A D b (p.1 + 2) (p.2 + 1)‖ =
        rankBandTerm |A| |D| b (p.1 + 2) (p.2 + 1) := by
      simp [rankBandTerm, Real.norm_eq_abs]
    rw [heq]
    simpa only [mul_assoc] using h
  exact (geometric_majorant_summable (rankBandConstant |A| |D| b)).of_norm_bounded hdom

/-- Explicit bound for the absolutely convergent double series. -/
theorem rankBandTerm_abs_tsum_le (A D : ℝ) (b : ℕ) (hb : 0 < b) :
    (∑' p : ℕ × ℕ, |rankBandTerm A D b (p.1 + 2) (p.2 + 1)|) ≤
      rankBandConstant |A| |D| b / 2 := by
  have habs : Summable (fun p : ℕ × ℕ ↦ |rankBandTerm A D b (p.1 + 2) (p.2 + 1)|) := by
    simpa only [Real.norm_eq_abs] using (rankBandTerm_summable A D b hb).norm
  have hmaj := geometric_majorant_summable (rankBandConstant |A| |D| b)
  calc
    _ ≤ ∑' p : ℕ × ℕ, rankBandConstant |A| |D| b *
        (((1 / 2 : ℝ) ^ (p.1 + 2)) * ((1 / 2 : ℝ) ^ (p.2 + 1))) := by
      apply Summable.tsum_le_tsum _ habs hmaj
      intro p
      have h := rankBandTerm_le_geometric |A| |D| (abs_nonneg A) (abs_nonneg D) b
        (p.1 + 2) (p.2 + 1) hb (by omega) (by omega)
      have heq : |rankBandTerm A D b (p.1 + 2) (p.2 + 1)| =
          rankBandTerm |A| |D| b (p.1 + 2) (p.2 + 1) := by
        simp [rankBandTerm, abs_mul, abs_pow, abs_div, abs_of_nonneg]
      rw [heq]
      simpa only [mul_assoc] using h
    _ = _ := geometric_majorant_tsum _

/-- Every finite subcollection of the rank/band series obeys the same
explicit bound.  The indices need not form a rectangle. -/
theorem rankBandTerm_finset_abs_le (A D : ℝ) (b : ℕ) (hb : 0 < b)
    (P : Finset (ℕ × ℕ))
    (hr : ∀ p ∈ P, 2 ≤ p.1) (ht : ∀ p ∈ P, 1 ≤ p.2) :
    (∑ p ∈ P, |rankBandTerm A D b p.1 p.2|) ≤ rankBandConstant |A| |D| b / 2 := by
  classical
  let shift : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 - 2, p.2 - 1)
  have hinj : Set.InjOn shift (P : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp [shift] at h1 h2
    have hpr := hr p hp
    have hqr := hr q hq
    have hpt := ht p hp
    have hqt := ht q hq
    apply Prod.ext <;> omega
  have hsum : (∑ p ∈ P, |rankBandTerm A D b p.1 p.2|) =
      ∑ p ∈ P.image shift, |rankBandTerm A D b (p.1 + 2) (p.2 + 1)| := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [shift]
    rw [Nat.sub_add_cancel (hr p hp), Nat.sub_add_cancel (ht p hp)]
  have habs : Summable (fun p : ℕ × ℕ ↦ |rankBandTerm A D b (p.1 + 2) (p.2 + 1)|) := by
    simpa only [Real.norm_eq_abs] using (rankBandTerm_summable A D b hb).norm
  calc
    _ = ∑ p ∈ P.image shift, |rankBandTerm A D b (p.1 + 2) (p.2 + 1)| := hsum
    _ ≤ ∑' p : ℕ × ℕ, |rankBandTerm A D b (p.1 + 2) (p.2 + 1)| :=
      habs.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)
    _ ≤ _ := rankBandTerm_abs_tsum_le A D b hb

/-- The nonnegative, unshifted version used in sieve applications. -/
theorem rankBandTerm_finset_le (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (b : ℕ) (hb : 0 < b) (P : Finset (ℕ × ℕ))
    (hr : ∀ p ∈ P, 2 ≤ p.1) (ht : ∀ p ∈ P, 1 ≤ p.2) :
    (∑ p ∈ P, rankBandTerm A D b p.1 p.2) ≤ rankBandConstant A D b / 2 := by
  calc
    _ ≤ ∑ p ∈ P, |rankBandTerm A D b p.1 p.2| := by
      exact Finset.sum_le_sum (fun _ _ ↦ le_abs_self _)
    _ ≤ rankBandConstant |A| |D| b / 2 := rankBandTerm_finset_abs_le A D b hb P hr ht
    _ = _ := by rw [abs_of_nonneg hA, abs_of_nonneg hD]

/-- A finite nested sum with a possibly different band-index set at each
rank.  No uniform bound on the sizes of the sets is needed. -/
theorem rankBandTerm_nested_sum_le (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (b : ℕ) (hb : 0 < b) (R : Finset ℕ) (T : ℕ → Finset ℕ)
    (hr : ∀ r ∈ R, 2 ≤ r) (ht : ∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t) :
    (∑ r ∈ R, ∑ t ∈ T r, rankBandTerm A D b r t) ≤ rankBandConstant A D b / 2 := by
  classical
  let e := Equiv.sigmaEquivProd ℕ ℕ
  let P : Finset (ℕ × ℕ) := (R.sigma T).image e
  have hpR : ∀ p ∈ P, 2 ≤ p.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hr q.1 (Finset.mem_sigma.mp hq).1
  have hpT : ∀ p ∈ P, 1 ≤ p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ht q.1 (Finset.mem_sigma.mp hq).1 q.2 (Finset.mem_sigma.mp hq).2
  have hsum : (∑ p ∈ P, rankBandTerm A D b p.1 p.2) =
      ∑ r ∈ R, ∑ t ∈ T r, rankBandTerm A D b r t := by
    dsimp [P, e]
    rw [Finset.sum_image (Equiv.sigmaEquivProd ℕ ℕ).injective.injOn, Finset.sum_sigma]
    rfl
  rw [← hsum]
  exact rankBandTerm_finset_le A D hA hD b hb P hpR hpT

/-- Positivity of the explicit constant, with no sign assumptions on the
parameters. -/
lemma rankBandConstant_pos (A D : ℝ) (b : ℕ) : 0 < rankBandConstant A D b := by
  unfold rankBandConstant
  have hd : 0 < max D 1 := lt_of_lt_of_le (by norm_num) (le_max_right D 1)
  positivity

/-- Abstract analytic aggregation.  An arbitrary family of real masses with
individual band bounds is bounded by the same reference mass times the
explicit convergent-series constant.  The index sets may depend on the rank. -/
theorem weighted_nested_sums_le (A D M : ℝ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (b : ℕ) (hb : 0 < b) (R : Finset ℕ) (T : ℕ → Finset ℕ) (W : ℕ → ℕ → ℝ)
    (hr : ∀ r ∈ R, 2 ≤ r) (ht : ∀ r ∈ R, ∀ t ∈ T r, 1 ≤ t)
    (hband : ∀ r ∈ R, ∀ t ∈ T r,
      W r t ≤ (A / (((r * t) / b : ℕ) : ℝ)) ^ ((r * t) / b) * M) :
    (∑ r ∈ R, D ^ r * ∑ t ∈ T r, W r t) ≤ rankBandConstant A D b / 2 * M := by
  calc
    _ ≤ ∑ r ∈ R, D ^ r * ∑ t ∈ T r,
        ((A / (((r * t) / b : ℕ) : ℝ)) ^ ((r * t) / b) * M) := by
      apply Finset.sum_le_sum
      intro r hrR
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD r)
      apply Finset.sum_le_sum
      intro t htT
      exact hband r hrR t htT
    _ = (∑ r ∈ R, ∑ t ∈ T r, rankBandTerm A D b r t) * M := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hrR
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t htT
      unfold rankBandTerm
      ring
    _ ≤ rankBandConstant A D b / 2 * M :=
      mul_le_mul_of_nonneg_right (rankBandTerm_nested_sum_le A D hA hD b hb R T hr ht) hM

/-- The literal iterated double series in the source proof, with its explicit
bound.  Absolute convergence justifies the order of summation. -/
theorem rankBandTerm_double_tsum_le (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (b : ℕ) (hb : 0 < b) :
    (∑' i : ℕ, ∑' j : ℕ, rankBandTerm A D b (i + 2) (j + 1)) ≤
      rankBandConstant A D b / 2 := by
  have hn (p : ℕ × ℕ) : 0 ≤ rankBandTerm A D b (p.1 + 2) (p.2 + 1) := by
    unfold rankBandTerm
    positivity
  have heq : (∑' p : ℕ × ℕ, rankBandTerm A D b (p.1 + 2) (p.2 + 1)) =
      ∑' p : ℕ × ℕ, |rankBandTerm A D b (p.1 + 2) (p.2 + 1)| := by
    apply tsum_congr
    intro p
    exact (abs_of_nonneg (hn p)).symm
  rw [← (rankBandTerm_summable A D b hb).tsum_prod, heq]
  simpa only [abs_of_nonneg hA, abs_of_nonneg hD] using rankBandTerm_abs_tsum_le A D b hb

/-- The exact `⌊rt/100⌋` series with the band constant `4*C*e`.
This displays the numerical majorant without any existential constants. -/
theorem erdos_rank_band_double_series_le (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    (∑' i : ℕ, ∑' j : ℕ,
      D ^ (i + 2) *
        (4 * C * Real.exp 1 / ((((i + 2) * (j + 1)) / 100 : ℕ) : ℝ)) ^
          (((i + 2) * (j + 1)) / 100)) ≤
      ((4 * max D 1) ^ (100 : ℕ) *
        Real.exp ((4 * C * Real.exp 1) * (4 * max D 1) ^ (100 : ℕ))) / 2 := by
  simpa only [rankBandTerm, rankBandConstant] using
    rankBandTerm_double_tsum_le (4 * C * Real.exp 1) D (by positivity) hD 100 (by norm_num)

#print axioms rankBandTerm_of_floor_zero
#print axioms normalized_power_le_exp
#print axioms rankBandTerm_le_geometric
#print axioms rankBandTerm_summable
#print axioms rankBandTerm_abs_tsum_le
#print axioms rankBandTerm_finset_abs_le
#print axioms rankBandTerm_nested_sum_le
#print axioms weighted_nested_sums_le
#print axioms rankBandTerm_double_tsum_le
#print axioms erdos_rank_band_double_series_le

end Erdos975RankBandSeries975
