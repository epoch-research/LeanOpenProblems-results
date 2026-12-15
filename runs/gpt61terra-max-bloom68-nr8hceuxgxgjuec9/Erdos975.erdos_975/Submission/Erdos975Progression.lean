import Submission.Erdos975Periodic

/-!
# Divisor sums in primitive arithmetic progressions

Elementary single-divisor decomposition and residue-class counting. This file
builds on the periodic harmonic estimate; it does not assume a divisor-sum
asymptotic in progressions.  In a primitive residue class the proof obtains
the explicit estimate `|(progressionSum) - (N/a) * H_coprime| ≤ 2N` and
therefore the actual value-cutoff limit `φ(a)/a²`.
-/

open Filter Real Polynomial Finset Asymptotics Function
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975Progression

open Erdos975Periodic

/-- Divisor sum in a fixed residue class up to the natural cutoff. -/
noncomputable def progressionSum (a b N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, if (n : ZMod a) = (b : ZMod a) then ((σ 0) n : ℝ) else 0

/-- Every divisor count is the count of its ordered positive factor pairs. -/
theorem sigma_as_pairs (m : ℕ) :
    ((σ 0) m : ℝ) = ∑ _de ∈ m.divisorsAntidiagonal, (1 : ℝ) := by
  rw [Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℝ))]
  simp [ArithmeticFunction.sigma_zero_apply]

/-- Divisor switching for an arbitrary condition on the product. The outer
sum runs all the way to `N`; the resulting total counting error is `O(N)`,
which is small enough after division by `N log N`. -/
theorem sum_sigma_filter_eq_pairs (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    (∑ m ∈ Ioc 0 N, if P m then ((σ 0) m : ℝ) else 0) =
      ∑ d ∈ Ioc 0 N, ∑ e ∈ Ioc 0 (N / d), if P (d * e) then (1 : ℝ) else 0 := by
  classical
  trans ∑ de ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter (fun de ↦ de.1 * de.2 ≤ N),
    if P (de.1 * de.2) then (1 : ℝ) else 0
  · trans ∑ m ∈ Ioc 0 N, ∑ de ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter
        (fun de ↦ de.1 * de.2 = m), if P m then (1 : ℝ) else 0
    · apply Finset.sum_congr rfl
      intro m hm
      have hm0 : m ≠ 0 := (Finset.mem_Ioc.mp hm).1.ne'
      have hmN : m ≤ N := (Finset.mem_Ioc.mp hm).2
      rw [← Nat.divisorsAntidiagonal_eq_prod_filter_of_le hm0 hmN]
      by_cases hP : P m <;> simp [hP, sigma_as_pairs]
    · simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro de hde
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_Ioc, Finset.mem_product] at hde ⊢
      have hpos : 0 < de.1 * de.2 := Nat.mul_pos hde.1.1 hde.2.1
      simp [hpos]
  · rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
    rw [← Finset.sum_filter]
    have hset : (Ioc 0 N).filter (fun e ↦ d * e ≤ N) = Ioc 0 (N / d) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨he0, heN⟩, hmul⟩
        exact ⟨he0, (Nat.le_div_iff_mul_le hd0).2 (by simpa [mul_comm] using hmul)⟩
      · rintro ⟨he0, hediv⟩
        have heN := hediv.trans (Nat.div_le_self N d)
        have hmul := (Nat.le_div_iff_mul_le hd0).1 hediv
        exact ⟨⟨he0, heN⟩, by simpa [mul_comm] using hmul⟩
    rw [hset]

/-- For a fixed first factor, the product-congruence predicate is periodic. -/
theorem product_residue_periodic (a b d : ℕ) :
    Function.Periodic (fun e : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) a := by
  intro e
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- One period contains one solution if the first factor is coprime to the
modulus, and no solutions otherwise, provided the target residue is a unit. -/
theorem product_residue_period_card (a b d : ℕ) (ha : 0 < a) (hb : a.Coprime b) :
    ((Ioc 0 a).filter (fun e : ℕ ↦
      (d : ZMod a) * (e : ZMod a) = (b : ZMod a))).card =
        if a.Coprime d then 1 else 0 := by
  classical
  let : NeZero a := ⟨ha.ne'⟩
  let P : ℕ → Prop := fun e ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)
  have hp : Function.Periodic P a := product_residue_periodic a b d
  have hcard : ((Ioc 0 a).filter P).card = ((range a).filter P).card := by
    have hset : Ioc 0 a = Ico 1 (1 + a) := by
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hset, Nat.filter_Ico_card_eq_of_periodic 1 a P hp,
      Nat.count_eq_card_filter_range]
  change ((Ioc 0 a).filter P).card = _
  rw [hcard]
  by_cases hd : a.Coprime d
  · rw [if_pos hd]
    let u : (ZMod a)ˣ := ZMod.unitOfCoprime d hd.symm
    let r : ZMod a := (↑u⁻¹ : ZMod a) * (b : ZMod a)
    have hequiv (e : ℕ) : P e ↔ (e : ZMod a) = r := by
      have hu : (↑u : ZMod a) = d := ZMod.coe_unitOfCoprime d hd.symm
      change (d : ZMod a) * (e : ZMod a) = b ↔ _
      rw [← hu]
      constructor
      · intro h
        calc
          (e : ZMod a) = (↑u⁻¹ : ZMod a) * ((↑u : ZMod a) * (e : ZMod a)) := by
            simp [← mul_assoc]
          _ = r := by rw [h]
      · intro h
        rw [h]
        dsimp [r]
        simp [← mul_assoc]
    have hsingle : (range a).filter P = {r.val} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨he, heP⟩
        have hval := congrArg ZMod.val ((hequiv e).mp heP)
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt he] using hval
      · intro he
        subst e
        exact ⟨ZMod.val_lt r, (hequiv r.val).mpr (ZMod.natCast_zmod_val r)⟩
    rw [hsingle]
    simp
  · rw [if_neg hd]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro e he h
    have hbu : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).2 hb.symm
    have hdu : IsUnit (d : ZMod a) := isUnit_of_mul_isUnit_left (h ▸ hbu)
    exact hd ((ZMod.isUnit_iff_coprime d a).1 hdu).symm


/-- A single first-factor contribution has a uniform absolute error at most
`2`; the bound is independent of the factor and of the cutoff. -/
theorem factor_count_bounds (a b N d : ℕ) (ha : 0 < a) (hb : a.Coprime b)
    (hd0 : 0 < d) :
    (if a.Coprime d then ((N : ℝ) / a) * (d : ℝ)⁻¹ else 0) - 2 ≤
      count (fun e : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) (N / d) ∧
    count (fun e : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) (N / d) ≤
      (if a.Coprime d then ((N : ℝ) / a) * (d : ℝ)⁻¹ else 0) + 2 := by
  classical
  let P : ℕ → Prop := fun e ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)
  have hp : Function.Periodic P a := product_residue_periodic a b d
  have hperiod := product_residue_period_card a b d ha hb
  have hc := count_error_bounds P a (N / d) ha hp
  change (((Ioc 0 a).filter P).card : ℝ) * (((N / d : ℕ) : ℝ) / a - 1) ≤
      count P (N / d) ∧
    count P (N / d) ≤ (((Ioc 0 a).filter P).card : ℝ) *
      (((N / d : ℕ) : ℝ) / a + 1) at hc
  rw [hperiod] at hc
  by_cases hd : a.Coprime d
  · simp only [if_pos hd, Nat.cast_one, one_mul] at hc
    rw [if_pos hd]
    have haR : 0 < (a : ℝ) := by exact_mod_cast ha
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hfloor : ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    have hfloorL : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      simpa only [hfloor] using (Nat.floor_le (div_nonneg (Nat.cast_nonneg N) hdR.le))
    have hfloorU : (N : ℝ) / d ≤ ((N / d : ℕ) : ℝ) + 1 := by
      exact le_of_lt (by simpa only [hfloor] using (Nat.lt_floor_add_one ((N : ℝ) / d)))
    have hqL := div_le_div_of_nonneg_right hfloorL haR.le
    have hqU := div_le_div_of_nonneg_right hfloorU haR.le
    have hinv : (1 : ℝ) / a ≤ 1 := div_le_self (by norm_num) ha1
    have hmain : (N : ℝ) / d / a = ((N : ℝ) / a) * (d : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv]
      ring
    rw [hmain] at hqL hqU
    rw [add_div] at hqU
    constructor <;> linarith
  · simp only [if_neg hd, Nat.cast_zero, zero_mul] at hc
    rw [if_neg hd]
    constructor <;> linarith

/-- The primitive progression divisor sum has the predicted harmonic main
term, with an explicit two-sided linear error. -/
theorem progression_harmonic_bounds (a b N : ℕ) (ha : 0 < a) (hb : a.Coprime b) :
    ((N : ℝ) / a) * reciprocalSum (Nat.Coprime a) N - 2 * N ≤ progressionSum a b N ∧
    progressionSum a b N ≤ ((N : ℝ) / a) * reciprocalSum (Nat.Coprime a) N + 2 * N := by
  classical
  let F : ℕ → ℝ := fun d ↦
    count (fun e : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) (N / d)
  let G : ℕ → ℝ := fun d ↦
    if a.Coprime d then ((N : ℝ) / a) * (d : ℝ)⁻¹ else 0
  have hsum : progressionSum a b N = ∑ d ∈ Ioc 0 N, F d := by
    unfold progressionSum
    rw [sum_sigma_filter_eq_pairs]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [F, count, Nat.cast_mul]
  have hmain : (∑ d ∈ Ioc 0 N, G d) =
      ((N : ℝ) / a) * reciprocalSum (Nat.Coprime a) N := by
    unfold G Erdos975Periodic.reciprocalSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    split_ifs <;> simp
  have hl : (∑ d ∈ Ioc 0 N, (G d - 2)) ≤ ∑ d ∈ Ioc 0 N, F d := by
    apply Finset.sum_le_sum
    intro d hd
    exact (factor_count_bounds a b N d ha hb (Finset.mem_Ioc.mp hd).1).1
  have hu : (∑ d ∈ Ioc 0 N, F d) ≤ ∑ d ∈ Ioc 0 N, (G d + 2) := by
    apply Finset.sum_le_sum
    intro d hd
    exact (factor_count_bounds a b N d ha hb (Finset.mem_Ioc.mp hd).1).2
  rw [Finset.sum_sub_distrib, hmain] at hl
  rw [Finset.sum_add_distrib, hmain] at hu
  have hconst : (∑ _d ∈ Ioc 0 N, (2 : ℝ)) = 2 * N := by
    simp [Nat.card_Ioc, mul_comm]
  rw [hconst] at hl hu
  rw [hsum]
  exact ⟨hl, hu⟩


/-- Actual divisor-sum limit in each primitive arithmetic progression. Here
`x` bounds the values in the progression, not its index, so the coefficient
is `φ(a)/a²`. -/
theorem progression_tendsto (a b : ℕ) (ha : 0 < a) (hb : a.Coprime b) :
    Tendsto (fun x : ℝ ↦ progressionSum a b ⌊x⌋₊ / (x * log x)) atTop
      (𝓝 ((a.totient : ℝ) / (a : ℝ) ^ 2)) := by
  have hfloor : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  have hh := coprime_harmonic_tendsto a ha
  have hmain : Tendsto (fun x : ℝ ↦
      ((⌊x⌋₊ : ℝ) / x) * (reciprocalSum (Nat.Coprime a) ⌊x⌋₊ / log x) / a)
      atTop (𝓝 ((a.totient : ℝ) / (a : ℝ) ^ 2)) := by
    have h := (hfloor.mul hh).div_const (a : ℝ)
    have hlim : 1 * ((a.totient : ℝ) / a) / a =
        (a.totient : ℝ) / (a : ℝ) ^ 2 := by
      simp only [one_mul, pow_two, div_eq_mul_inv]
      ring
    rw [hlim] at h
    exact h
  have herr : Tendsto (fun x : ℝ ↦ 2 * ((⌊x⌋₊ : ℝ) / x) / log x) atTop (𝓝 0) :=
    (hfloor.const_mul 2).div_atTop Real.tendsto_log_atTop
  have hl := hmain.sub herr
  have hu := hmain.add herr
  simp only [sub_zero] at hl
  simp only [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlog : 0 < log x := Real.log_pos (by linarith)
    have hbnd := progression_harmonic_bounds a b ⌊x⌋₊ ha hb
    have hden : 0 ≤ x * log x := (mul_pos hx0 hlog).le
    have heqmain : (((⌊x⌋₊ : ℝ) / a) * reciprocalSum (Nat.Coprime a) ⌊x⌋₊) /
        (x * log x) = ((⌊x⌋₊ : ℝ) / x) *
          (reciprocalSum (Nat.Coprime a) ⌊x⌋₊ / log x) / a := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have heqerr : (2 * (⌊x⌋₊ : ℝ)) / (x * log x) =
        2 * ((⌊x⌋₊ : ℝ) / x) / log x := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    first
    | have h := div_le_div_of_nonneg_right hbnd.1 hden
      simpa only [sub_div, heqmain, heqerr] using h
    | have h := div_le_div_of_nonneg_right hbnd.2 hden
      simpa only [add_div, heqmain, heqerr] using h

#print axioms sum_sigma_filter_eq_pairs
#print axioms product_residue_period_card
#print axioms progression_harmonic_bounds
#print axioms progression_tendsto

end Erdos975Progression
