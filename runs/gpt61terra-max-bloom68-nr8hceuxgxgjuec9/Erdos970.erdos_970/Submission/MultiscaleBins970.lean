import Submission.MultiscaleSieve970

/-!
# Logarithmic prime bins for the multiscale sieve

The bins `(2^(2^j), 2^(2^(j+1))]` each have uniformly bounded reciprocal
prime mass by Mertens.  An extra bin contains 2, and one tail bin contains
all primes beyond the last cutoff.
-/

open Finset
open scoped BigOperators
open Erdos970Subexp Erdos970Mertens Erdos970Quasi

namespace Erdos970Multiscale

/-- Dyadic exponent for `k+2`. -/
def baseLog (k : ℕ) : ℕ := Nat.log 2 (k+2) + 1

/-- Number of double-exponential prime intervals. -/
def binDepth (k : ℕ) : ℕ := Nat.log 2 (baseLog k) + 1

/-- The bin number of a prime greater than 2, before capping the tail. -/
def binIndex (p : ℕ) : ℕ := Nat.log 2 (primeLevel p)

/-- The doubly exponential cutoff between two prime bins. -/
def binCutoff (j : ℕ) : ℕ := 2^(2^j)

lemma baseLog_pos (k : ℕ) : 0 < baseLog k := by simp [baseLog]
lemma binDepth_pos (k : ℕ) : 0 < binDepth k := by simp [binDepth]
lemma binCutoff_ge_two (j : ℕ) : 2 ≤ binCutoff j := by
  unfold binCutoff
  have h : 1 ≤ 2^j := Nat.two_pow_pos j
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h

lemma binCutoff_monotone : Monotone binCutoff := by
  intro i j hij
  unfold binCutoff
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hij)

lemma binCutoff_succ (j : ℕ) : binCutoff (j+1) = (binCutoff j)^2 := by
  unfold binCutoff
  rw [pow_succ, pow_mul]

lemma binIndex_bounds {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    binCutoff (binIndex p) < p ∧ p ≤ binCutoff (binIndex p + 1) := by
  let ℓ := primeLevel p
  let j := binIndex p
  have hℓpos : 0 < ℓ := by
    have hh : (2 : ℕ)^1 ≤ p-1 := by norm_num; omega
    have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hh
    change 1 ≤ ℓ at h
    omega
  have hlo : (2 : ℕ)^j ≤ ℓ := by
    change (2 : ℕ)^(Nat.log 2 ℓ) ≤ ℓ
    exact Nat.pow_log_le_self 2 (ne_of_gt hℓpos)
  have hhi : ℓ < (2 : ℕ)^(j+1) := by
    simpa [j, binIndex, ℓ] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ℓ)
  have hpbound := primeLevel_bounds hp
  change (2 : ℕ)^ℓ < p ∧ p ≤ (2 : ℕ)^(ℓ+1) at hpbound
  constructor
  · calc
      binCutoff (binIndex p) = 2^(2^j) := rfl
      _ ≤ 2^ℓ := Nat.pow_le_pow_right (by decide) hlo
      _ < p := hpbound.1
  · calc
      p ≤ 2^(ℓ+1) := hpbound.2
      _ ≤ 2^(2^(j+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = binCutoff (binIndex p+1) := rfl

/-- Every prime belongs to exactly one of the `m+2` blocks.  Labels
`1,...,m` are the doubly exponential intervals; label `m+1` is the tail. -/
def blockLabel (m p : ℕ) : Fin (m+2) :=
  ⟨if p ≤ 2 then 0 else min (m+1) (binIndex p+1), by
    by_cases h : p ≤ 2
    · simp [h]
    · simp only [h, ↓reduceIte]
      have := Nat.min_le_left (m+1) (binIndex p+1)
      omega⟩

def primeBlock (m : ℕ) (P : Finset ℕ) (i : Fin (m+2)) : Finset ℕ :=
  P.filter (fun p ↦ blockLabel m p = i)

lemma primeBlock_prime (m : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ i p, p ∈ primeBlock m P i → p.Prime := by
  intro i p hp
  exact hP p (Finset.mem_filter.mp hp).1

lemma primeBlock_disjoint (m : ℕ) (P : Finset ℕ) :
    Pairwise (fun i j : Fin (m+2) ↦ Disjoint (primeBlock m P i) (primeBlock m P j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  exact hij (hi'.symm.trans hj')

lemma primeBlock_cover (m : ℕ) (P : Finset ℕ) :
    P ⊆ Finset.univ.biUnion (primeBlock m P) := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨blockLabel m p, Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨hp, rfl⟩⟩

/-- An intermediate block lies in its stated doubly exponential interval. -/
lemma primeBlock_middle_bounds (m : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (i : Fin (m+2)) (hi0 : 0 < i.val) (him : i.val ≤ m)
    (p : ℕ) (hp : p ∈ primeBlock m P i) :
    binCutoff (i.val-1) < p ∧ p ≤ binCutoff i.val := by
  have hp' := Finset.mem_filter.mp hp
  have hpprime := hP p hp'.1
  have hlab := congrArg Fin.val hp'.2
  have hp2 : 2 < p := by
    by_contra hh
    have hle : p ≤ 2 := by omega
    simp [blockLabel, hle] at hlab
    omega
  have hlabel : min (m+1) (binIndex p+1) = i.val := by
    simpa [blockLabel, Nat.not_le_of_gt hp2] using hlab
  have hidx : binIndex p + 1 = i.val := by
    have hlt : i.val < m+1 := by omega
    omega
  have hh := binIndex_bounds hpprime hp2
  have hi : binIndex p = i.val-1 := by omega
  have hsucc : i.val - 1 + 1 = i.val := by omega
  simpa only [hi, hsucc] using hh

/-- The small block contains no prime other than 2. -/
lemma primeBlock_zero_le_two (m : ℕ) (P : Finset ℕ)
    (i : Fin (m+2)) (hi : i.val = 0) (p : ℕ) (hp : p ∈ primeBlock m P i) :
    p ≤ 2 := by
  have hlab := congrArg Fin.val (Finset.mem_filter.mp hp).2
  by_contra hh
  have hp2 : 2 < p := by omega
  simp [blockLabel, Nat.not_le_of_gt hp2, hi] at hlab

/-- The last block consists only of primes above the terminal cutoff. -/
lemma primeBlock_tail_lower (m : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (i : Fin (m+2)) (hi : i.val = m+1) (p : ℕ) (hp : p ∈ primeBlock m P i) :
    binCutoff m < p := by
  have hp' := Finset.mem_filter.mp hp
  have hpprime := hP p hp'.1
  have hlab := congrArg Fin.val hp'.2
  have hp2 : 2 < p := by
    by_contra hh
    have hle : p ≤ 2 := by omega
    simp [blockLabel, hle, hi] at hlab
  have hlabel : min (m+1) (binIndex p+1) = m+1 := by
    simpa [blockLabel, Nat.not_le_of_gt hp2, hi] using hlab
  have hm : m ≤ binIndex p := by omega
  exact (binCutoff_monotone hm).trans_lt (binIndex_bounds hpprime hp2).1

/-- Every non-tail block has all its primes below its upper cutoff. -/
lemma primeBlock_regular_upper (m : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (i : Fin (m+2)) (hi : i.val ≤ m) (p : ℕ) (hp : p ∈ primeBlock m P i) :
    p ≤ binCutoff i.val := by
  by_cases hzero : i.val = 0
  · have hh := primeBlock_zero_le_two m P i hzero p hp
    simpa [hzero, binCutoff] using hh
  · exact (primeBlock_middle_bounds m P hP i (by omega) hi p hp).2

/-- The terminal cutoff exceeds `k+2`. -/
lemma binDepth_cutoff_gt (k : ℕ) : k+2 < binCutoff (binDepth k) := by
  have h1 : k+2 < 2^(baseLog k) := by
    simpa [baseLog] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+2)
  have h2 : baseLog k < 2^(binDepth k) := by
    simpa [binDepth] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (baseLog k)
  have h3 : (2 : ℕ)^(baseLog k) ≤ 2^(2^(binDepth k)) :=
    Nat.pow_le_pow_right (by decide) h2.le
  exact h1.trans_le h3

/-- Bounded-error Mertens makes the reciprocal mass of each double
exponential bin uniformly bounded. -/
theorem mass_in_doubly_exponential_bin (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      |(∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹) -
          (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)))| ≤
        D / Real.log (a : ℝ))
    (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (j : ℕ)
    (hlo : ∀ p ∈ R, binCutoff j < p)
    (hhi : ∀ p ∈ R, p ≤ binCutoff (j+1)) :
    reciprocalMass R ≤ Real.log 2 + D / Real.log 2 := by
  classical
  let a := binCutoff j
  let b := binCutoff (j+1)
  have ha : 2 ≤ a := binCutoff_ge_two j
  have hab : a ≤ b := binCutoff_monotone (Nat.le_succ j)
  have hsub : R ⊆ (Ioc a b).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo p hp, hhi p hp⟩, hR p hp⟩
  have hsum : reciprocalMass R ≤ ∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹ := by
    unfold reciprocalMass
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p hp hn; positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hloga : Real.log 2 ≤ Real.log (a : ℝ) := Real.log_le_log (by norm_num) haR
  have hlogapos : 0 < Real.log (a : ℝ) := lt_of_lt_of_le hlog2 hloga
  have hb : b = a^2 := binCutoff_succ j
  have hlogb : Real.log (b : ℝ) = 2 * Real.log (a : ℝ) := by
    rw [hb, Nat.cast_pow, Real.log_pow]
    norm_num
  have hdiff : Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) = Real.log 2 := by
    rw [hlogb, Real.log_mul (by norm_num) (ne_of_gt hlogapos)]
    ring
  have hfrac : D / Real.log (a : ℝ) ≤ D / Real.log 2 :=
    div_le_div_of_nonneg_left hD0 hlog2 hloga
  have hmertens := (abs_le.mp (hD a b ha hab)).2
  rw [hdiff] at hmertens
  linarith

/-- A bounded number of primes above the indicated cutoff has reciprocal
mass at most one. -/
lemma mass_large_primes_le_one (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime)
    (k b : ℕ) (hcard : R.card ≤ k) (hb : k+2 ≤ b)
    (hlo : ∀ p ∈ R, b < p) : reciprocalMass R ≤ 1 := by
  have hbR : (0 : ℝ) < (k : ℝ)+2 := by positivity
  have hpoint (p : ℕ) (hp : p ∈ R) : (p : ℝ)⁻¹ ≤ ((k : ℝ)+2)⁻¹ := by
    have hpR : (0 : ℝ) < p := by exact_mod_cast (hR p hp).pos
    have hle : (k : ℝ)+2 ≤ p := by exact_mod_cast (show k+2 ≤ p by have := hlo p hp; omega)
    exact (inv_le_inv₀ hpR hbR).mpr hle
  have hsum := Finset.sum_le_card_nsmul R (fun p : ℕ ↦ (p : ℝ)⁻¹)
    (((k : ℝ)+2)⁻¹) hpoint
  simp only [nsmul_eq_mul] at hsum
  have hcardR : (R.card : ℝ) ≤ k := by exact_mod_cast hcard
  have hm := mul_le_mul_of_nonneg_right hcardR (show (0 : ℝ) ≤ ((k : ℝ)+2)⁻¹ by positivity)
  have hfrac : (k : ℝ) / ((k : ℝ)+2) ≤ 1 := (div_le_one hbR).mpr (by linarith)
  unfold reciprocalMass
  simp only [div_eq_mul_inv] at hfrac
  linarith

/-- A single existential constant controls the positive weighted Euler product
of every bin, uniformly in `k` and in the chosen prime set. -/
theorem primeBlock_weighted_uniform :
    ∃ E : ℕ, 0 < E ∧ ∀ k : ℕ, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → P.card ≤ k →
      ∀ i : Fin (binDepth k + 2), weightedProduct (primeBlock (binDepth k) P i) ≤ (E : ℝ) := by
  classical
  obtain ⟨D, hDpos, hD⟩ := prime_reciprocal_mertens
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 2 + Real.log 2 + D / Real.log 2
  have hC : (1 : ℝ) ≤ C := by
    have hd : 0 ≤ D / Real.log 2 := by positivity
    dsimp [C]
    linarith
  obtain ⟨E, hE⟩ := exists_nat_gt (Real.exp (2*C))
  have hEposR : (0 : ℝ) < E := (Real.exp_pos _).trans hE
  have hEpos : 0 < E := by exact_mod_cast hEposR
  refine ⟨E, hEpos, ?_⟩
  intro k P hP hcard i
  let m := binDepth k
  let R := primeBlock m P i
  have hR : ∀ p ∈ R, p.Prime := primeBlock_prime m P hP i
  have hRcard : R.card ≤ k := (Finset.card_filter_le P _).trans hcard
  have hmass : reciprocalMass R ≤ C := by
    by_cases hzero : i.val = 0
    · have hsub : R ⊆ ({2} : Finset ℕ) := by
        intro p hp
        have hle := primeBlock_zero_le_two m P i hzero p hp
        have hge := (hR p hp).two_le
        have heq : p = 2 := by omega
        simp [heq]
      have hh : reciprocalMass R ≤ 1 := by
        unfold reciprocalMass
        calc
          _ ≤ ∑ p ∈ ({2} : Finset ℕ), (p : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p hp hn; positivity)
          _ ≤ 1 := by norm_num
      linarith
    · by_cases htail : i.val = m+1
      · have hh : reciprocalMass R ≤ 1 := mass_large_primes_le_one R hR k (binCutoff m)
          hRcard (by have := binDepth_cutoff_gt k; dsimp [m] at *; omega)
          (fun p hp ↦ primeBlock_tail_lower m P hP i htail p hp)
        linarith
      · have hi0 : 0 < i.val := by omega
        have him : i.val ≤ m := by have := i.isLt; omega
        let j := i.val - 1
        have hji : j + 1 = i.val := by dsimp [j]; omega
        have hh : reciprocalMass R ≤ Real.log 2 + D / Real.log 2 :=
          mass_in_doubly_exponential_bin D hDpos.le hD R hR j
            (fun p hp ↦ (primeBlock_middle_bounds m P hP i hi0 him p hp).1)
            (fun p hp ↦ by
              rw [hji]
              exact (primeBlock_middle_bounds m P hP i hi0 him p hp).2)
        dsimp [C]
        linarith
  calc
    weightedProduct R ≤ Real.exp (2 * reciprocalMass R) := weightedProduct_le_exp R
    _ ≤ Real.exp (2*C) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ E := hE.le

/-- An exponent majorizing the number of primes in each block. -/
def blockExponent (k : ℕ) (i : Fin (binDepth k + 2)) : ℕ :=
  if i.val = binDepth k + 1 then baseLog k else 2^i.val + 1

lemma primeBlock_card_succ_le (k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hcard : P.card ≤ k)
    (i : Fin (binDepth k + 2)) :
    (primeBlock (binDepth k) P i).card + 1 ≤ 2^(blockExponent k i) := by
  let m := binDepth k
  let n := baseLog k
  let R := primeBlock m P i
  have hR : ∀ p ∈ R, p.Prime := primeBlock_prime m P hP i
  by_cases htail : i.val = m+1
  · have hRc : R.card ≤ k := (Finset.card_filter_le P _).trans hcard
    have hk : k+2 < 2^n := by
      simpa [n, baseLog] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+2)
    have he : blockExponent k i = n := by simp [blockExponent, m, n, htail]
    rw [he]
    change R.card + 1 ≤ 2^n
    omega
  · have hi : i.val ≤ m := by have := i.isLt; omega
    have hsub : R ⊆ Icc 1 (binCutoff i.val) := by
      intro p hp
      have hlo := (hR p hp).one_le
      have hhi := primeBlock_regular_upper m P hP i hi p hp
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    have hRc : R.card ≤ binCutoff i.val := by
      have hh := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hh
      omega
    have hbpos : 0 < binCutoff i.val := by have := binCutoff_ge_two i.val; omega
    have he : blockExponent k i = 2^i.val+1 := by simp [blockExponent, m, htail]
    rw [he, pow_succ]
    change R.card + 1 ≤ binCutoff i.val * 2
    nlinarith

lemma sum_range_two_pow_le (m : ℕ) :
    (∑ j ∈ range m, (2 : ℕ)^j) ≤ 2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith

lemma binDepth_pow_le (k : ℕ) : 2^(binDepth k) ≤ 2 * baseLog k := by
  unfold binDepth
  rw [pow_succ]
  have h := Nat.pow_log_le_self 2 (ne_of_gt (baseLog_pos k))
  nlinarith

lemma binDepth_add_two_le (k : ℕ) : binDepth k + 2 ≤ 4 * baseLog k := by
  have h := Nat.log_le_self 2 (baseLog k)
  have hn := baseLog_pos k
  unfold binDepth
  omega

lemma blockExponent_sum_le (k : ℕ) :
    (∑ i : Fin (binDepth k + 2), blockExponent k i) ≤ 7 * baseLog k := by
  let m := binDepth k
  let n := baseLog k
  have hn : 0 < n := baseLog_pos k
  have hm : 2^m ≤ 2*n := binDepth_pow_le k
  have hm' : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have hsum : (∑ i : Fin (m+2), blockExponent k i) =
      (∑ j ∈ range (m+1), ((2 : ℕ)^j + 1)) + n := by
    change (∑ i : Fin (m+2), (fun j : ℕ ↦ if j = m+1 then n else 2^j+1) i.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j = m+1 then n else 2^j+1) (m+2)]
    rw [show m+2 = (m+1)+1 by omega, Finset.sum_range_succ]
    simp only
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjne : j ≠ m+1 := by have := Finset.mem_range.mp hj; omega
    simp [hjne]
  rw [hsum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hgeom := sum_range_two_pow_le (m+1)
  rw [pow_succ] at hgeom
  nlinarith

/-- The product of the block cardinality bounds has only linear logarithmic
cost, despite having `O(log log k)` blocks. -/
lemma block_card_product_le (k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hcard : P.card ≤ k) :
    (∏ i : Fin (binDepth k + 2), ((primeBlock (binDepth k) P i).card + 1)) ≤
      2^(7 * baseLog k) := by
  calc
    _ ≤ ∏ i : Fin (binDepth k + 2), (2 : ℕ)^(blockExponent k i) := by
      apply Finset.prod_le_prod (by intro i hi; omega)
      intro i hi
      exact primeBlock_card_succ_le k P hP hcard i
    _ = 2^(∑ i : Fin (binDepth k + 2), blockExponent k i) :=
      Finset.prod_pow_eq_pow_sum Finset.univ (blockExponent k) 2
    _ ≤ 2^(7 * baseLog k) := Nat.pow_le_pow_right (by decide) (blockExponent_sum_le k)

/-- Across all logarithmic bins, retaining subsets of order at most `r` costs
at most `2^(11 * log₂(k+2) * r)` possible tuples. -/
theorem primeBlock_choices_le (k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hcard : P.card ≤ k) (r : ℕ) :
    (Fintype.piFinset (blockChoices (primeBlock (binDepth k) P) r)).card ≤
      2^(11 * baseLog k * r) := by
  let m := binDepth k
  let n := baseLog k
  let R : Fin (m+2) → Finset ℕ := primeBlock m P
  let M : ℕ := ∏ i, ((R i).card + 1)
  have hM : M ≤ 2^(7*n) := block_card_product_le k P hP hcard
  have hm : m+2 ≤ 4*n := binDepth_add_two_le k
  have hr : r+1 ≤ 2^r := Nat.lt_two_pow_self
  have hchoice : (Fintype.piFinset (blockChoices R r)).card ≤ (r+1)^(m+2) * M^r := by
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ i, ((r+1) * (((R i).card + 1)^r)) := by
        apply Finset.prod_le_prod (by intro i hi; omega)
        intro i hi
        exact smallSubsets_card_le (R i) r (R i).card le_rfl
      _ = (r+1)^(m+2) * M^r := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.prod_pow]
  calc
    (Fintype.piFinset (blockChoices (primeBlock (binDepth k) P) r)).card =
        (Fintype.piFinset (blockChoices R r)).card := rfl
    _ ≤ (r+1)^(m+2) * M^r := hchoice
    _ ≤ (2^r)^(m+2) * (2^(7*n))^r := by
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hr _) (Nat.pow_le_pow_left hM _)
    _ = 2^((m+2+7*n)*r) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ 2^(11*n*r) := Nat.pow_le_pow_right (by decide) (by nlinarith)

end Erdos970Multiscale
