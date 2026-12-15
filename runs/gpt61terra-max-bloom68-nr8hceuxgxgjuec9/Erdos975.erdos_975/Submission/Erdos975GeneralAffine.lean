import Submission.Erdos975DegreeOne

/-!
# Affine polynomials without a primitivity assumption

The full-period number of solutions to `d*e ≡ b (mod a)` supplies the
leading constant even for nonprimitive residue classes.  The calculation
uses the periodic harmonic theorem with no restriction on the target residue.
For slope `a > 0` and integer intercept `b`, the limit is `R(a,b)/a`,
where `R(a,b)` counts ordered residue-class pairs whose product is `b`
modulo `a`; positive representatives in `1, …, a` are used.  The theorem
`degree_one_eventually_positive` therefore drops irreducibility entirely.
-/

open Filter Real Polynomial Finset Asymptotics Function
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975GeneralAffine

open Erdos975Periodic Erdos975Progression Erdos975DegreeOne

/-- The number of possible second-factor residues for a fixed first factor. -/
def residueRoots (a b d : ℕ) : ℕ :=
  ((Ioc 0 a).filter (fun e : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a))).card

/-- The number of pairs of positive representatives of residue classes whose
product is congruent to `b` modulo `a`. -/
def residuePairs (a b : ℕ) : ℕ :=
  ∑ e ∈ Ioc 0 a, ((Ioc 0 a).filter (fun d : ℕ ↦
    (d : ZMod a) * (e : ZMod a) = (b : ZMod a))).card

/-- Harmonic weight of the first-factor root multiplicity. -/
noncomputable def rootHarmonic (a b N : ℕ) : ℝ :=
  ∑ e ∈ Ioc 0 a, reciprocalSum
    (fun d : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) N

/-- A product-congruence condition is periodic in its first factor. -/
theorem first_factor_periodic (a b e : ℕ) :
    Function.Periodic (fun d : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) a := by
  intro d
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Root multiplicity is nonnegative and at most the modulus. -/
theorem residueRoots_le (a b d : ℕ) : residueRoots a b d ≤ a := by
  unfold residueRoots
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Exchange first and second residue factors. -/
theorem rootHarmonic_eq_sum (a b N : ℕ) :
    rootHarmonic a b N =
      ∑ d ∈ Ioc 0 N, (residueRoots a b d : ℝ) * (d : ℝ)⁻¹ := by
  classical
  unfold rootHarmonic Erdos975Periodic.reciprocalSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  unfold residueRoots
  rw [← Erdos975Periodic.sum_indicator]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  split_ifs <;> simp

/-- The harmonic mean of the root multiplicity has coefficient equal to the
number of admissible ordered residue pairs, divided by the modulus. -/
theorem rootHarmonic_tendsto (a b : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ rootHarmonic a b ⌊x⌋₊ / log x) atTop
      (𝓝 ((residuePairs a b : ℝ) / a)) := by
  classical
  have h : ∀ e ∈ Ioc 0 a, Tendsto (fun x : ℝ ↦
      reciprocalSum (fun d : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) ⌊x⌋₊ /
        log x) atTop
      (𝓝 (((((Ioc 0 a).filter (fun d : ℕ ↦
        (d : ZMod a) * (e : ZMod a) = (b : ZMod a))).card : ℝ)) / a)) := by
    intro e he
    exact reciprocalSum_tendsto _ a ha (first_factor_periodic a b e)
  have hs := tendsto_finsetSum (Ioc 0 a) h
  have hleft : (fun x : ℝ ↦ ∑ e ∈ Ioc 0 a,
      reciprocalSum (fun d : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) ⌊x⌋₊ /
        log x) = (fun x : ℝ ↦ rootHarmonic a b ⌊x⌋₊ / log x) := by
    funext x
    simp only [rootHarmonic, Finset.sum_div]
  have hright : (∑ e ∈ Ioc 0 a, (((Ioc 0 a).filter (fun d : ℕ ↦
      (d : ZMod a) * (e : ZMod a) = (b : ZMod a))).card : ℝ) / a) =
      (residuePairs a b : ℝ) / a := by
    unfold residuePairs
    simp only [Nat.cast_sum, Finset.sum_div]
  rw [hleft, hright] at hs
  exact hs

/-- A factor count has a uniform `2a` error even for non-primitive residues. -/
theorem general_factor_count_bounds (a b N d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    ((N : ℝ) / a) * (residueRoots a b d : ℝ) * (d : ℝ)⁻¹ - 2 * a ≤
      count (fun e : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) (N / d) ∧
    count (fun e : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) (N / d) ≤
      ((N : ℝ) / a) * (residueRoots a b d : ℝ) * (d : ℝ)⁻¹ + 2 * a := by
  classical
  let P : ℕ → Prop := fun e ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)
  let C : ℝ := residueRoots a b d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCa : C ≤ a := by dsimp [C]; exact_mod_cast residueRoots_le a b d
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hc := count_error_bounds P a (N / d) ha (product_residue_periodic a b d)
  change C * (((N / d : ℕ) : ℝ) / a - 1) ≤ count P (N / d) ∧
    count P (N / d) ≤ C * (((N / d : ℕ) : ℝ) / a + 1) at hc
  have hfloor : ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have hfloorL : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    simpa only [hfloor] using (Nat.floor_le (div_nonneg (Nat.cast_nonneg N) hdR.le))
  have hfloorU : (N : ℝ) / d ≤ ((N / d : ℕ) : ℝ) + 1 := by
    exact le_of_lt (by simpa only [hfloor] using (Nat.lt_floor_add_one ((N : ℝ) / d)))
  have hqL := div_le_div_of_nonneg_right hfloorL haR.le
  have hqU := div_le_div_of_nonneg_right hfloorU haR.le
  rw [add_div] at hqU
  have hinv : (1 : ℝ) / a ≤ 1 := div_le_self (by norm_num) ha1
  have hmL := mul_le_mul_of_nonneg_left hqL hC
  have hmU := mul_le_mul_of_nonneg_left hqU hC
  have hm1 := mul_le_mul_of_nonneg_left hinv hC
  have hmain : C * ((N : ℝ) / d / a) =
      ((N : ℝ) / a) * C * (d : ℝ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [hmain] at hmL hmU
  constructor <;> nlinarith


/-- Unconditional progression bounds, valid for all residue classes. -/
theorem general_progression_harmonic_bounds (a b N : ℕ) (ha : 0 < a) :
    ((N : ℝ) / a) * rootHarmonic a b N - (2 * a) * N ≤ progressionSum a b N ∧
    progressionSum a b N ≤ ((N : ℝ) / a) * rootHarmonic a b N + (2 * a) * N := by
  classical
  let F : ℕ → ℝ := fun d ↦
    count (fun e : ℕ ↦ (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) (N / d)
  let G : ℕ → ℝ := fun d ↦
    ((N : ℝ) / a) * (residueRoots a b d : ℝ) * (d : ℝ)⁻¹
  have hsum : progressionSum a b N = ∑ d ∈ Ioc 0 N, F d := by
    unfold progressionSum
    rw [sum_sigma_filter_eq_pairs]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [F, count, Nat.cast_mul]
  have hmain : (∑ d ∈ Ioc 0 N, G d) = ((N : ℝ) / a) * rootHarmonic a b N := by
    unfold G
    rw [rootHarmonic_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hl : (∑ d ∈ Ioc 0 N, (G d - 2 * a)) ≤ ∑ d ∈ Ioc 0 N, F d := by
    apply Finset.sum_le_sum
    intro d hd
    exact (general_factor_count_bounds a b N d ha (Finset.mem_Ioc.mp hd).1).1
  have hu : (∑ d ∈ Ioc 0 N, F d) ≤ ∑ d ∈ Ioc 0 N, (G d + 2 * a) := by
    apply Finset.sum_le_sum
    intro d hd
    exact (general_factor_count_bounds a b N d ha (Finset.mem_Ioc.mp hd).1).2
  rw [Finset.sum_sub_distrib, hmain] at hl
  rw [Finset.sum_add_distrib, hmain] at hu
  have hconst : (∑ _d ∈ Ioc 0 N, (2 * (a : ℝ))) = (2 * a) * N := by
    simp [Nat.card_Ioc, mul_comm]
  rw [hconst] at hl hu
  rw [hsum]
  exact ⟨hl, hu⟩

/-- Every residue class, primitive or not, has an actual divisor-sum limit;
the value-cutoff coefficient counts its ordered residue-factor pairs. -/
theorem general_progression_tendsto (a b : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ progressionSum a b ⌊x⌋₊ / (x * log x)) atTop
      (𝓝 ((residuePairs a b : ℝ) / (a : ℝ) ^ 2)) := by
  have hfloor : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  have hh := rootHarmonic_tendsto a b ha
  have hmain : Tendsto (fun x : ℝ ↦
      ((⌊x⌋₊ : ℝ) / x) * (rootHarmonic a b ⌊x⌋₊ / log x) / a)
      atTop (𝓝 ((residuePairs a b : ℝ) / (a : ℝ) ^ 2)) := by
    have h := (hfloor.mul hh).div_const (a : ℝ)
    have hlim : 1 * ((residuePairs a b : ℝ) / a) / a =
        (residuePairs a b : ℝ) / (a : ℝ) ^ 2 := by
      simp only [one_mul, pow_two, div_eq_mul_inv]
      ring
    rw [hlim] at h
    exact h
  have herr : Tendsto (fun x : ℝ ↦ (2 * (a : ℝ)) * ((⌊x⌋₊ : ℝ) / x) / log x)
      atTop (𝓝 0) := (hfloor.const_mul (2 * (a : ℝ))).div_atTop Real.tendsto_log_atTop
  have hl := hmain.sub herr
  have hu := hmain.add herr
  simp only [sub_zero] at hl
  simp only [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlog : 0 < log x := Real.log_pos (by linarith)
    have hbnd := general_progression_harmonic_bounds a b ⌊x⌋₊ ha
    have hden : 0 ≤ x * log x := (mul_pos hx0 hlog).le
    have heqmain : (((⌊x⌋₊ : ℝ) / a) * rootHarmonic a b ⌊x⌋₊) /
        (x * log x) = ((⌊x⌋₊ : ℝ) / x) *
          (rootHarmonic a b ⌊x⌋₊ / log x) / a := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have heqerr : ((2 * (a : ℝ)) * (⌊x⌋₊ : ℝ)) / (x * log x) =
        (2 * (a : ℝ)) * ((⌊x⌋₊ : ℝ) / x) / log x := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    first
    | have h := div_le_div_of_nonneg_right hbnd.1 hden
      simpa only [sub_div, heqmain, heqerr] using h
    | have h := div_le_div_of_nonneg_right hbnd.2 hden
      simpa only [add_div, heqmain, heqerr] using h


/-- Every residue has at least the ordered factorization `1 · b`; hence the
leading coefficient remains positive even for nonprimitive residue classes. -/
theorem residuePairs_pos (a b : ℕ) (ha : 0 < a) : 0 < residuePairs a b := by
  classical
  let e : ℕ := if b % a = 0 then a else b % a
  have hepos : 0 < e := by
    dsimp [e]
    split_ifs with h
    · exact ha
    · exact Nat.pos_of_ne_zero h
  have hele : e ≤ a := by
    dsimp [e]
    split_ifs
    · exact le_rfl
    · exact (Nat.mod_lt b ha).le
  have hecast : (e : ZMod a) = (b : ZMod a) := by
    dsimp [e]
    split_ifs with h
    · rw [ZMod.natCast_self, ← ZMod.natCast_mod b a, h]
      simp
    · exact ZMod.natCast_mod b a
  have he : e ∈ Ioc 0 a := Finset.mem_Ioc.mpr ⟨hepos, hele⟩
  have hone : 1 ∈ (Ioc 0 a).filter (fun d : ℕ ↦
      (d : ZMod a) * (e : ZMod a) = (b : ZMod a)) := by
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, ha⟩, by simpa using hecast⟩
  unfold residuePairs
  apply Finset.sum_pos_iff.mpr
  exact ⟨e, he, Finset.card_pos.mpr ⟨1, hone⟩⟩


/-- Polynomial-index version of the arbitrary-residue progression limit. -/
theorem general_rescaled_progression_tendsto (a r : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ progressionSum a r ⌊(a : ℝ) * x + r⌋₊ /
      (x * log x)) atTop (𝓝 ((residuePairs a r : ℝ) / a)) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hatop : Tendsto (fun x : ℝ ↦ (a : ℝ) * x + r) atTop atTop :=
    (tendsto_id.const_mul_atTop haR).atTop_add tendsto_const_nhds
  have hp := (general_progression_tendsto a r ha).comp hatop
  have hden := affine_denominator_ratio (a : ℝ) (r : ℝ) haR
  have h := hp.mul hden
  have hlim : ((residuePairs a r : ℝ) / (a : ℝ) ^ 2) * a =
      (residuePairs a r : ℝ) / a := by field_simp
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hy : 1 < (a : ℝ) * x + r := by nlinarith
  have hy0 : 0 < (a : ℝ) * x + r := by linarith
  have hlog : 0 < log ((a : ℝ) * x + r) := Real.log_pos hy
  dsimp only [Function.comp_apply]
  field_simp [hy0.ne', hlog.ne']

/-- Arbitrary least nonnegative residue, with no coprimality hypothesis. -/
theorem general_canonical_tendsto (a r : ℕ) (ha : 0 < a) (hrlt : r < a) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (C (a : ℤ) * X + C (r : ℤ)) x /
      (x * log x)) atTop (𝓝 ((residuePairs a r : ℝ) / a)) := by
  apply (Erdos975Diagnostic.real_tendsto_iff_nat _ _).2
  have h := (general_rescaled_progression_tendsto a r ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have heq : (fun n : ℕ ↦ progressionSum a r ⌊(a : ℝ) * (n : ℝ) + r⌋₊ /
      ((n : ℝ) * log n)) =
    (fun n : ℕ ↦ Erdos975.Erdos975Sum (C (a : ℤ) * X + C (r : ℤ)) n /
      ((n : ℝ) * log n)) := by
    funext n
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.floor_natCast,
      ← canonical_sum_eq_progression a r n ha hrlt]
  exact heq ▸ h

/-- The residue-pair count depends only on the target residue class. -/
theorem residuePairs_mod (a b : ℕ) : residuePairs a (b % a) = residuePairs a b := by
  simp only [residuePairs, ZMod.natCast_mod]

/-- Every affine polynomial with positive natural slope and nonnegative
intercept, including reducible examples, has the indicated actual limit. -/
theorem general_natural_affine_tendsto (a b : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (C (a : ℤ) * X + C (b : ℤ)) x /
      (x * log x)) atTop (𝓝 ((residuePairs a b : ℝ) / a)) := by
  let r := b % a
  let q := b / a
  have hrlt : r < a := Nat.mod_lt b ha
  have hc := general_canonical_tendsto a r ha hrlt
  have h := (input_shift_tendsto_iff (C (a : ℤ) * X + C (r : ℤ)) q
    ((residuePairs a r : ℝ) / a)).mp hc
  have hcomp : (C (a : ℤ) * X + C (r : ℤ)).comp (X + C (q : ℤ)) =
      C (a : ℤ) * X + C (b : ℤ) := by
    apply Polynomial.funext
    intro z
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    have hrep : (a : ℤ) * q + r = b := by
      dsimp [q, r]
      exact_mod_cast Nat.div_add_mod b a
    nlinarith
  rw [hcomp] at h
  simpa only [r, residuePairs_mod] using h

/-- The residue-pair count with an arbitrary integer target. -/
def intResiduePairs (a : ℕ) (b : ℤ) : ℕ :=
  ∑ e ∈ Ioc 0 a, ((Ioc 0 a).filter (fun d : ℕ ↦
    (d : ZMod a) * (e : ZMod a) = (b : ZMod a))).card

/-- Nonnegative integer targets agree with the natural residue-pair count. -/
theorem intResiduePairs_natCast (a b : ℕ) :
    intResiduePairs a (b : ℤ) = residuePairs a b := by
  simp only [intResiduePairs, residuePairs, Int.cast_natCast]

/-- The pair count for an arbitrary integer target is always positive. -/
theorem intResiduePairs_pos (a : ℕ) (b : ℤ) (ha : 0 < a) :
    0 < intResiduePairs a b := by
  let : NeZero a := ⟨ha.ne'⟩
  let B := (b : ZMod a).val
  have hB : (B : ZMod a) = (b : ZMod a) := ZMod.natCast_zmod_val _
  have h := residuePairs_pos a B ha
  simpa only [residuePairs, intResiduePairs, hB] using h

/-- For every positive slope and every integer intercept, primitive or not,
the normalized divisor sum has an explicit positive limit. -/
theorem all_affine_tendsto (a : ℕ) (b : ℤ) (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (C (a : ℤ) * X + C b) x /
      (x * log x)) atTop (𝓝 ((intResiduePairs a b : ℝ) / a)) := by
  let k : ℕ := b.natAbs
  let b' : ℤ := b + (a : ℤ) * k
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hbabs : -(k : ℤ) ≤ b := by
    dsimp [k]
    simpa only [Int.natCast_natAbs] using neg_abs_le b
  have hb'0 : 0 ≤ b' := by
    dsimp [b']
    nlinarith
  let B : ℕ := b'.toNat
  have hB : (B : ℤ) = b' := Int.toNat_of_nonneg hb'0
  have hcast : (B : ZMod a) = (b : ZMod a) := by
    calc
      (B : ZMod a) = ((B : ℤ) : ZMod a) := by simp
      _ = ((b + (a : ℤ) * k : ℤ) : ZMod a) := by rw [hB]
      _ = (b : ZMod a) := by simp
  have hpairs : residuePairs a B = intResiduePairs a b := by
    simp only [residuePairs, intResiduePairs, hcast]
  have hcomp : (C (a : ℤ) * X + C b).comp (X + C (k : ℤ)) =
      C (a : ℤ) * X + C (B : ℤ) := by
    apply Polynomial.funext
    intro z
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    dsimp [b'] at hB
    nlinarith [hB]
  apply (input_shift_tendsto_iff (C (a : ℤ) * X + C b) k _).mpr
  rw [hcomp]
  simpa only [hpairs] using general_natural_affine_tendsto a B ha


/-- For a primitive progression the general residue-pair constant reduces to
Euler's totient. -/
theorem primitive_residuePairs_eq_totient (a : ℕ) (b : ℤ) (ha : 0 < a)
    (hb : IsCoprime (a : ℤ) b) : intResiduePairs a b = a.totient := by
  have h₁ := all_affine_tendsto a b ha
  have h₂ := affine_tendsto a b ha hb
  have hc := tendsto_nhds_unique h₁ h₂
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc' : (intResiduePairs a b : ℝ) = (a.totient : ℝ) := (div_left_inj' haR).mp hc
  exact_mod_cast hc'

/-- Every eventually positive degree-one integer polynomial has an explicit
limit, even if it is reducible or its coefficients have a common factor. -/
theorem all_degree_one_tendsto (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * log x)) atTop
      (𝓝 ((intResiduePairs f.leadingCoeff.natAbs (f.coeff 0) : ℝ) /
        f.leadingCoeff.natAbs)) := by
  have hcoeff := degree_one_slope_pos f hdeg hpos
  have hrepr := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  have hlead : f.leadingCoeff = f.coeff 1 := by
    simp only [Polynomial.leadingCoeff, hdeg]
  let a : ℕ := (f.coeff 1).natAbs
  have hacast : (a : ℤ) = f.coeff 1 := Int.natAbs_of_nonneg hcoeff.le
  have ha : 0 < a := by
    have h : (0 : ℤ) < a := by rw [hacast]; exact hcoeff
    exact_mod_cast h
  have h := all_affine_tendsto a (f.coeff 0) ha
  rw [hacast, ← hrepr] at h
  simpa only [hlead] using h

/-- Stronger than the requested degree-one specialization: irreducibility is
unnecessary for the existence of a strictly positive normalized limit. -/
theorem degree_one_eventually_positive (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x /
      (x * log x)) atTop (𝓝 c) := by
  have hslope := degree_one_slope_pos f hdeg hpos
  have hlead : f.leadingCoeff = f.coeff 1 := by
    simp only [Polynomial.leadingCoeff, hdeg]
  have ha : 0 < f.leadingCoeff.natAbs := by
    have hcast : (0 : ℤ) < (f.leadingCoeff.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (by rw [hlead]; exact hslope.le), hlead]
      exact hslope
    exact_mod_cast hcast
  refine ⟨(intResiduePairs f.leadingCoeff.natAbs (f.coeff 0) : ℝ) /
      f.leadingCoeff.natAbs, ?_, all_degree_one_tendsto f hdeg hpos⟩
  apply div_pos
  · exact_mod_cast (intResiduePairs_pos _ _ ha)
  · exact_mod_cast ha

/-- A reducible example: the average of `τ(2n)` has coefficient `3/2`. -/
theorem two_X_tendsto :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (2 * X : ℤ[X]) x /
      (x * log x)) atTop (𝓝 (3 / 2 : ℝ)) := by
  have ht : intResiduePairs 2 0 = 3 := by decide
  have h := all_affine_tendsto 2 0 (by norm_num)
  norm_num [ht] at h ⊢
  exact h

/-- The preceding example lies outside the original irreducibility hypothesis. -/
theorem two_X_not_irreducible : ¬ Irreducible (2 * X : ℤ[X]) := by
  intro h
  rcases h.isUnit_or_isUnit (a := (2 : ℤ[X])) (b := X) rfl with hu | hu
  · have hz : IsUnit (2 : ℤ) := Polynomial.isUnit_C.mp (by simpa using hu)
    norm_num [Int.isUnit_iff] at hz
  · exact Polynomial.not_isUnit_X hu

/-- A nonprimitive example with negative intercept: `6n-2` has coefficient `1`. -/
theorem six_X_sub_two_tendsto :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (6 * X - 2 : ℤ[X]) x /
      (x * log x)) atTop (𝓝 (1 : ℝ)) := by
  have ht : intResiduePairs 6 (-2) = 6 := by decide
  have h := all_affine_tendsto 6 (-2) (by norm_num)
  norm_num [ht, sub_eq_add_neg] at h ⊢
  exact h

#print axioms residuePairs_pos
#print axioms general_progression_tendsto
#print axioms all_affine_tendsto
#print axioms primitive_residuePairs_eq_totient
#print axioms all_degree_one_tendsto
#print axioms degree_one_eventually_positive
#print axioms two_X_tendsto
#print axioms two_X_not_irreducible
#print axioms six_X_sub_two_tendsto

end Erdos975GeneralAffine
