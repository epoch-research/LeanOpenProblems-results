import Submission.Erdos975Progression
import Submission.Erdos975Diagnostic
import Submission.Erdos975Translate

/-!
# The degree-one case of Erdős 975

Connect primitive arithmetic progressions to the polynomial sum from the
specification, including arbitrary integer constant terms.  The main theorem
`erdos_975_degree_one` proves exactly the specification's conclusion for
every degree-one input with all the stated hypotheses.  The preceding theorem
`degree_one_tendsto` identifies its constant as `φ(a)/a`, where `a` is the
positive leading coefficient.  No admitted assertion from the specification
is used.
-/

open Filter Real Polynomial Finset Asymptotics Function
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975DegreeOne

open Erdos975Progression

/-- Rescaling and translating the cutoff changes the normalized denominator
by the slope in the limit. -/
theorem affine_denominator_ratio (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ ((a * x + b) * log (a * x + b)) / (x * log x))
      atTop (𝓝 a) := by
  have hatop : Tendsto (fun x : ℝ ↦ a * x) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  have hshift : (fun x : ℝ ↦ a * x + b) ~[atTop] (fun x : ℝ ↦ a * x) := by
    apply Asymptotics.IsEquivalent.add_const_of_norm_tendsto_atTop
      (Asymptotics.IsEquivalent.refl (u := fun x : ℝ ↦ a * x))
    exact tendsto_norm_atTop_atTop.comp hatop
  have hlogshift := hshift.log hatop
  have hlogconst : (fun x : ℝ ↦ log a + log x) ~[atTop] (fun x : ℝ ↦ log x) := by
    apply Asymptotics.IsEquivalent.const_add_of_norm_tendsto_atTop
      (Asymptotics.IsEquivalent.refl (u := fun x : ℝ ↦ log x))
    exact tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop
  have hlogmul : (fun x : ℝ ↦ log (a * x)) ~[atTop]
      (fun x : ℝ ↦ log a + log x) := by
    apply Filter.EventuallyEq.isEquivalent
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    exact Real.log_mul ha.ne' hx
  have hlog : (fun x : ℝ ↦ log (a * x + b)) ~[atTop]
      (fun x : ℝ ↦ log x) := hlogshift.trans (hlogmul.trans hlogconst)
  have hden : (fun x : ℝ ↦ (a * x + b) * log (a * x + b)) ~[atTop]
      (fun x : ℝ ↦ a * (x * log x)) := by
    have h := hshift.mul hlog
    change (fun x : ℝ ↦ (a * x + b) * log (a * x + b)) ~[atTop]
      (fun x : ℝ ↦ (a * x) * log x) at h
    simpa only [mul_assoc] using h
  have hratio := hden.div (Asymptotics.IsEquivalent.refl (u := fun x : ℝ ↦ x * log x))
  have hbase : Tendsto (fun x : ℝ ↦ (a * (x * log x)) / (x * log x)) atTop (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hne : x * log x ≠ 0 := (mul_pos (by linarith) (Real.log_pos (by linarith))).ne'
    simp [hne]
  exact hratio.symm.tendsto_nhds hbase

/-- For a least nonnegative residue, the polynomially indexed sum is exactly
the value-cutoff progression sum, including the possible zero term. -/
theorem canonical_sum_eq_progression (a r N : ℕ) (ha : 0 < a) (hr : r < a) :
    Erdos975.Erdos975Sum (C (a : ℤ) * X + C (r : ℤ)) (N : ℝ) =
      progressionSum a r (a * N + r) := by
  classical
  let Y := a * N + r
  let P : ℕ → Prop := fun m ↦ (m : ZMod a) = (r : ZMod a)
  have hsum : Erdos975.Erdos975Sum (C (a : ℤ) * X + C (r : ℤ)) (N : ℝ) =
      ∑ n ∈ Iic N, ((σ 0) (a * n + r) : ℝ) := by
    simp only [Erdos975.Erdos975Sum, Nat.floor_natCast, eval_add, eval_mul, eval_C,
      eval_X, ← Int.natCast_mul, ← Int.natCast_add]
  have hbij : (∑ n ∈ Iic N, ((σ 0) (a * n + r) : ℝ)) =
      ∑ m ∈ (Iic Y).filter P, ((σ 0) m : ℝ) := by
    refine Finset.sum_bij (fun n _ ↦ a * n + r) ?_ ?_ ?_ ?_
    · intro n hn
      have hnN := Finset.mem_Iic.mp hn
      simp only [Finset.mem_filter, Finset.mem_Iic, P]
      constructor
      · dsimp [Y]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left a hnN) r
      · simp [Nat.cast_add, Nat.cast_mul]
    · intro n hn m hm heq
      exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel heq)
    · intro m hm
      have hmY : m ≤ Y := Finset.mem_Iic.mp (Finset.mem_filter.mp hm).1
      have hmP : P m := (Finset.mem_filter.mp hm).2
      have hmod : m % a = r := by
        have h := (ZMod.natCast_eq_natCast_iff' m r a).mp hmP
        simpa only [Nat.mod_eq_of_lt hr] using h
      have hrep : a * (m / a) + r = m := by
        simpa only [hmod] using Nat.div_add_mod m a
      have hle : m / a ≤ N := by
        apply Nat.le_of_mul_le_mul_left _ ha
        dsimp [Y] at hmY
        omega
      exact ⟨m / a, Finset.mem_Iic.mpr hle, hrep⟩
    · intro n hn
      rfl
  have hzero : (∑ m ∈ (Iic Y).filter P, ((σ 0) m : ℝ)) =
      progressionSum a r Y := by
    unfold progressionSum
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset (Finset.filter_subset_filter P Finset.Ioc_subset_Iic_self)
    intro m hm hm'
    have hm0 : m = 0 := by
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc, not_and] at *
      have hnpos : ¬ 0 < m := by
        intro hpos
        exact hm' ⟨hpos, hm.1⟩ hm.2
      omega
    subst m
    simp
  exact hsum.trans (hbij.trans hzero)


/-- Re-expressing the value cutoff `a*x+r` in terms of the index `x` yields
coefficient `φ(a)/a`. -/
theorem rescaled_progression_tendsto (a r : ℕ) (ha : 0 < a) (hr : a.Coprime r) :
    Tendsto (fun x : ℝ ↦ progressionSum a r ⌊(a : ℝ) * x + r⌋₊ /
      (x * log x)) atTop (𝓝 ((a.totient : ℝ) / a)) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hatop : Tendsto (fun x : ℝ ↦ (a : ℝ) * x + r) atTop atTop :=
    (tendsto_id.const_mul_atTop haR).atTop_add tendsto_const_nhds
  have hp := (progression_tendsto a r ha hr).comp hatop
  have hden := affine_denominator_ratio (a : ℝ) (r : ℝ) haR
  have h := hp.mul hden
  have hlim : ((a.totient : ℝ) / (a : ℝ) ^ 2) * a = (a.totient : ℝ) / a := by
    field_simp
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hy : 1 < (a : ℝ) * x + r := by nlinarith
  have hy0 : 0 < (a : ℝ) * x + r := by linarith
  have hlog : 0 < log ((a : ℝ) * x + r) := Real.log_pos hy
  have hne : ((a : ℝ) * x + r) * log ((a : ℝ) * x + r) ≠ 0 :=
    (mul_pos hy0 hlog).ne'
  dsimp only [Function.comp_apply]
  field_simp [hy0.ne', hlog.ne']

/-- The actual positive limit for primitive `aX+r` with `0 ≤ r < a`. -/
theorem canonical_tendsto (a r : ℕ) (ha : 0 < a) (hrlt : r < a)
    (hr : a.Coprime r) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (C (a : ℤ) * X + C (r : ℤ)) x /
      (x * log x)) atTop (𝓝 ((a.totient : ℝ) / a)) := by
  apply (Erdos975Diagnostic.real_tendsto_iff_nat _ _).2
  have h := (rescaled_progression_tendsto a r ha hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have heq : (fun n : ℕ ↦ progressionSum a r ⌊(a : ℝ) * (n : ℝ) + r⌋₊ /
      ((n : ℝ) * log n)) =
    (fun n : ℕ ↦ Erdos975.Erdos975Sum (C (a : ℤ) * X + C (r : ℤ)) n /
      ((n : ℝ) * log n)) := by
    funext n
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.floor_natCast,
      ← canonical_sum_eq_progression a r n ha hrlt]
  exact heq ▸ h


/-- A fixed shift in the real argument preserves any polynomial's normalized
limit when the denominator is not shifted. -/
theorem translated_argument_tendsto (f : ℤ[X]) (c r : ℝ)
    (hf : Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * log x)) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f (x + r) / (x * log x)) atTop (𝓝 c) := by
  have hs : Tendsto (fun x : ℝ ↦ x + r) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have h := hf.comp hs
  have heq := (Asymptotics.IsEquivalent.refl
    (u := fun x : ℝ ↦ Erdos975.Erdos975Sum f (x + r))).div
      (Erdos975Translate.translated_denominator r)
  exact heq.tendsto_nhds h

/-- The contribution of the first `k` arguments. -/
noncomputable def headSum (f : ℤ[X]) (k : ℕ) : ℝ :=
  ∑ n ∈ range k, ((σ 0) ⌊f.eval (n : ℤ)⌋₊ : ℝ)

/-- Precomposing by `X+k` removes exactly the first `k` summands. -/
theorem input_shift_sum (f : ℤ[X]) (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Erdos975.Erdos975Sum (f.comp (X + C (k : ℤ))) x + headSum f k =
      Erdos975.Erdos975Sum f (x + k) := by
  simp only [Erdos975.Erdos975Sum, headSum, eval_comp, eval_add, eval_X, eval_C,
    ← Int.natCast_add, Nat.floor_add_natCast hx, ← Nat.range_succ_eq_Iic]
  conv_rhs =>
    rw [show ⌊x⌋₊ + k + 1 = k + (⌊x⌋₊ + 1) by omega, Finset.sum_range_add]
  simp only [Nat.add_comm k]
  ring

/-- Removing or inserting finitely many starting arguments does not alter the
normalized divisor-sum limit, for an arbitrary integer polynomial. -/
theorem input_shift_tendsto_iff (f : ℤ[X]) (k : ℕ) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * log x)) atTop (𝓝 c) ↔
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (f.comp (X + C (k : ℤ))) x /
      (x * log x)) atTop (𝓝 c) := by
  constructor
  · intro hf
    have h := (translated_argument_tendsto f c (k : ℝ) hf).sub
      (Erdos975Translate.const_div_x_log (headSum f k))
    have heq : (fun x : ℝ ↦ Erdos975.Erdos975Sum f (x + k) / (x * log x) -
        headSum f k / (x * log x)) =ᶠ[atTop]
        (fun x : ℝ ↦ Erdos975.Erdos975Sum (f.comp (X + C (k : ℤ))) x /
          (x * log x)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [← sub_div, ← input_shift_sum f k x hx]
      congr 1
      ring
    simpa using h.congr' heq
  · intro hf
    have h := (translated_argument_tendsto (f.comp (X + C (k : ℤ))) c
      (-(k : ℝ)) hf).add (Erdos975Translate.const_div_x_log (headSum f k))
    have heq : (fun x : ℝ ↦ Erdos975.Erdos975Sum (f.comp (X + C (k : ℤ)))
        (x + -(k : ℝ)) / (x * log x) + headSum f k / (x * log x)) =ᶠ[atTop]
        (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * log x)) := by
      filter_upwards [eventually_ge_atTop (k : ℝ)] with x hx
      have hx' : 0 ≤ x - k := by linarith
      have hs := input_shift_sum f k (x - k) hx'
      simp only [sub_add_cancel] at hs
      rw [← sub_eq_add_neg, ← add_div, hs]
    simpa using h.congr' heq


/-- Every primitive affine polynomial with nonnegative integer coefficients
has the expected explicit divisor-sum limit. -/
theorem natural_affine_tendsto (a b : ℕ) (ha : 0 < a) (hb : a.Coprime b) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (C (a : ℤ) * X + C (b : ℤ)) x /
      (x * log x)) atTop (𝓝 ((a.totient : ℝ) / a)) := by
  let r := b % a
  let q := b / a
  have hrlt : r < a := Nat.mod_lt b ha
  have hr : a.Coprime r := by
    dsimp [r]
    rw [(Nat.periodic_coprime a).map_mod_nat b]
    exact hb
  have hc := canonical_tendsto a r ha hrlt hr
  have h := (input_shift_tendsto_iff (C (a : ℤ) * X + C (r : ℤ)) q
    ((a.totient : ℝ) / a)).mp hc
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
  exact h

/-- Every primitive `aX+b`, with positive natural slope and arbitrary integer
intercept, has the limit `φ(a)/a`; in particular it is strictly positive. -/
theorem affine_tendsto (a : ℕ) (b : ℤ) (ha : 0 < a)
    (hb : IsCoprime (a : ℤ) b) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (C (a : ℤ) * X + C b) x /
      (x * log x)) atTop (𝓝 ((a.totient : ℝ) / a)) := by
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
  have hb'cp : IsCoprime (a : ℤ) b' := hb.add_mul_left_right (k : ℤ)
  let B : ℕ := b'.toNat
  have hB : (B : ℤ) = b' := Int.toNat_of_nonneg hb'0
  have hBcop : a.Coprime B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h := (Int.isCoprime_iff_gcd_eq_one).mp hb'cp
    rw [← hB, Int.gcd_natCast_natCast] at h
    exact h
  have hcomp : (C (a : ℤ) * X + C b).comp (X + C (k : ℤ)) =
      C (a : ℤ) * X + C (B : ℤ) := by
    apply Polynomial.funext
    intro z
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    dsimp [b'] at hB
    nlinarith [hB]
  apply (input_shift_tendsto_iff (C (a : ℤ) * X + C b) k _).mpr
  rw [hcomp]
  exact natural_affine_tendsto a B ha hBcop

/-- Explicit positivity of the affine constant. -/
theorem affine_constant_pos (a : ℕ) (ha : 0 < a) :
    0 < (a.totient : ℝ) / a := by
  exact div_pos (by exact_mod_cast (Nat.totient_pos.mpr ha)) (by exact_mod_cast ha)


/-- A primitive affine polynomial has coprime integer coefficients. -/
theorem primitive_affine_coprime (a b : ℤ)
    (hp : (C a * X + C b : ℤ[X]).IsPrimitive) : IsCoprime a b := by
  apply IsRelPrime.isCoprime
  intro d hda hdb
  apply hp d
  exact dvd_add (dvd_mul_of_dvd_left (_root_.map_dvd (Polynomial.C : ℤ →+* ℤ[X]) hda) X)
    (_root_.map_dvd (Polynomial.C : ℤ →+* ℤ[X]) hdb)

/-- A degree-one polynomial which is eventually positive has positive slope. -/
theorem degree_one_slope_pos (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) : 0 < f.coeff 1 := by
  have hf0 : f ≠ 0 := by
    intro h
    simp [h] at hdeg
  have hne : f.coeff 1 ≠ 0 := by
    have h := (Polynomial.leadingCoeff_ne_zero).mpr hf0
    simpa only [Polynomial.leadingCoeff, hdeg] using h
  have hrepr := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  by_contra hnot
  have hneg : f.coeff 1 + 1 ≤ 0 := by omega
  obtain ⟨n, hn, hlarge⟩ :=
    (hpos.and (eventually_ge_atTop (max 0 (f.coeff 0 + 1)))).exists
  have hn0 : 0 ≤ n := (le_max_left _ _).trans hlarge
  have hnlarge : f.coeff 0 + 1 ≤ n := (le_max_right _ _).trans hlarge
  have heval : f.eval n = f.coeff 1 * n + f.coeff 0 := by
    calc
      _ = (C (f.coeff 1) * X + C (f.coeff 0)).eval n := by rw [← hrepr]
      _ = _ := by simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [heval] at hn
  have hm : (f.coeff 1 + 1) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hn0
  nlinarith

/-- Irreducibility and degree one force the two coefficients to be coprime. -/
theorem degree_one_coprime (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) : IsCoprime (f.coeff 1) (f.coeff 0) := by
  have hp : f.IsPrimitive := hirr.isPrimitive (by rw [hdeg]; norm_num)
  have hrepr := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  apply primitive_affine_coprime (f.coeff 1) (f.coeff 0)
  simpa only [← hrepr] using hp

/-- Explicit limit for every polynomial covered by the degree-one part of
the specification. The constant uses the (positive) leading coefficient. -/
theorem degree_one_tendsto (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * log x)) atTop
      (𝓝 ((f.leadingCoeff.natAbs.totient : ℝ) / f.leadingCoeff.natAbs)) := by
  have hcoeff := degree_one_slope_pos f hdeg hpos
  have hcop := degree_one_coprime f hdeg hirr
  have hrepr := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  have hlead : f.leadingCoeff = f.coeff 1 := by
    simp only [Polynomial.leadingCoeff, hdeg]
  let a : ℕ := (f.coeff 1).natAbs
  have hacast : (a : ℤ) = f.coeff 1 := Int.natAbs_of_nonneg hcoeff.le
  have ha : 0 < a := by
    have h : (0 : ℤ) < a := by rw [hacast]; exact hcoeff
    exact_mod_cast h
  have hcop' : IsCoprime (a : ℤ) (f.coeff 0) := by
    rw [hacast]
    exact hcop
  have h := affine_tendsto a (f.coeff 0) ha hcop'
  rw [hacast, ← hrepr] at h
  simpa only [hlead] using h

/-- The requested conclusion, with all original hypotheses, for every
integer polynomial of natural degree exactly one. -/
theorem erdos_975_degree_one :
    ∀ f : ℤ[X], f.natDegree = 1 → f.natDegree ≠ 0 → Irreducible f →
      (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →
      ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975.Erdos975Sum f x /
        (x * log x)) atTop (𝓝 c) := by
  intro f hdeg _ hirr hpos
  have hslope := degree_one_slope_pos f hdeg hpos
  have hlead : f.leadingCoeff = f.coeff 1 := by
    simp only [Polynomial.leadingCoeff, hdeg]
  have ha : 0 < f.leadingCoeff.natAbs := by
    have hcast : (0 : ℤ) < (f.leadingCoeff.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (by rw [hlead]; exact hslope.le), hlead]
      exact hslope
    exact_mod_cast hcast
  refine ⟨(f.leadingCoeff.natAbs.totient : ℝ) / f.leadingCoeff.natAbs,
    affine_constant_pos _ ha, degree_one_tendsto f hdeg hirr hpos⟩

/-- A concrete non-unit-slope example, including a negative value at `0`. -/
theorem two_X_sub_one_tendsto :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (2 * X - 1 : ℤ[X]) x /
      (x * log x)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hc : IsCoprime (2 : ℤ) (-1) := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  have ht : Nat.totient 2 = 1 := by decide
  have h := affine_tendsto 2 (-1) (by norm_num) hc
  norm_num [ht, sub_eq_add_neg] at h ⊢
  exact h

/-- A second example with composite slope: `φ(6)/6 = 1/3`. -/
theorem six_X_sub_one_tendsto :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (6 * X - 1 : ℤ[X]) x /
      (x * log x)) atTop (𝓝 (1 / 3 : ℝ)) := by
  have hc : IsCoprime (6 : ℤ) (-1) := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  have ht : Nat.totient 6 = 2 := by decide
  have h := affine_tendsto 6 (-1) (by norm_num) hc
  norm_num [ht, sub_eq_add_neg] at h ⊢
  exact h

#print axioms primitive_affine_coprime
#print axioms degree_one_slope_pos
#print axioms degree_one_coprime
#print axioms degree_one_tendsto
#print axioms erdos_975_degree_one
#print axioms two_X_sub_one_tendsto
#print axioms six_X_sub_one_tendsto

end Erdos975DegreeOne
