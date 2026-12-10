import FormalConjecturesUtil
import Submission.Proof.NonprincipalMode14

/-! # Uniform upper and lower estimates for omitted Euler factors

No prime-distribution theorem is needed: the i-th largest inserted integer is at least `i+1`.
In particular the loss on the line `re s ≥ 1` is at most `1 + ω(q) ≤ 1 + log q / log 2`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Level27
noncomputable section
open Finset DirichletCharacter Filter Real

/-- Ordered finite factors of sizes `1 ± 1/p`, for distinct integers `p ≥ 2`. -/
theorem product_bounds (P : Finset ℕ) (t : ℕ → ℝ) (hp : ∀ p ∈ P, 2 ≤ p)
    (ht : ∀ p ∈ P, 1 - 1/(p : ℝ) ≤ t p ∧ t p ≤ 1 + 1/(p : ℝ)) :
    1/((P.card : ℝ)+1) ≤ ∏ p ∈ P, t p ∧ ∏ p ∈ P, t p ≤ (P.card : ℝ)+1 := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert p P hmax ih =>
    have hn : p ∉ P := fun h ↦ (lt_irrefl p) (hmax p h)
    have hP (x : ℕ) (hx : x ∈ P) := hp x (mem_insert_of_mem hx)
    have h2 := hp p (mem_insert_self ..)
    have hc : P.card ≤ p - 2 := calc
      _ ≤ (Ico 2 p).card := card_le_card (fun x hx ↦ mem_Ico.mpr ⟨hP x hx, hmax x hx⟩)
      _ = _ := Nat.card_Ico ..
    have hcp : (P.card : ℝ) + 2 ≤ p := by exact_mod_cast (show P.card+2 ≤ p by omega)
    have hc0 : 0 < (P.card : ℝ) + 1 := by positivity
    have hc1 : 0 < (P.card : ℝ) + 2 := by positivity
    have hi := ih hP (fun x hx ↦ ht x (mem_insert_of_mem hx))
    have htop := ht p (mem_insert_self ..)
    have half : 1/(p : ℝ) ≤ 1/((P.card : ℝ)+2) := one_div_le_one_div_of_le hc1 hcp
    have low : ((P.card : ℝ)+1)/(P.card+2) ≤ t p := by
      calc _ = 1-1/((P.card : ℝ)+2) := by field_simp; ring
           _ ≤ _ := by linarith only [htop.1,half]
    have hi' : t p ≤ ((P.card : ℝ)+2)/(P.card+1) := by
      have h := half.trans (one_div_le_one_div_of_le hc0 (show (P.card:ℝ)+1 ≤ P.card+2 by linarith))
      calc _ ≤ 1+1/((P.card : ℝ)+1) := by linarith only [htop.2,h]
           _ = _ := by field_simp; ring
    rw [card_insert_of_notMem hn,Nat.cast_add_one,prod_insert hn]
    rw [show (P.card : ℝ)+1+1=P.card+2 by ring]
    constructor
    · calc _ = (((P.card : ℝ)+1)/(P.card+2))*(1/(P.card+1)) := by field_simp
           _ ≤ _ := mul_le_mul low hi.1 (by positivity) ((by positivity : 0 ≤ ((P.card : ℝ)+1)/(P.card+2)).trans low)
    · calc _ ≤ (((P.card : ℝ)+2)/(P.card+1))*(P.card+1) := mul_le_mul hi' hi.2 ((by positivity : 0 ≤ 1/((P.card:ℝ)+1)).trans hi.1) (by positivity)
           _ = _ := by field_simp

/-- Every distinct prime factor contributes at least `log 2` to `log q`. -/
theorem omega_bound {q : ℕ} (hq : 0 < q) : (q.primeFactors.card : ℝ) ≤ log q / log 2 := by
  have h : (2:ℕ)^q.primeFactors.card ≤ q := calc
    _ = ∏ _ ∈ q.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ q.primeFactors, p := prod_le_prod (by simp) (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ q := Nat.le_of_dvd hq q.prod_primeFactors_dvd
  apply (le_div_iff₀ (log_pos (show 1<(2:ℝ) by norm_num))).mpr
  rw [← log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast h)

/-- Elementary lower bound on the real totient Euler factors, independent of any character. -/
theorem euler_lower (q : ℕ) : 1/((q.primeFactors.card : ℝ)+1) ≤ ∏ p ∈ q.primeFactors, (1-1/(p:ℝ)) :=
  (product_bounds _ _ (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
    (fun p _ ↦ ⟨le_rfl,(sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))⟩)).1

private lemma omega_loss {q : ℕ} (hq : 0<q) {δ : ℝ} (hδ : 0 < δ) :
    1+log q / log 2 ≤ (1+1/(δ * log 2)) * (q:ℝ)^δ := by
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h2 : 0 < log 2 := log_pos (by norm_num)
  calc _ ≤ (q:ℝ)^δ + ((q:ℝ)^δ/δ)/log 2 := add_le_add (Real.one_le_rpow hq1 hδ.le) (div_le_div_of_nonneg_right (Real.log_le_rpow_div (zero_le_one.trans hq1) hδ) h2.le)
       _ = _ := by ring

/-- A constant depending only on `δ` controls all omitted Euler factors. -/
theorem euler_lower_power (q : ℕ) (hq : 0 < q) (δ : ℝ) (hδ : 0<δ) :
    (1/(1+1/(δ*log 2))) * (q:ℝ)^(-δ) ≤ ∏ p ∈ q.primeFactors, (1-1/(p:ℝ)) := by
  apply le_trans _ (euler_lower q)
  have h : (q.primeFactors.card : ℝ)+1 ≤ 1+log q / log 2 := by linarith only [omega_bound hq]
  rw [Real.rpow_neg (Nat.cast_nonneg q) δ, one_div, ← mul_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (h.trans (omega_loss hq hδ))

/-- Bounds for all Euler corrections, even for nonreal or principal characters. -/
theorem factor_norm {m : ℕ} (χ : DirichletCharacter ℂ m) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p) {s : ℂ} (hs : 1 ≤ s.re) :
    1/((P.card : ℝ)+1) ≤ ‖∏ p ∈ P, (1 - χ p * (p : ℂ)^(-s))‖ ∧
      ‖∏ p ∈ P, (1 - χ p * (p : ℂ)^(-s))‖ ≤ (P.card : ℝ)+1 := by
  rw [norm_prod]
  apply product_bounds P _ hP
  intro p hp
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by have := hP p hp; omega)
  have h0 : 0 < p := by have := hP p hp; omega
  have hn : ‖χ p * (p : ℂ)^(-s)‖ ≤ 1/(p : ℝ) := calc
    _ = ‖χ p‖ * (p : ℝ)^(-s.re) := by rw [norm_mul,Complex.norm_natCast_cpow_of_pos h0, Complex.neg_re]
    _ ≤ 1 * (p : ℝ)^(-1 : ℝ) := mul_le_mul (χ.norm_le_one _) (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (by positivity) zero_le_one
    _ = _ := by simp [Real.rpow_neg_one]
  constructor
  · have H := norm_sub_norm_le (1 : ℂ) (χ p * (p : ℂ)^(-s)); rw [norm_one] at H; linarith only [hn,H]
  · have H := norm_sub_le (1 : ℂ) (χ p * (p : ℂ)^(-s)); rw [norm_one] at H; linarith only [hn,H]

/-- Comparison with the primitive L-function on the closed half-plane of convergence,
including the endpoint `s = 1` for nonprincipal characters. -/
theorem change_norm {m q : ℕ} [NeZero m] [NeZero q] (h : m ∣ q) (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 1 ≤ s.re) (hr : χ ≠ 1 ∨ s ≠ 1) :
    ‖χ.LFunction s‖ / ((q.primeFactors.card : ℝ)+1) ≤ ‖(changeLevel h χ).LFunction s‖ ∧
    ‖(changeLevel h χ).LFunction s‖ ≤ ‖χ.LFunction s‖ * ((q.primeFactors.card : ℝ)+1) := by
  rw [LFunction_changeLevel h χ hr, norm_mul, div_eq_mul_one_div]
  have H := factor_norm χ q.primeFactors (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le) hs
  exact ⟨mul_le_mul_of_nonneg_left H.1 (norm_nonneg _),mul_le_mul_of_nonneg_left H.2 (norm_nonneg _)⟩

/-- On the real line at `1`, the comparison preserves *real parts*, not just norms,
for quadratic characters of nonnegative primitive value. -/
theorem change_re {m q : ℕ} [NeZero m] [NeZero q] (h : m ∣ q) (χ : DirichletCharacter ℂ m)
    (hn : χ ≠ 1) (hχ : χ^2 = 1) (hpos : 0 ≤ (χ.LFunction 1).re) :
    (χ.LFunction 1).re / ((q.primeFactors.card : ℝ)+1) ≤ ((changeLevel h χ).LFunction 1).re := by
  let V (p : ℕ) : ℝ := 1 - (χ p).re / p
  have core (p : ℕ) : χ p = ((χ p).re : ℂ) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p : ZMod m) with H | H | H <;> simp [H]
  have euler : (∏ p ∈ q.primeFactors, (1 - χ p * (p:ℂ)^(-(1:ℂ)))) = ((∏ p ∈ q.primeFactors, V p : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    apply prod_congr rfl; intro p hp
    dsimp [V]; rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one, Complex.ofReal_natCast,← core]
    simp [Complex.cpow_neg_one,div_eq_mul_inv]
  have H := product_bounds q.primeFactors V (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le) <| by
    intro p hp
    have hχ' := (Complex.abs_re_le_norm (χ (p : ZMod m))).trans (χ.norm_le_one _)
    obtain ⟨a,b⟩ := abs_le.mp hχ'
    have apos : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    dsimp [V]; constructor
    · exact sub_le_sub_left (div_le_div_of_nonneg_right b apos.le) 1
    · have HH := div_le_div_of_nonneg_right a apos.le
      rw [neg_div] at HH
      linarith only [HH]
  rw [LFunction_changeLevel h χ (.inl hn),euler,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left H.1 hpos

private theorem primitive_data {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (hχ : χ^2 = 1) : χ.primitiveCharacter ≠ 1 ∧ χ.primitiveCharacter ^ 2 = 1 := by
  constructor
  · intro h; apply hn; rw [← χ.changeLevel_primitiveCharacter,h,map_one]
  · apply changeLevel_injective χ.conductor_dvd_level
    rw [map_pow,χ.changeLevel_primitiveCharacter,hχ,map_one]

/-- A logarithmic conductor loss suffices uniformly for all characters induced from a
primitive lower bound. -/
theorem from_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (hχ : χ^2 = 1) (c e : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hp : ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ ≠ 1 → ψ ^ 2 = 1 → ψ.IsPrimitive →
      c * (r : ℝ)^(-e) ≤ (ψ.LFunction 1).re) :
    c * (q : ℝ)^(-e) / (1 + log q/log 2) ≤ (χ.LFunction 1).re := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have H := primitive_data χ hn hχ
  have H' := hp χ.conductor χ.primitiveCharacter H.1 H.2 χ.primitiveCharacter_isPrimitive
  have hq : 0<q := NeZero.pos q
  have hC : 0 < (χ.conductor : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hle : (χ.conductor : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq χ.conductor_dvd_level
  have hpow := Real.rpow_le_rpow_of_nonpos hC hle (neg_nonpos.mpr he)
  have H0 : 0 ≤ c * (q : ℝ)^(-e) := by positivity
  have hL := (mul_le_mul_of_nonneg_left hpow hc).trans H'
  have hT := change_re χ.conductor_dvd_level χ.primitiveCharacter H.1 H.2 (H0.trans hL)
  rw [χ.changeLevel_primitiveCharacter] at hT
  calc _ ≤ c*(q:ℝ)^(-e)/((q.primeFactors.card:ℝ)+1) := div_le_div_of_nonneg_left H0 (by positivity) (by linarith [omega_bound hq])
       _ ≤ _ := (div_le_div_of_nonneg_right hL (by positivity)).trans hT

/-- If the primitive inequality holds with exponent `e`, the inequality at any level
holds with exponent `e + δ`, with only an explicit constant cost. -/
theorem from_primitive_power {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (hχ : χ^2 = 1) (c e δ : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e) (hδ : 0 < δ)
    (hp : ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ ≠ 1 → ψ ^ 2 = 1 → ψ.IsPrimitive →
      c * (r : ℝ)^(-e) ≤ (ψ.LFunction 1).re) :
    (c / (1 + 1 / (δ * log 2))) * (q : ℝ)^(-(e+δ)) ≤ (χ.LFunction 1).re := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le (n:=q)
  have hq0 : 0 < (q:ℝ) := zero_lt_one.trans_le hq
  have hden : 0 < 1 + log q/log 2 := by positivity [Real.log_nonneg hq]
  apply le_trans _ (from_primitive χ hn hχ c e hc he hp)
  have hle := omega_loss (NeZero.pos q) hδ
  have hp0 : 0 ≤ c*(q:ℝ)^(-e) := by positivity
  calc _ = c*(q:ℝ)^(-e)/((1+1/(δ*log 2))*(q:ℝ)^δ) := by
         rw [neg_add_rev,Real.rpow_add hq0,Real.rpow_neg hq0.le δ]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
       _ ≤ _ := div_le_div_of_nonneg_left hp0 hden hle


/-- The actual finite Euler correction, with arbitrary complex prime coefficients. -/
def corr (q : ℕ) (a : ℕ → ℂ) (s : ℂ) := ∏ p ∈ q.primeFactors, (1 - a p * (p : ℂ)^(-s))

private def dprod (A : Finset ℕ) := ∏ p ∈ A, p

private lemma cprod (A : Finset ℕ) (s : ℂ) : ∏ p ∈ A, (p : ℂ)^(-s) = (dprod A : ℂ)^(-s) := by
  induction A using Finset.induction_on with
  | empty => simp [dprod]
  | insert p A hp ih =>
    rw [prod_insert hp, ih]; simp only [dprod,prod_insert hp,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]

private lemma corr_expand (q : ℕ) (a : ℕ → ℂ) :
    corr q a = fun s ↦ ∑ A ∈ q.primeFactors.powerset, (∏ p ∈ A, -(a p)) * (dprod A : ℂ)^(-s) := by
  funext s
  dsimp [corr]
  simp only [sub_eq_add_neg, ← neg_mul, prod_one_add, prod_mul_distrib, cprod]

private lemma deriv_explicit (j : ℕ) (n : ℕ) (hn : 0<n) (c s : ℂ) :
    iteratedDeriv j (fun z : ℂ ↦ c * (n : ℂ)^(-z)) s = c * ((-Complex.log n)^j * (n : ℂ)^(-s)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [iteratedDeriv_const_mul_field]
  simp_rw [Complex.cpow_def_of_ne_zero hn0, mul_neg, ← neg_mul]
  rw [iteratedDeriv_cexp_const_mul]

private lemma d_bounds (q : ℕ) (hq : 0<q) {A : Finset ℕ} (hA : A ∈ q.primeFactors.powerset) :
    0 < dprod A ∧ dprod A ≤ q := by
  have h : dprod A ∣ q := (prod_dvd_prod_of_subset A q.primeFactors id (mem_powerset.mp hA)).trans q.prod_primeFactors_dvd
  exact ⟨Nat.pos_of_dvd_of_pos h hq,Nat.le_of_dvd hq h⟩

/-- The `j`th derivative of the omitted Euler correction has only a `log(q)^j` loss.
This applies to any bounded coefficients, without a primitivity assumption. -/
theorem corr_deriv (q : ℕ) (hq : 0<q) (a : ℕ → ℂ) (ha : ∀p∈q.primeFactors, ‖a p‖ ≤ 1)
    (j : ℕ) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖iteratedDeriv j (corr q a) s‖ ≤ ((q.primeFactors.card : ℝ)+1) * (Real.log q)^j := by
  have sm (A : Finset ℕ) (hA : A ∈ q.primeFactors.powerset) :
      ContDiffAt ℂ j (fun z : ℂ ↦ (∏ p ∈ A, -(a p)) * (dprod A : ℂ)^(-z)) s := by
    have hn : (dprod A : ℂ) ≠ 0 := by exact_mod_cast (d_bounds q hq hA).1.ne'
    simp only [Complex.cpow_def_of_ne_zero hn]; fun_prop
  rw [corr_expand,iteratedDeriv_fun_sum sm]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ A ∈ q.primeFactors.powerset, ((dprod A : ℝ)⁻¹ * (Real.log q)^j) := by
         apply sum_le_sum; intro A hA
         obtain ⟨h0,hle⟩ := d_bounds q hq hA
         have h1 : 1 ≤ (dprod A : ℝ) := by exact_mod_cast h0
         have hp0 : 0 < (dprod A : ℝ) := zero_lt_one.trans_le h1
         have hlog : Real.log (dprod A) ≤ Real.log q := Real.log_le_log hp0 (by exact_mod_cast hle)
         have hprod : ‖∏ p ∈ A, -(a p)‖ ≤ 1 := by
           rw [norm_prod]; apply prod_le_one (by intros; positivity)
           intro p hp; rw [norm_neg]; exact ha p (mem_powerset.mp hA hp)
         have hcp : (dprod A : ℝ)^(-s.re) ≤ (dprod A : ℝ)⁻¹ := by
           rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
         rw [deriv_explicit j _ h0, norm_mul, norm_mul, norm_pow, norm_neg,← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg h1), Complex.norm_natCast_cpow_of_pos h0, Complex.neg_re]
         calc _ ≤ 1 * ((Real.log q)^j * (dprod A : ℝ)⁻¹) := mul_le_mul hprod (mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg h1) hlog j) hcp (by positivity) (pow_nonneg (Real.log_nonneg (by exact_mod_cast hq)) _)) (mul_nonneg (pow_nonneg (Real.log_nonneg h1) _) (by positivity)) zero_le_one
              _ = _ := by ring
       _ = (∏ p ∈ q.primeFactors, (1+1/(p : ℝ))) * (Real.log q)^j := by
         rw [← sum_mul, prod_one_add]; congr 1; apply sum_congr rfl
         intro A _; simp [dprod,one_div]
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.log_nonneg (by exact_mod_cast hq)) _)
         apply (product_bounds q.primeFactors (fun p ↦ 1+1/(p:ℝ)) (fun _ H ↦ (Nat.prime_of_mem_primeFactors H).two_le) _).2
         intro p _; exact ⟨(sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity)), le_rfl⟩

/-- A uniform primitive quadratic lower bound for the analytic value at `s = 1`. -/
def PrimitiveLower : Prop := ∀ (e : ℝ), 0 < e → ∃ c : ℝ, 0<c ∧
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ^2 = 1 → χ.IsPrimitive →
    c * (q:ℝ)^(-e) ≤ (χ.LFunction 1).re

/-- Removing the primitivity assumption in a subpower lower bound. -/
theorem all_lower (hp : PrimitiveLower) (e : ℝ) (he : 0<e) : ∃ c : ℝ, 0<c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ^2 = 1 →
    c * (q:ℝ)^(-e) ≤ (χ.LFunction 1).re := by
  have he' : 0<e/2 := by linarith
  obtain ⟨c,hc,hp'⟩ := hp _ he'
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨c/(1+1/((e/2)*log 2)),by positivity,?_⟩
  intro q _ χ hn hχ
  simpa only [add_halves] using from_primitive_power χ hn hχ c (e/2) (e/2) hc.le he'.le he' hp'

/-- At a polylogarithmic level `q ≤ L^A`, a uniform primitive lower bound gives a
unit-constant `L^(-ε)` lower bound eventually in `L` for every imprimitive quadratic character. -/
theorem polylog_lower (hp : PrimitiveLower) (A ε : ℝ) (hA : 0 ≤ A) (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^A →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ^2 = 1 → L^(-ε) ≤ (χ.LFunction 1).re := by
  let e := ε/(2*(A+1))
  have he : 0<e := by dsimp [e]; positivity
  have heA : e*(A+1) = ε/2 := by dsimp [e]; field_simp
  obtain ⟨c,hc,H⟩ := all_lower hp e he
  have he2 : 0<ε/2 := by linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_atTop.mp (tendsto_rpow_atTop he2) c⁻¹)] with L hL hcL
  intro q _ hq χ hn hχ
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have h1 : 1 ≤ c*L^(ε/2) := by calc
    1 = c*c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hcL hc.le
  have hex : -ε/2 ≤ A*(-e) := by nlinarith only [heA,he]
  have hQ := Real.rpow_le_rpow_of_nonpos (show 0 < (q:ℝ) by exact_mod_cast NeZero.pos q) hq (neg_nonpos.mpr he.le)
  have hle : L^(-ε/2) ≤ (q:ℝ)^(-e) := by
    rw [← Real.rpow_mul hL0.le] at hQ
    exact (Real.rpow_le_rpow_of_exponent_le hL hex).trans hQ
  calc _ ≤ c * L^(-ε/2) := by
         calc L^(-ε) = L^(-ε)*1 := (mul_one _).symm
              _ ≤ L^(-ε)*(c*L^(ε/2)) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
              _ = c * L^(-ε/2) := by
                rw [mul_left_comm, ← Real.rpow_add hL0]; ring_nf
       _ ≤ _ := (mul_le_mul_of_nonneg_left hle hc.le).trans (H q χ hn hχ)

end
end Erdos970.Level27
