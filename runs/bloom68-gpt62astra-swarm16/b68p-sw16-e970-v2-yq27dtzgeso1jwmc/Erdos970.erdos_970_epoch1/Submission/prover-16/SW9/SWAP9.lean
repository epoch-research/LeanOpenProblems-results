import Mathlib

/-! # From von Mangoldt character intervals to maximal prime counts in unit classes

All estimates are on half-open intervals of real endpoints at a common real scale. The
analytic hypotheses are only interval estimates; the character average, prime-power
errors, floors, and partial summation are handled in this module.
-/

noncomputable section
namespace Erdos970.SWAP
open Finset Filter Real

section Arithmetic
open ArithmeticFunction

/-- Integer samples in the literal half-open real interval (for nonnegative endpoints). -/
abbrev window (u v : ℝ) : Finset ℕ := Finset.Ioc ⌊u⌋₊ ⌊v⌋₊

/-- Unweighted primes in the unit class, with lower endpoint excluded. -/
def primeClass (q : ℕ) (a : ZMod q) (u v : ℝ) : Finset ℕ :=
  (window u v).filter fun p ↦ p.Prime ∧ (p : ZMod q) = a

/-- Real membership criterion; in particular an integer equal to the lower endpoint
is excluded and one equal to the upper endpoint is included. -/
theorem mem_primeClass {q p : ℕ} {a : ZMod q} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    p ∈ primeClass q a u v ↔ u < (p : ℝ) ∧ (p : ℝ) ≤ v ∧ p.Prime ∧ (p : ZMod q) = a := by
  simp only [primeClass, window, mem_filter, mem_Ioc, Nat.floor_lt hu, Nat.le_floor_iff hv, and_assoc]

/-- `ψ` on a class and a window (not a global prefix difference assumption). -/
def psiClass (q : ℕ) (a : ZMod q) (u v : ℝ) : ℝ :=
  ∑ n ∈ window u v with ((n : ℕ) : ZMod q) = a, vonMangoldt n

/-- `θ` on the same class and window. -/
def thetaClass (q : ℕ) (a : ZMod q) (u v : ℝ) : ℝ :=
  ∑ p ∈ primeClass q a u v, Real.log p

/-- Uniform nonprincipal Λ intervals with the Perron normalization. -/
def NonprincipalIntervals : Prop := ∀ A C : ℝ, 0 < A → 0 < C →
  ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L^C →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ u v : ℝ,
    exp (L/2) ≤ u → u ≤ v → v ≤ exp (2*L) →
    ‖∑ n ∈ window u v, χ n * (vonMangoldt n : ℂ)‖ ≤ v/L^A

/-- The level-one principal input. No `0` ever occurs in `window u v`, so zero
normalization has no effect here. -/
def ZetaIntervals : Prop := ∀ A : ℝ, 0 < A → ∀ᶠ L : ℝ in atTop, ∀ u v : ℝ,
  exp (L/2) ≤ u → u ≤ v → v ≤ exp (2*L) →
  ‖∑ n ∈ window u v, ((vonMangoldt n : ℂ) - 1)‖ ≤ v/L^A

/-- A Perron client can supply the coefficient normalized to zero at `0`. -/
theorem zetaIntervals_of_zero_normalized
    (hz : ∀ A : ℝ, 0 < A → ∀ᶠ L : ℝ in atTop, ∀ u v : ℝ,
      exp (L/2) ≤ u → u ≤ v → v ≤ exp (2*L) →
      ‖∑ n ∈ window u v, (if n = 0 then 0 else (vonMangoldt n : ℂ) - 1)‖ ≤ v/L^A) :
    ZetaIntervals := by
  intro A hA
  filter_upwards [hz A hA] with L h
  intro u v hu huv hv
  have he : (∑ n ∈ window u v, (if n = 0 then 0 else (vonMangoldt n : ℂ) - 1)) =
      ∑ n ∈ window u v, ((vonMangoldt n : ℂ) - 1) :=
    sum_congr rfl fun n hn ↦ if_neg ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1).ne'
  rw [← he]; exact h u v hu huv hv

/-- Normalized finite orthogonality: an error uniform over all characters transfers
with no loss. `s` is arbitrary; in particular it need not be supported on units. -/
theorem norm_class_sum_sub_le {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (s : Finset ℕ) (f : ℕ → ℂ) (m : ℂ) (B : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ n ∈ s, χ n * f n) - (if χ = 1 then m else 0)‖ ≤ B) :
    ‖(∑ n ∈ s with ((n : ℕ) : ZMod q) = a, f n) - m / (q.totient : ℂ)‖ ≤ B := by
  classical
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ' : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hai : IsUnit a⁻¹ := by
    obtain ⟨b,rfl⟩ := ha
    rw [ZMod.inv_coe_unit]; exact Units.isUnit _
  have hmain : (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (if χ = 1 then m else 0)) = m := by
    simp only [mul_ite, mul_zero, Fintype.sum_ite_eq', MulChar.one_apply hai, one_mul]
  have hort : (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * ∑ n ∈ s, χ n * f n) =
      (q.totient : ℂ) * (∑ n ∈ s with ((n : ℕ) : ZMod q) = a, f n) := by
    simp_rw [Finset.mul_sum, ← mul_assoc _ _ (f _)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha,
      ite_mul, zero_mul, Finset.sum_filter, eq_comm (a := a)]
  have he : (q.totient : ℂ) * ((∑ n ∈ s with ((n : ℕ) : ZMod q) = a, f n) - m/q.totient) =
      ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * ((∑ n ∈ s, χ n * f n) - if χ = 1 then m else 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hort, hmain]
    field_simp
  have hn := norm_sum_le (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ ↦ χ a⁻¹ * ((∑ n ∈ s, χ n * f n) - if χ = 1 then m else 0))
  rw [← he, norm_mul, Complex.norm_natCast] at hn
  apply le_of_mul_le_mul_left _ hφ
  refine hn.trans ?_
  calc _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := by
          gcongr with χ
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ)
       _ = _ := by simp [← Nat.card_eq_fintype_card,
           DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]

/-- Uniform finite cost for higher prime powers in ANY subset of `(u,v]`. This
uses the arithmetic prime-power expansion of `ψ−θ`, not an input distribution law. -/
theorem nonprime_mass_le {v : ℝ} (hv : 1 ≤ v) (s : Finset ℕ)
    (hs : s ⊆ Finset.Ioc 0 ⌊v⌋₊) :
    ∑ n ∈ s with ¬ n.Prime, vonMangoldt n ≤ 2 * √v * log v := by
  calc _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊v⌋₊ with ¬ n.Prime, vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hs)
            fun _ _ _ ↦ vonMangoldt_nonneg
       _ ≤ _ := by rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime]; exact Chebyshev.psi_sub_theta_le hv

/-- In a window to the right of the modulus, the only nonzero von Mangoldt terms
lost in restricting to units are higher powers of primes dividing the modulus. -/
theorem norm_principal_sub_full_le (q : ℕ) [NeZero q] {u v : ℝ} (hqu : (q : ℝ) ≤ u)
    (hv : 1 ≤ v) :
    ‖(∑ n ∈ window u v, (1 : DirichletCharacter ℂ q) n * (vonMangoldt n : ℂ)) -
      (∑ n ∈ window u v, (vonMangoldt n : ℂ))‖ ≤ 2 * √v * log v := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (nonprime_mass_le hv (window u v) (Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl))
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  by_cases hu : IsUnit (n : ZMod q)
  · simp only [MulChar.one_apply hu, one_mul, sub_self, norm_zero]
    split <;> simp [vonMangoldt_nonneg]
  · have hnp : ¬ n.Prime := fun hp ↦ hu ((ZMod.isUnit_iff_coprime n q).mpr
        (hp.coprime_iff_not_dvd.mpr (fun hd ↦ by
          have h1 : q < n := by exact_mod_cast hqu.trans_lt (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1)
          exact h1.not_ge (Nat.le_of_dvd (NeZero.pos q) hd))))
    simp [MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hu, hnp, Real.norm_of_nonneg vonMangoldt_nonneg]

/-- Floor error of the integer counting measure on `(u,v]`, even if the window is empty. -/
theorem window_card_error {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |((window u v).card : ℝ) - (v-u)| ≤ 1 := by
  rw [window, Nat.card_Ioc, Nat.cast_sub (Nat.floor_le_floor huv)]
  apply abs_le.mpr
  have h₁ := Nat.floor_le hu
  have h₂ := Nat.floor_le (hu.trans huv)
  have h₃ := Nat.lt_floor_add_one u
  have h₄ := Nat.lt_floor_add_one v
  constructor <;> linarith

/-- Finite prime-power comparison for a residue class. -/
theorem abs_psi_sub_theta_le (q : ℕ) (a : ZMod q) (u v : ℝ) (hv : 1 ≤ v) :
    |psiClass q a u v - thetaClass q a u v| ≤ 2 * √v * log v := by
  classical
  let s := (window u v).filter (fun n : ℕ ↦ (n : ZMod q) = a)
  have hs : s ⊆ Ioc 0 ⌊v⌋₊ := (filter_subset ..).trans (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
  have ht : thetaClass q a u v = ∑ n ∈ s with n.Prime, vonMangoldt n := by
    unfold thetaClass primeClass
    refine sum_congr ?_ (fun n hn ↦ (vonMangoldt_apply_prime (mem_filter.mp hn).2).symm)
    ext n; simp [s, and_comm, and_assoc, and_left_comm]
  change |(∑ n ∈ s, vonMangoldt n) - _| ≤ _
  rw [ht, ← sum_filter_add_sum_filter_not s Nat.Prime (fun n ↦ vonMangoldt n),
    add_sub_cancel_left, abs_of_nonneg (sum_nonneg fun _ _ ↦ vonMangoldt_nonneg)]
  exact nonprime_mass_le hv s hs

/-- Sharp ramified-prime bookkeeping. Up to an arbitrary `v ≥ 1`, summing Λ on
all nonunits costs at most one `log v` for each *distinct prime* dividing `q`.
No comparison between the modulus and the left endpoint is required. -/
theorem nonunit_mass_le (q : ℕ) [NeZero q] {v : ℝ} (hv : 1 ≤ v)
    (s : Finset ℕ) (hs : s ⊆ Ioc 0 ⌊v⌋₊) :
    ∑ n ∈ s with ¬Nat.Coprime n q, vonMangoldt n ≤ (q.primeFactors.card : ℝ) * log v := by
  classical
  let e (p : ℕ) := p.log ⌊v⌋₊
  let K := ∏ p ∈ q.primeFactors, p ^ e p
  let S := s.filter fun n ↦ ¬Nat.Coprime n q
  have hK : 0 < K := prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have sub : S.filter IsPrimePow ⊆ K.divisors := by
    intro n hn
    obtain ⟨hn,hpp⟩ := mem_filter.mp hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    obtain ⟨hs', hbad⟩ := mem_filter.mp hn
    have hd : p ∣ q := by
      by_contra h
      exact hbad ((hp.coprime_iff_not_dvd.mpr h).pow_left k)
    refine Nat.mem_divisors.mpr ⟨?_,hK.ne'⟩
    exact (pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (mem_Ioc.mp (hs hs')).2)).trans
      (dvd_prod_of_mem (fun p ↦ p ^ e p) (hp.mem_primeFactors hd (NeZero.ne q)))
  calc (∑ n ∈ S, vonMangoldt n) = ∑ n ∈ S with IsPrimePow n, vonMangoldt n := by
          symm; apply sum_subset (filter_subset ..)
          intro n hn h; exact vonMangoldt_eq_zero_iff.mpr fun hpp ↦ h (mem_filter.mpr ⟨hn,hpp⟩)
       _ ≤ ∑ n ∈ K.divisors, vonMangoldt n := sum_le_sum_of_subset_of_nonneg sub
             fun _ _ _ ↦ vonMangoldt_nonneg
       _ = log (K : ℝ) := vonMangoldt_sum
       _ ≤ _ := by
         dsimp only [K]; rw [Nat.cast_prod, Real.log_prod]
         · rw [← nsmul_eq_mul, ← sum_const]
           apply sum_le_sum fun p hp ↦ ?_
           rw [Nat.cast_pow, Real.log_pow]
           have hpn : p^e p ≤ ⌊v⌋₊ := Nat.pow_log_le_self p (Nat.floor_pos.mpr hv).ne'
           apply Real.le_log_of_pow_le (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
           exact le_trans (by exact_mod_cast hpn) (Nat.floor_le (by linarith))
         · intro p hp; exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- Finite Euler-factor correction for a principal twist, even when `q > u`. -/
theorem norm_principal_sub_full_le_primeFactors (q : ℕ) [NeZero q] (u v : ℝ) (hv : 1 ≤ v) :
    ‖(∑ n ∈ window u v, (1 : DirichletCharacter ℂ q) n * (vonMangoldt n : ℂ)) -
      (∑ n ∈ window u v, (vonMangoldt n : ℂ))‖ ≤ (q.primeFactors.card : ℝ) * log v := by
  classical
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (nonunit_mass_le q hv (window u v) (Ioc_subset_Ioc (Nat.zero_le _) le_rfl))
  rw [sum_filter]
  refine sum_le_sum fun n _ ↦ ?_
  by_cases h : n.Coprime q
  · simp [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h), h]
  · simp [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h), h,
      Real.norm_of_nonneg vonMangoldt_nonneg]

/-- One-window finite ψ estimate, with both endpoint rounding and the full cost
of restricting the principal character to units exposed. -/
theorem psiClass_error (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    {u v B : ℝ} (hqu : (q : ℝ) ≤ u) (huv : u ≤ v) (hv : 1 ≤ v)
    (hn : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ window u v, χ n * (vonMangoldt n : ℂ)‖ ≤ B)
    (hz : ‖∑ n ∈ window u v, ((vonMangoldt n : ℂ) - 1)‖ ≤ B) :
    |psiClass q a u v - (v-u)/q.totient| ≤ B + 1 + 2 * √v * log v := by
  classical
  have herr := window_card_error ((Nat.cast_nonneg q).trans hqu) huv
  have hp := norm_principal_sub_full_le q hqu hv
  have h0 : 0 ≤ 2 * √v * log v := by positivity [Real.log_nonneg hv]
  have hc := norm_class_sum_sub_le a ha (window u v) (fun n ↦ (vonMangoldt n : ℂ))
    ((v-u : ℝ) : ℂ) (B + 1 + 2 * √v * log v) (fun χ ↦ by
      by_cases hχ : χ = 1
      · subst χ
        rw [if_pos rfl]
        let T := ∑ n ∈ window u v, (vonMangoldt n : ℂ)
        let k := (window u v).card
        have h₁ : ‖T - k‖ ≤ B := by
          simpa only [Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, T, k] using hz
        have h₂ : ‖(k : ℂ) - ((v-u : ℝ) : ℂ)‖ ≤ 1 := by
          simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, k] using! herr
        calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ T _
             _ ≤ _ := add_le_add hp (le_trans (norm_sub_le_norm_sub_add_norm_sub T (k : ℂ) _)
                      (add_le_add h₁ h₂))
             _ = _ := by ring
      · simpa only [if_neg hχ, sub_zero] using (hn χ hχ).trans (by linarith))
  simpa only [psiClass, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hc

private theorem power_le_exp (s : ℝ) {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∀ᶠ L : ℝ in atTop, L^s ≤ m * exp (b*L) := by
  filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop s hb).def hm, eventually_ge_atTop (0 : ℝ)]
    with L h hL
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL s), Real.norm_of_nonneg (exp_pos _).le] using h

/-- Uniform absorption, including short windows: errors are measured relative to
`v` and not to `v-u`. The modulus is below the left edge for the same threshold. -/
private theorem eventually_room (A C : ℝ) : ∀ᶠ L : ℝ in atTop,
    L^C ≤ exp (L/2) ∧ ∀ v : ℝ, exp (L/2) ≤ v → v ≤ exp (2*L) →
      v/L^(A+1) + 1 + 4 * √v * log v ≤ v/L^A := by
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    power_le_exp C (b := 1/2) (m := 1) (by norm_num) (by norm_num),
    power_le_exp (A+1) (b := 1/4) (m := 1/32) (by norm_num) (by norm_num)] with L hL hC hP
  refine ⟨by simpa [div_eq_inv_mul] using hC, fun v hv hv' ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have h1 : 1 ≤ v := (one_le_exp (by linarith : 0 ≤ L/2)).trans hv
  have hv0 : 0 < v := by linarith
  have hlog : log v ≤ 2*L := (Real.log_le_iff_le_exp hv0).mpr hv'
  have hsq : 32 * L^(A+1) ≤ √v := by
    have hx : exp (1/4*L) ≤ √v := by
      convert Real.sqrt_le_sqrt hv using 1
      rw [← Real.exp_half]; congr 1; ring
    linarith
  have hpow : 0 < L^A := Real.rpow_pos_of_pos hL0 _
  rw [Real.rpow_add_one hL0.ne'] at hsq ⊢
  have hs1 : 1 ≤ √v := by simpa using Real.sqrt_le_sqrt h1
  have hr : (1 + 4 * √v * log v) * L^A ≤ v/2 := calc
    _ ≤ (1 + 4 * √v * (2*L)) * L^A := by gcongr
    _ ≤ (16 * √v * L) * L^A := by
      gcongr; nlinarith [mul_le_mul_of_nonneg_right hs1 hL0.le]
    _ = √v * (32 * (L^A * L)) / 2 := by ring
    _ ≤ √v * √v / 2 := by gcongr
    _ = _ := by rw [Real.mul_self_sqrt hv0.le]
  have he : v/(L^A * L) ≤ (v/2)/L^A := by
    rw [div_le_div_iff₀ (mul_pos hpow hL0) hpow]
    nlinarith [mul_nonneg (mul_nonneg hv0.le hpow.le) (show 0 ≤ L-2 by linarith)]
  have : 1 + 4 * √v * log v ≤ (v/2)/L^A := (le_div_iff₀ hpow).mpr hr
  have : v/2/L^A + v/2/L^A = v/L^A := by ring
  linarith

/-- Both Chebyshev weights have the continuous length main with the very same
uniform threshold (and no restriction on the interval length). -/
theorem eventually_psi_theta (hχ : NonprincipalIntervals) (hζ : ZetaIntervals)
    (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L^C →
    ∀ (a : ZMod q), IsUnit a → ∀ u v : ℝ, exp (L/2) ≤ u → u ≤ v → v ≤ exp (2*L) →
      |psiClass q a u v - (v-u)/q.totient| ≤ v/L^A ∧
      |thetaClass q a u v - (v-u)/q.totient| ≤ v/L^A := by
  filter_upwards [hχ (A+1) C (by linarith) hC, hζ (A+1) (by linarith),
    eventually_room A C, eventually_ge_atTop (0 : ℝ)] with L hn hz hroom hL
  intro q _ hq a ha u v hu huv hv
  have hv1 : 1 ≤ v := ((one_le_exp (by linarith : 0 ≤ L/2)).trans hu).trans huv
  have hψ := psiClass_error q a ha (hq.trans (hroom.1.trans hu)) huv hv1
      (fun χ h ↦ hn q hq χ h u v hu huv hv) (hz u v hu huv hv)
  have he := hroom.2 v (hu.trans huv) hv
  have hnon : 0 ≤ √v * log v := mul_nonneg (sqrt_nonneg _) (log_nonneg hv1)
  constructor
  · linarith
  have hθ := abs_psi_sub_theta_le q a u v hv1
  rw [abs_sub_comm] at hθ
  have h := abs_sub_le (thetaClass q a u v) (psiClass q a u v) ((v-u)/q.totient)
  linarith

end Arithmetic

section PartialSummation
open MeasureTheory

/-- Local partial summation. The hypotheses involve only subintervals `(u,t]`
starting at the *given* left endpoint. No estimate outside `[u,v]` is used. -/
theorem prime_count_error_of_theta (q : ℕ) (a : ZMod q) {u v B : ℝ}
    (hu : exp 2 ≤ u) (huv : u ≤ v) (hB : 0 ≤ B)
    (hθ : ∀ t ∈ Set.Icc u v, |thetaClass q a u t - (t-u)/q.totient| ≤ t*B) :
    |((primeClass q a u v).card : ℝ) - (∫ t in u..v, 1 / log t) / q.totient| ≤ v*B := by
  classical
  let c (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod q) = a ∧ ⌊u⌋₊ < n then log n else 0
  let S (t : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊t⌋₊, c n
  let H (t : ℝ) : ℝ := (t-u)/q.totient
  let f (t : ℝ) : ℝ := (log t)⁻¹
  have hu0 : 0 < u := (exp_pos 2).trans_le hu
  have hlog (t : ℝ) (ht : u ≤ t) : 2 ≤ log t :=
    (le_log_iff_exp_le (hu0.trans_le ht)).mpr (hu.trans ht)
  have hS (t : ℝ) : S t = thetaClass q a u t := by
    dsimp only [S, c]
    rw [← Finset.sum_filter]
    unfold thetaClass primeClass
    congr 1
    ext n; simp [window, and_assoc, and_left_comm, and_comm]
  have hSu : S u = 0 := by rw [hS]; simp [thetaClass, primeClass, window]
  have hHu : H u = 0 := by simp [H]
  have hcount : ((primeClass q a u v).card : ℝ) = ∑ n ∈ window u v, f n * c n := by
    rw [primeClass, Finset.cast_card, Finset.sum_filter]
    refine sum_congr rfl fun n hn ↦ ?_
    have hnu := (Finset.mem_Ioc.mp hn).1
    by_cases h : n.Prime ∧ (n : ZMod q) = a
    · have hl : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast h.1.one_lt)).ne'
      simp [f, c, h.1, h.2, hnu, hl]
    · simp [c, h, hnu]
  have hf (t : ℝ) (ht : u ≤ t) : DifferentiableAt ℝ f t := by
    have h₀ := (hu0.trans_le ht).ne'
    have h₁ : log t ≠ 0 := by linarith [hlog t ht]
    exact ((hasDerivAt_log h₀).inv h₁).differentiableAt
  have hd : ContinuousOn (deriv f) (Set.Icc u v) := by
    dsimp only [f]; rw [Real.deriv_inv_log]
    intro t ht
    have h₀ := (hu0.trans_le ht.1).ne'
    have h₁ : log t ≠ 0 := by linarith [hlog t ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hab := sum_mul_eq_sub_sub_integral_mul c (f := f) hu0.le huv
    (fun t ht ↦ hf t ht.1) hd.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le huv] at hab
  change _ = f v * S v - f u * S u - ∫ t in u..v, deriv f t * S t at hab
  have hder (t : ℝ) : HasDerivAt H (1/(q.totient : ℝ)) t :=
    ((hasDerivAt_id t).sub_const u).div_const _
  have hmodel := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := f) (v := H)
    (fun t ht ↦ (hf t ((Set.uIcc_of_le huv ▸ ht : t ∈ Set.Icc u v).1)).hasDerivAt)
    (fun t _ ↦ hder t) (hd.intervalIntegrable_of_Icc huv) (intervalIntegrable_const)
  rw [intervalIntegral.integral_mul_const, mul_one_div] at hmodel
  have hiS : IntervalIntegrable (fun t ↦ deriv f t * S t) volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
      (integrableOn_mul_sum_Icc c hu0.le hd.integrableOn_Icc)
  have hiH : IntervalIntegrable (fun t ↦ deriv f t * H t) volume u v :=
    (hd.mul (fun t _ ↦ (hder t).continuousAt.continuousWithinAt)).intervalIntegrable_of_Icc huv
  have hsplit : (∫ t in u..v, deriv f t * (S t-H t)) =
      (∫ t in u..v, deriv f t * S t) - ∫ t in u..v, deriv f t * H t := by
    simp_rw [mul_sub]; exact intervalIntegral.integral_sub hiS hiH
  have hid : ((primeClass q a u v).card : ℝ) - (∫ t in u..v, 1/log t)/q.totient =
      f v * (S v - H v) - ∫ t in u..v, deriv f t * (S t-H t) := by
    simp_rw [one_div]; change _ - (∫ t in u..v, f t)/_ = _
    rw [hcount, hab, hmodel, hSu, hHu, hsplit]; ring
  have hE (t : ℝ) (ht : t ∈ Set.Icc u v) : |S t - H t| ≤ t*B := by
    simpa only [hS, H] using hθ t ht
  have hbnd (t : ℝ) (ht : u ≤ t) : |deriv f t| * t ≤ 1 / 2 := by
    have ht₀ := hu0.trans_le ht
    dsimp only [f]; rw [Real.deriv_inv_log_apply, abs_div, abs_neg,
      abs_of_pos (inv_pos.mpr ht₀), abs_of_nonneg (sq_nonneg _)]
    calc _ = 1 / log t ^ 2 := by field_simp
         _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by nlinarith [hlog t ht, sq_nonneg (log t - 1)])
  have hint : |∫ t in u..v, deriv f t * (S t-H t)| ≤ B/2 * (v-u) := by
    have hpt (t : ℝ) (ht : t ∈ Set.uIoc u v) : ‖deriv f t * (S t-H t)‖ ≤ B/2 := by
      rw [Set.uIoc_of_le huv] at ht
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ |deriv f t| * (t*B) := by gcongr; exact hE t ⟨ht.1.le,ht.2⟩
           _ = (|deriv f t| * t) * B := by ring
           _ ≤ (1/2)*B := by gcongr; exact hbnd t ht.1.le
           _ = _ := by ring
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const hpt)
  have hvf : |f v| ≤ 1/2 := by
    have hvl := hlog v huv
    rw [show f v = 1/log v by simp [f], abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) hvl
  have hend : |f v * (S v-H v)| ≤ (1/2)*(v*B) := by
    rw [abs_mul]
    exact mul_le_mul hvf (hE v ⟨huv,le_rfl⟩) (abs_nonneg _) (by norm_num)
  rw [hid]
  have hh := abs_sub (f v * (S v-H v)) (∫ t in u..v, deriv f t * (S t-H t))
  nlinarith [mul_nonneg hu0.le hB]

/-- Maximal common-scale Siegel–Walfisz estimate for the actual number of primes.
There is one threshold for all moduli, unit classes, and both real endpoints. -/
theorem eventually_prime_count (hχ : NonprincipalIntervals) (hζ : ZetaIntervals)
    (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L^C →
    ∀ (a : ZMod q), IsUnit a → ∀ u v : ℝ, exp (L/2) ≤ u → u ≤ v → v ≤ exp (2*L) →
    |((primeClass q a u v).card : ℝ) - (∫ t in u..v, 1 / log t) / q.totient| ≤ v/L^A := by
  filter_upwards [eventually_psi_theta hχ hζ A C hA hC, eventually_ge_atTop (4 : ℝ)]
    with L h hL
  intro q _ hq a ha u v hu huv hv
  simp only [div_eq_mul_inv] at h ⊢
  exact prime_count_error_of_theta q a ((exp_le_exp.mpr (by linarith : 2 ≤ L/2)).trans hu) huv
    (by positivity) (fun t ht ↦ (h q hq a ha u t (by simpa [div_eq_mul_inv] using hu)
      ht.1 (ht.2.trans hv)).2)

/-- Natural representatives, with explicit positivity of the modulus and ordinary `Nat.ModEq`. -/
theorem eventually_prime_count_modEq (hχ : NonprincipalIntervals) (hζ : ZetaIntervals)
    (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ L^C →
    ∀ a : ℕ, a.Coprime q → ∀ u v : ℝ, exp (L/2) ≤ u → u ≤ v → v ≤ exp (2*L) →
    |(↑((window u v).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])).card : ℝ) -
      (∫ t in u..v, 1 / log t) / q.totient| ≤ v/L^A := by
  filter_upwards [eventually_prime_count hχ hζ A C hA hC] with L h
  intro q hq hqL a ha u v hu huv hv
  let : NeZero q := ⟨hq.ne'⟩
  simpa only [primeClass, ZMod.natCast_eq_natCast_iff] using
    h q hqL a ((ZMod.isUnit_iff_coprime _ _).mpr ha) u v hu huv hv

end PartialSummation

section Endpoints

/-- Endpoint-flexible prime samples: all strict interior primes of the class and
no primes outside the closed interval. Either endpoint may independently be kept.
This is useful when the slice multiplier in f185 is negative. -/
structure IsPrimeWindow (q : ℕ) (a : ZMod q) (u v : ℝ) (s : Finset ℕ) : Prop where
  interior : ∀ p : ℕ, p.Prime → (p : ZMod q) = a → u < (p : ℝ) → (p : ℝ) < v → p ∈ s
  closed : ∀ p ∈ s, p.Prime ∧ (p : ZMod q) = a ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v

theorem primeClass_isPrimeWindow (q : ℕ) (a : ZMod q) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IsPrimeWindow q a u v (primeClass q a u v) where
  interior p hp hpa h₁ h₂ := mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨(Nat.floor_lt hu).mpr h₁, Nat.le_floor h₂.le⟩, hp, hpa⟩
  closed p hp := by
    obtain ⟨hn,hp,hpa⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact ⟨hp,hpa,(Nat.lt_of_floor_lt h₁).le,(Nat.le_floor_iff (hu.trans huv)).mp h₂⟩

/-- Net count differs by at most one when endpoint conventions change (including
when `u = v`). The origin of this bound is at most one gain and one loss, not an
assumption of a lower bound on the length of a window. -/
theorem IsPrimeWindow.card_error {q : ℕ} {a : ZMod q} {u v : ℝ} {s : Finset ℕ}
    (h : IsPrimeWindow q a u v s) (hu : 0 ≤ u) (huv : u ≤ v) :
    |(s.card : ℝ) - (primeClass q a u v).card| ≤ 1 := by
  classical
  have left : s ⊆ insert ⌊u⌋₊ (primeClass q a u v) := by
    intro p hp
    obtain ⟨hp',hpa,hlo,hhi⟩ := h.closed p hp
    obtain h₁ | heq := lt_or_eq_of_le hlo
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hu).mpr h₁, Nat.le_floor hhi⟩,hp',hpa⟩)
    · apply mem_insert.mpr (Or.inl _); simp [heq]
  have right : primeClass q a u v ⊆ insert ⌊v⌋₊ s := by
    intro p hp
    obtain ⟨hn,hp',hpa⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    obtain h₂ | heq := lt_or_eq_of_le ((Nat.le_floor_iff (hu.trans huv)).mp hr)
    · exact mem_insert_of_mem (h.interior p hp' hpa (Nat.lt_of_floor_lt hl) h₂)
    · exact mem_insert.mpr (Or.inl (by simp [← heq]))
  have hl := (card_le_card left).trans (card_insert_le ..)
  have hr := (card_le_card right).trans (card_insert_le ..)
  have hl' : (s.card : ℝ) ≤ (primeClass q a u v).card+1 := by exact_mod_cast hl
  have hr' : ((primeClass q a u v).card : ℝ) ≤ s.card+1 := by exact_mod_cast hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Endpoint-flexible common-scale estimate. In particular it applies to literal
closed, open, or either half-open slice without a change to the error constant. -/
theorem eventually_prime_count_endpoints (hχ : NonprincipalIntervals) (hζ : ZetaIntervals)
    (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L^C →
    ∀ (a : ZMod q), IsUnit a → ∀ u v : ℝ, exp (L/2) ≤ u → u ≤ v → v ≤ exp (2*L) →
    ∀ s : Finset ℕ, IsPrimeWindow q a u v s →
      |(s.card : ℝ) - (∫ t in u..v, 1 / Real.log t) / q.totient| ≤ v/L^A := by
  filter_upwards [eventually_prime_count hχ hζ (A+1) C (by linarith) hC,
      eventually_room A C, eventually_ge_atTop (0 : ℝ)] with L h hroom hL
  intro q _ hq a ha u v hu huv hv s hs
  have hv1 := ((one_le_exp (by linarith : 0 ≤ L/2)).trans hu).trans huv
  calc _ ≤ _ := abs_sub_le (s.card : ℝ) (primeClass q a u v).card _
       _ ≤ 1 + v/L^(A+1) := add_le_add (hs.card_error ((exp_pos _).le.trans hu) huv)
            (h q hq a ha u v hu huv hv)
       _ ≤ _ := by
         have := hroom.2 v (hu.trans huv) hv
         linarith [mul_nonneg (sqrt_nonneg v) (log_nonneg hv1)]

/-- Physical dyadic variant: every subinterval of `[R,2R]`, any endpoint conventions,
and an error with numerator `R` rather than `v`. This can be used for either sign
of the cofactor slicing the terminal prime interval. -/
theorem eventually_prime_count_dyadic (hχ : NonprincipalIntervals) (hζ : ZetaIntervals)
    (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ R : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log R)^C →
    ∀ (a : ZMod q), IsUnit a → ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2*R →
    ∀ s : Finset ℕ, IsPrimeWindow q a u v s →
      |(s.card : ℝ) - (∫ t in u..v, 1 / Real.log t) / q.totient| ≤ R/(Real.log R)^A := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_prime_count_endpoints hχ hζ
    (A+1) C (by linarith) hC), eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with R h hR hlog
  intro q _ hq a ha u v hu huv hv s hs
  have hR0 : 0 < R := by linarith
  have hlog0 : 0 < Real.log R := by linarith
  have hlo : exp (Real.log R/2) ≤ R := (exp_le_exp.mpr (by linarith)).trans (exp_log hR0).le
  have hhi : 2*R ≤ exp (2*Real.log R) := by rw [two_mul (Real.log R), exp_add, exp_log hR0]; nlinarith
  have hbound := h q hq a ha u v (hlo.trans hu) huv (hv.trans hhi) s hs
  refine hbound.trans ?_
  rw [Real.rpow_add_one hlog0.ne']
  have hp := Real.rpow_pos_of_pos hlog0 A
  apply (div_le_div_iff₀ (mul_pos hp hlog0) hp).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) hp.le, mul_nonneg (mul_nonneg hR0.le hp.le) (sub_nonneg.mpr hlog)]

/-- Standard `(u,v]` dyadic wrapper, requiring no auxiliary window parameter. -/
theorem eventually_prime_count_dyadic_Ioc (hχ : NonprincipalIntervals) (hζ : ZetaIntervals)
    (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ R : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (log R)^C →
    ∀ (a : ZMod q), IsUnit a → ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2*R →
    |((primeClass q a u v).card : ℝ) - (∫ t in u..v, 1 / log t) / q.totient| ≤ R/(log R)^A := by
  filter_upwards [eventually_prime_count_dyadic hχ hζ A C hA hC, eventually_ge_atTop (0 : ℝ)]
    with R h hR
  intro q _ hq a ha u v hu huv hv
  exact h q hq a ha u v hu huv hv _ (primeClass_isPrimeWindow q a (hR.trans hu) huv)

end Endpoints
end Erdos970.SWAP
