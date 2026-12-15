import FormalConjecturesUtil
import Submission.General
import Submission.Quadratic
import Submission.IdealNorm

/-!
# Erdős Problem 975 — Polynomial Congruence Root Asymptotics & Complete Degree-2 Proof

For every non-constant irreducible polynomial `f : ℤ[X]`, this module proves:
1. Uniform prime-power Hensel root bound `modRootCount f (p ^ k) ≤ C_ρ` for all primes `p` and
   exponents `k : ℕ`, via the separability Bézout identity `U * f + V * f.derivative = C Δ` (`Δ ≥ 1`).
2. Kummer–Dedekind prime match `modRootArith f p = idealNormArith K p` (`K = AdjoinRoot f_ℚ`)
   away from `M_bad = f.leadingCoeff.natAbs * RingOfIntegers.exponent θ` (`θ = a * root ∈ 𝓞 K`).
3. Dirichlet perturbation `modRootArith f = idealNormArith K * h_f`, absolute convergence
   `∑ |h_f(m)| / m < ∞`, Euler product positivity `∑ h_f(m) / m > 0`, and Cesàro asymptotic
   `(∑_{d=1}^N modRootCount f d) / N → α_f > 0` (`tendsto_sum_modRootCount_div`).
4. Complete proof of `erdos_975` for all irreducible quadratics `f.natDegree = 2`
   (`erdos_975_of_natDegree_eq_two`), combining `tendsto_sum_modRootCount_div` with
   `erdos_975_of_natDegree_eq_two_of_modRoot_asymptotic` (`Submission.Quadratic`).
-/

open Filter Real Polynomial NumberField UniqueFactorizationMonoid Finset.HasAntidiagonal
open scoped Finset Topology NumberField ArithmeticFunction ArithmeticFunction.sigma nonZeroDivisors

namespace Erdos975

/- Section 1: Polynomial Taylor remainder & uniform prime-power Hensel bound -/

/-- Second-order Taylor divisibility in `ℤ[X]`:
`h ^ 2 ∣ (f.eval (x + h) - f.eval x - f.derivative.eval x * h)`. -/
theorem eval_add_sub_eval_sub_derivative_mul_dvd (f : ℤ[X]) (x h : ℤ) :
    h ^ 2 ∣ (f.eval (x + h) - f.eval x - f.derivative.eval x * h) := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    have hrew : (p + q).eval (x + h) - (p + q).eval x - (p + q).derivative.eval x * h =
        (p.eval (x + h) - p.eval x - p.derivative.eval x * h) +
          (q.eval (x + h) - q.eval x - q.derivative.eval x * h) := by
      simp only [eval_add, derivative_add]
      ring
    rw [hrew]
    exact dvd_add hp hq
  | monomial n a ih =>
    -- Here `ih : h ^ 2 ∣ ((C a * X ^ n).eval (x + h) - ...)` and goal is for `C a * X ^ (n + 1)`
    have hmulX : C a * (X : ℤ[X]) ^ (n + 1) = (C a * X ^ n) * X := by
      rw [pow_succ, mul_assoc]
    rw [hmulX]
    set P : ℤ[X] := C a * X ^ n
    have hder : (P * X).derivative = P.derivative * X + P := by
      rw [derivative_mul, derivative_X, mul_one]
    have hrew : (P * X).eval (x + h) - (P * X).eval x - (P * X).derivative.eval x * h =
        (P.eval (x + h) - P.eval x - P.derivative.eval x * h) * x +
          (P.eval (x + h) - P.eval x) * h := by
      rw [hder]
      simp only [eval_mul, eval_add, eval_X]
      ring
    rw [hrew]
    refine dvd_add (dvd_mul_of_dvd_left ih x) ?_
    have hdvd1 : h ∣ P.eval (x + h) - P.eval x := by
      have hsub := Polynomial.sub_dvd_eval_sub (x + h) x P
      simpa using hsub
    obtain ⟨q, hq⟩ := hdvd1
    exact ⟨q, by rw [hq]; ring⟩

/-- Clearing denominators of `IsCoprime f_ℚ f_ℚ.derivative` yields a nonzero integer Bézout
identity `U * f + V * f.derivative = C (Δ : ℤ)` with `1 ≤ Δ`. -/
theorem exists_bezout_int_of_irreducible (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0)
    (hf_irr : Irreducible f) :
    ∃ (U V : ℤ[X]) (Δ : ℕ), 1 ≤ Δ ∧ U * f + V * f.derivative = C (Δ : ℤ) := by
  have hf_prim : f.IsPrimitive := hf_irr.isPrimitive hf_deg
  have hf_Q_irr : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim).mp hf_irr
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := hf_Q_irr.separable
  obtain ⟨uQ, vQ, huvQ⟩ := hsep
  rw [Polynomial.derivative_map] at huvQ
  obtain ⟨b₁, hb₁_mem, hb₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) uQ
  obtain ⟨b₂, hb₂_mem, hb₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) vQ
  set U₀ : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) uQ
  set V₀ : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) vQ
  have hb₁_ne : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁_mem
  have hb₂_ne : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂_mem
  have hmap_eq :
      Polynomial.map (algebraMap ℤ ℚ) ((C b₂ * U₀) * f + (C b₁ * V₀) * f.derivative) =
        Polynomial.map (algebraMap ℤ ℚ) (C (b₁ * b₂)) := by
    have hu_map : Polynomial.map (algebraMap ℤ ℚ) U₀ = (b₁ : ℚ) • uQ := by
      simpa [zsmul_eq_mul, Algebra.smul_def] using hb₁
    have hv_map : Polynomial.map (algebraMap ℤ ℚ) V₀ = (b₂ : ℚ) • vQ := by
      simpa [zsmul_eq_mul, Algebra.smul_def] using hb₂
    have halg_eq : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := rfl
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu_map, hv_map,
      Algebra.smul_def, algebraMap_eq]
    rw [halg_eq]
    calc
      C (b₂ : ℚ) * (C (b₁ : ℚ) * uQ) * Polynomial.map (Int.castRingHom ℚ) f +
          C (b₁ : ℚ) * (C (b₂ : ℚ) * vQ) *
            Polynomial.map (Int.castRingHom ℚ) f.derivative
          = C ((b₁ : ℚ) * (b₂ : ℚ)) *
              (uQ * Polynomial.map (Int.castRingHom ℚ) f +
                vQ * Polynomial.map (Int.castRingHom ℚ) f.derivative) := by
            simp only [map_mul]
            ring
      _ = C ((b₁ : ℚ) * (b₂ : ℚ)) * 1 := by rw [huvQ]
      _ = C ((Int.castRingHom ℚ) (b₁ * b₂)) := by simp
  have hint_eq : (C b₂ * U₀) * f + (C b₁ * V₀) * f.derivative = C (b₁ * b₂) :=
    Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hmap_eq
  set d : ℤ := b₁ * b₂
  have hd_ne : d ≠ 0 := mul_ne_zero hb₁_ne hb₂_ne
  have hΔ_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd_ne
  rcases lt_trichotomy d 0 with hneg | h0 | hpos
  · refine ⟨-(C b₂ * U₀), -(C b₁ * V₀), d.natAbs, hΔ_pos, ?_⟩
    have hd_abs : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hneg.le
    rw [hd_abs, Polynomial.C_neg, ← hint_eq]
    ring
  · exact absurd h0 hd_ne
  · refine ⟨C b₂ * U₀, C b₁ * V₀, d.natAbs, hΔ_pos, ?_⟩
    have hd_abs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos.le
    rw [hd_abs, hint_eq]

/-- Valuation separation for roots modulo `p ^ k`: if `U * f + V * f' = C Δ` (`1 ≤ Δ`),
`e = padicValNat p Δ`, and `k ≥ 2 * e + 1`, any two roots `x, y` modulo `p ^ k` congruent
modulo `p ^ (e + 1)` are congruent modulo `p ^ (k - e)`. -/
theorem hensel_congr_of_eval_dvd {f U V : ℤ[X]} {Δ p k : ℕ} (hΔ : 1 ≤ Δ) (hp : p.Prime)
    (hbez : U * f + V * f.derivative = C (Δ : ℤ))
    (_hk : 2 * padicValNat p Δ + 1 ≤ k) {x y : ℤ}
    (hx : ((p ^ k : ℕ) : ℤ) ∣ f.eval x) (hy : ((p ^ k : ℕ) : ℤ) ∣ f.eval y)
    (hcongr : ((p ^ (padicValNat p Δ + 1) : ℕ) : ℤ) ∣ (y - x)) :
    ((p ^ (k - padicValNat p Δ) : ℕ) : ℤ) ∣ (y - x) := by
  have _ : Fact p.Prime := ⟨hp⟩
  set e : ℕ := padicValNat p Δ
  by_contra hnot_dvd
  set h : ℤ := y - x
  set m : ℕ := h.natAbs
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hh0 : h = 0 := Int.natAbs_eq_zero.mp hm0
    exact hnot_dvd (hh0 ▸ dvd_zero _)
  have hm_dvd_e1 : p ^ (e + 1) ∣ m := Int.natCast_dvd.mp hcongr
  have hm_not_ke : ¬ (p ^ (k - e) ∣ m) := fun hdv ↦ hnot_dvd (Int.natCast_dvd.mpr hdv)
  set v : ℕ := padicValNat p m
  have hv_ge : e + 1 ≤ v := (padicValNat_dvd_iff_le hm_ne).mp hm_dvd_e1
  have hv_lt : v < k - e := not_le.mp (mt (padicValNat_dvd_iff_le hm_ne).mpr hm_not_ke)
  have hve_le_2v : v + e + 1 ≤ 2 * v := by omega
  have hve_le_k : v + e + 1 ≤ k := by omega
  have hpv_dvd_h : ((p ^ v : ℕ) : ℤ) ∣ h :=
    Int.natCast_dvd.mpr ((padicValNat_dvd_iff_le hm_ne).mpr (le_refl v))
  have hp2v_dvd_h2 : ((p ^ (2 * v) : ℕ) : ℤ) ∣ h ^ 2 := by
    rw [two_mul, pow_add, Nat.cast_mul, sq]
    exact mul_dvd_mul hpv_dvd_h hpv_dvd_h
  have hpve_dvd_h2 : ((p ^ (v + e + 1) : ℕ) : ℤ) ∣ h ^ 2 :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hve_le_2v)) hp2v_dvd_h2
  have htaylor : h ^ 2 ∣ (f.eval y - f.eval x - f.derivative.eval x * h) := by
    have hy_eq : y = x + h := by dsimp [h]; ring
    rw [hy_eq]
    exact eval_add_sub_eval_sub_derivative_mul_dvd f x h
  have hpve_dvd_rem : ((p ^ (v + e + 1) : ℕ) : ℤ) ∣
      (f.eval y - f.eval x - f.derivative.eval x * h) :=
    dvd_trans hpve_dvd_h2 htaylor
  have hpve_dvd_fx : ((p ^ (v + e + 1) : ℕ) : ℤ) ∣ f.eval x :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hve_le_k)) hx
  have hpve_dvd_fy : ((p ^ (v + e + 1) : ℕ) : ℤ) ∣ f.eval y :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hve_le_k)) hy
  have hpve_dvd_fdiff : ((p ^ (v + e + 1) : ℕ) : ℤ) ∣ (f.eval y - f.eval x) :=
    dvd_sub hpve_dvd_fy hpve_dvd_fx
  have hpve_dvd_der_h : ((p ^ (v + e + 1) : ℕ) : ℤ) ∣ f.derivative.eval x * h := by
    have heq : f.derivative.eval x * h =
        (f.eval y - f.eval x) - (f.eval y - f.eval x - f.derivative.eval x * h) := by ring
    rw [heq]
    exact dvd_sub hpve_dvd_fdiff hpve_dvd_rem
  have hbez_eval : U.eval x * f.eval x + V.eval x * f.derivative.eval x = (Δ : ℤ) := by
    have hev := congr_arg (Polynomial.eval x) hbez
    simpa only [eval_add, eval_mul, eval_C] using hev
  have hpve_dvd_Δh : ((p ^ (v + e + 1) : ℕ) : ℤ) ∣ (Δ : ℤ) * h := by
    have heq : (Δ : ℤ) * h =
        (U.eval x * h) * f.eval x + V.eval x * (f.derivative.eval x * h) := by
      rw [← hbez_eval]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right hpve_dvd_fx _) (dvd_mul_of_dvd_right hpve_dvd_der_h _)
  have hpve_dvd_nat : p ^ (v + e + 1) ∣ Δ * m := by
    have hdvd_abs := Int.natCast_dvd.mp hpve_dvd_Δh
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_abs
  have hval_le : v + e + 1 ≤ padicValNat p (Δ * m) :=
    (padicValNat_dvd_iff_le (mul_ne_zero (by omega) hm_ne)).mp hpve_dvd_nat
  rw [padicValNat.mul (by omega) hm_ne] at hval_le
  change v + e + 1 ≤ e + v at hval_le
  omega

@[simp]
theorem modRootCount_one (f : ℤ[X]) : modRootCount f 1 = 1 := by
  simp [modRootCount]

/-- Every primitive polynomial `f : ℤ[X]` reduces to a nonzero polynomial modulo every prime `p`,
so `modRootCount f p ≤ f.natDegree` for ALL primes `p`. -/
theorem modRootCount_prime_le_natDegree {f : ℤ[X]} (hf_prim : f.IsPrimitive)
    {p : ℕ} (hp : p.Prime) :
    modRootCount f p ≤ f.natDegree := by
  have _ : Fact p.Prime := ⟨hp⟩
  let fp : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have hfp_ne : fp ≠ 0 := by
    intro h0
    have hdvd_p : C (p : ℤ) ∣ f := by
      let q : ℤ[X] := ∑ i ∈ f.support, Polynomial.monomial i (f.coeff i / (p : ℤ))
      refine ⟨q, Polynomial.ext fun n ↦ ?_⟩
      have hcoeff0 : ((f.coeff n : ℤ) : ZMod p) = 0 := by
        have hc := congr_arg (fun P : (ZMod p)[X] ↦ P.coeff n) h0
        simpa [fp] using hc
      have hp_dvd_cn : (p : ℤ) ∣ f.coeff n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcoeff0
      rw [Polynomial.coeff_C_mul]
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
        Polynomial.mem_support_iff]
      by_cases hcn : f.coeff n = 0
      · simp [hcn]
      · simp [hcn, Int.mul_ediv_cancel' hp_dvd_cn]
    have hunit_Z : IsUnit (p : ℤ) := hf_prim (p : ℤ) hdvd_p
    rcases Int.isUnit_iff.mp hunit_Z with h1 | hm1 <;> linarith [hp.two_le]
  -- Inject `{r ∈ range p | p ∣ f.eval r}` into `fp.roots.toFinset` via `r ↦ (r : ZMod p)`
  have hle_roots : modRootCount f p ≤ fp.roots.toFinset.card := by
    dsimp [modRootCount]
    refine Finset.card_le_card_of_injOn (fun r : ℕ ↦ (r : ZMod p)) ?_ ?_
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hfp_ne,
        Polynomial.IsRoot.def, Polynomial.eval_map]
      have hev : Polynomial.eval₂ (Int.castRingHom (ZMod p)) (r : ZMod p) f =
          ((f.eval (r : ℤ) : ℤ) : ZMod p) := by
        have hcast : (r : ZMod p) = ((r : ℤ) : ZMod p) := by simp
        rw [hcast]
        exact (Polynomial.hom_eval₂ f (Int.castRingHom ℤ) (Int.castRingHom (ZMod p)) (r : ℤ)).symm
      rw [hev]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr.2
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      have hv := congr_arg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hr₁.1, ZMod.val_natCast_of_lt hr₂.1] at hv
  exact le_trans hle_roots
    (le_trans (Multiset.toFinset_card_le _)
      (le_trans (Polynomial.card_roots' fp) Polynomial.natDegree_map_le))

/-- Uniform prime-power root bound for any non-constant irreducible polynomial `f : ℤ[X]`:
there exists `C_ρ ≥ 1` such that `modRootCount f (p ^ k) ≤ C_ρ` for all primes `p` and `k : ℕ`. -/
theorem exists_modRootCount_prime_pow_bound (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0)
    (hf_irr : Irreducible f) :
    ∃ C_ρ : ℕ, 1 ≤ C_ρ ∧ ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, modRootCount f (p ^ k) ≤ C_ρ := by
  have hf_prim : f.IsPrimitive := hf_irr.isPrimitive hf_deg
  obtain ⟨U, V, Δ, hΔ_pos, hbez⟩ := exists_bezout_int_of_irreducible f hf_deg hf_irr
  refine ⟨max f.natDegree (Δ ^ 3) + 1, by omega, ?_⟩
  intro p hp k
  have _ : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [pow_zero, modRootCount_one]
    omega
  set e : ℕ := padicValNat p Δ
  -- Helper when `e ≥ 1`: `p ^ (2 * e + 1) ≤ Δ ^ 3`
  have hpe_cube : 1 ≤ e → p ^ (2 * e + 1) ≤ Δ ^ 3 := by
    intro he1
    have hpe_dvd : p ^ e ∣ Δ := (padicValNat_dvd_iff_le (by omega)).mpr (le_refl e)
    have hpe_le : p ^ e ≤ Δ := Nat.le_of_dvd hΔ_pos hpe_dvd
    have h2e1_le : 2 * e + 1 ≤ 3 * e := by omega
    calc
      p ^ (2 * e + 1) ≤ p ^ (3 * e) := Nat.pow_le_pow_right hp.pos h2e1_le
      _ = (p ^ e) ^ 3 := by rw [mul_comm 3 e, pow_mul]
      _ ≤ Δ ^ 3 := Nat.pow_le_pow_left hpe_le 3
  by_cases hk_small : k < 2 * e + 1
  · -- Then `e ≥ 1` (since `k ≥ 1`), so `modRootCount f (p ^ k) ≤ p ^ k ≤ p ^ (2 * e + 1) ≤ Δ ^ 3`
    have he1 : 1 ≤ e := by omega
    have htriv : modRootCount f (p ^ k) ≤ p ^ k := by
      dsimp [modRootCount]
      refine le_trans (Finset.card_filter_le _ _) ?_
      simp
    have hpk_le : p ^ k ≤ Δ ^ 3 :=
      le_trans (Nat.pow_le_pow_right hp.pos (by omega : k ≤ 2 * e + 1)) (hpe_cube he1)
    exact le_trans htriv (by omega)
  · push Not at hk_small
    rcases Nat.eq_zero_or_pos e with he0 | he_pos
    · -- `e = 0`: `r ↦ r % p` injects roots mod `p ^ k` into roots mod `p`!
      have he_eq : padicValNat p Δ = 0 := he0
      have hle_p : modRootCount f (p ^ k) ≤ modRootCount f p := by
        dsimp [modRootCount]
        refine Finset.card_le_card_of_injOn (fun r : ℕ ↦ r % p) ?_ ?_
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
          refine ⟨Nat.mod_lt r hp.pos, ?_⟩
          have hp_dvd_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (dvd_pow_self p hk_pos.ne')
          have hp_dvd_fy : (p : ℤ) ∣ f.eval (r : ℤ) := dvd_trans hp_dvd_pk hr.2
          rw [Int.natCast_emod]
          exact (dvd_eval_mod_iff f (r : ℤ)).mpr hp_dvd_fy
        · intro r₁ hr₁ r₂ hr₂ hmod
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
          have hcongr1 : ((p ^ (padicValNat p Δ + 1) : ℕ) : ℤ) ∣ ((r₂ : ℤ) - (r₁ : ℤ)) := by
            rw [he_eq, zero_add, pow_one]
            refine Int.dvd_of_emod_eq_zero ?_
            dsimp at hmod
            rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hmod, sub_self, Int.zero_emod]
          have hcongr_k := hensel_congr_of_eval_dvd hΔ_pos hp hbez hk_small hr₁.2 hr₂.2 hcongr1
          rw [he_eq, Nat.sub_zero] at hcongr_k
          obtain ⟨c, hc⟩ := hcongr_k
          have hc0 : c = 0 := by
            have h1 : (r₁ : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast hr₁.1
            have h2 : (r₂ : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast hr₂.1
            nlinarith
          rw [hc0, mul_zero] at hc
          omega
      exact le_trans hle_p (le_trans (modRootCount_prime_le_natDegree hf_prim hp) (by omega))
    · -- `e ≥ 1`: `r ↦ (r % p^(e+1), r / p^(k-e))` injects into `range (p^(e+1)) ×ˢ range (p^e)`!
      let A : ℕ := p ^ (e + 1)
      let B_step : ℕ := p ^ (k - e)
      have hA_pos : 0 < A := pow_pos hp.pos (e + 1)
      have hB_pos : 0 < B_step := pow_pos hp.pos (k - e)
      have hle_prod : modRootCount f (p ^ k) ≤ p ^ (2 * e + 1) := by
        have hcard_box : #(Finset.range A ×ˢ Finset.range (p ^ e)) = p ^ (2 * e + 1) := by
          rw [Finset.card_product, Finset.card_range, Finset.card_range]
          dsimp [A]
          rw [← pow_add]
          congr 1
          omega
        rw [← hcard_box]
        dsimp [modRootCount]
        refine Finset.card_le_card_of_injOn (fun r : ℕ ↦ (r % A, r / B_step)) ?_ ?_
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          refine ⟨Nat.mod_lt r hA_pos, ?_⟩
          have hmul_pk : p ^ k = (p ^ e) * B_step := by
            dsimp [B_step]
            rw [← pow_add, Nat.add_sub_of_le (by omega : e ≤ k)]
          exact (Nat.div_lt_iff_lt_mul hB_pos).mpr (hmul_pk ▸ hr.1)
        · intro r₁ hr₁ r₂ hr₂ hpair
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
          rcases Prod.mk.inj hpair with ⟨hmod, hdiv⟩
          have hcongr1 : ((A : ℕ) : ℤ) ∣ ((r₂ : ℤ) - (r₁ : ℤ)) := by
            refine Int.dvd_of_emod_eq_zero ?_
            rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hmod, sub_self, Int.zero_emod]
          have hcongr_B : ((B_step : ℕ) : ℤ) ∣ ((r₂ : ℤ) - (r₁ : ℤ)) :=
            hensel_congr_of_eval_dvd hΔ_pos hp hbez hk_small hr₁.2 hr₂.2 hcongr1
          have hr₁_eq : B_step * (r₁ / B_step) + r₁ % B_step = r₁ := Nat.div_add_mod r₁ B_step
          have hr₂_eq : B_step * (r₂ / B_step) + r₂ % B_step = r₂ := Nat.div_add_mod r₂ B_step
          have hr₁_lt : r₁ % B_step < B_step := Nat.mod_lt r₁ hB_pos
          have hr₂_lt : r₂ % B_step < B_step := Nat.mod_lt r₂ hB_pos
          rw [hdiv] at hr₁_eq
          obtain ⟨c, hc⟩ := hcongr_B
          have hdiff_lt : - (B_step : ℤ) < (r₂ : ℤ) - (r₁ : ℤ) ∧
              (r₂ : ℤ) - (r₁ : ℤ) < (B_step : ℤ) := by
            have h1Z : (B_step : ℤ) * ((r₂ / B_step : ℕ) : ℤ) + ((r₁ % B_step : ℕ) : ℤ) = (r₁ : ℤ) := by
              exact_mod_cast hr₁_eq
            have h2Z : (B_step : ℤ) * ((r₂ / B_step : ℕ) : ℤ) + ((r₂ % B_step : ℕ) : ℤ) = (r₂ : ℤ) := by
              exact_mod_cast hr₂_eq
            have hl1 : ((r₁ % B_step : ℕ) : ℤ) < (B_step : ℤ) := by exact_mod_cast hr₁_lt
            have hl2 : ((r₂ % B_step : ℕ) : ℤ) < (B_step : ℤ) := by exact_mod_cast hr₂_lt
            have hn1 : (0 : ℤ) ≤ ((r₁ % B_step : ℕ) : ℤ) := Nat.cast_nonneg _
            have hn2 : (0 : ℤ) ≤ ((r₂ % B_step : ℕ) : ℤ) := Nat.cast_nonneg _
            exact ⟨by linarith, by linarith⟩
          have hc0 : c = 0 := by nlinarith [hdiff_lt.1, hdiff_lt.2]
          rw [hc0, mul_zero] at hc
          omega
      exact le_trans hle_prod (le_trans (hpe_cube he_pos) (by omega))

/- Section 2: Number field `AdjoinRoot f_ℚ`, integral normalization, and Kummer–Dedekind prime match -/

/-- `NumberField` structure on `AdjoinRoot (f.map (Int.castRingHom ℚ))` together with an integral
generator `θ : 𝓞 K` (`minpoly ℤ θ = f.integralNormalization`, `exponent θ ≠ 0`) and prime-level
root/ideal-norm agreement away from `M_bad = f.leadingCoeff.natAbs * exponent θ`. -/
theorem exists_numberField_prime_match (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0)
    (hf_irr : Irreducible f) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (M_bad : ℕ),
      Module.finrank ℚ K = f.natDegree ∧ 1 ≤ M_bad ∧
        ∀ {p : ℕ}, p.Prime → ¬ (p ∣ M_bad) →
          (modRootCount f p : ℤ) = idealNormArith K p := by
  have hf_prim : f.IsPrimitive := hf_irr.isPrimitive hf_deg
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  have hf_deg_pos : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr hf_deg
  set f_Q : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hf_Q_irr : Irreducible f_Q :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim).mp hf_irr
  have _ : Fact (Irreducible f_Q) := ⟨hf_Q_irr⟩
  let K : Type := AdjoinRoot f_Q
  have hf_Q_ne : f_Q ≠ 0 := hf_Q_irr.ne_zero
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis hf_Q_ne
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hfd : FiniteDimensional ℚ K := pb.finite
  have _ : NumberField K := { to_charZero := hchar, to_finiteDimensional := hfd }
  have hfinrank : Module.finrank ℚ K = f.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim hf_Q_ne]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  -- Construct `θ_K = f.leadingCoeff * root ∈ K`, which is integral over `ℤ` via `integralNormalization`
  let a : ℤ := f.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  let r_K : K := AdjoinRoot.root f_Q
  have hr_aeval : Polynomial.aeval r_K f = 0 := by
    rw [Polynomial.aeval_def]
    have halg : algebraMap ℤ K = (AdjoinRoot.of f_Q).comp (Int.castRingHom ℚ) :=
      RingHom.ext fun z ↦ by simp
    rw [halg, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root f_Q
  let P_int : ℤ[X] := f.integralNormalization
  have hP_monic : P_int.Monic := Polynomial.monic_integralNormalization hf_ne
  have hP_deg : P_int.natDegree = f.natDegree := Polynomial.natDegree_integralNormalization
  let θ_K : K := (algebraMap ℤ K a) * r_K
  have hθ_aeval : Polynomial.aeval θ_K P_int = 0 :=
    Polynomial.integralNormalization_aeval_eq_zero hr_aeval fun x hx ↦
      (FaithfulSMul.algebraMap_injective ℤ K) (by simpa using hx)
  have hθ_int : IsIntegral ℤ θ_K := ⟨P_int, hP_monic, hθ_aeval⟩
  let θ : 𝓞 K := ⟨θ_K, hθ_int⟩
  have hθ_coe : (θ : K) = θ_K := rfl
  -- Show `Algebra.adjoin ℚ {(θ : K)} = ⊤`
  have hadjoin_Q : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    rw [eq_top_iff, ← pb.adjoin_gen_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hgen : pb.gen = ((a : ℚ)⁻¹ : ℚ) • (θ : K) := by
      have haK_ne : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
      rw [AdjoinRoot.powerBasis_gen hf_Q_ne, hθ_coe]
      dsimp [θ_K, r_K]
      rw [Algebra.smul_def, map_inv₀, map_intCast, eq_intCast,
        inv_mul_cancel_left₀ haK_ne]
    rw [hgen]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ (θ : K)) _
  -- Deduce `minpoly ℤ θ = P_int` by comparing monic polynomials over `ℚ`
  have hminpoly_eq : minpoly ℤ θ = P_int := by
    have hmin_Q_θK : minpoly ℚ (θ : K) = Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ θ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral
    have hP_Q_monic : (P_int.map (algebraMap ℤ ℚ)).Monic := hP_monic.map (algebraMap ℤ ℚ)
    have hP_Q_aeval : Polynomial.aeval (θ : K) (P_int.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      exact hθ_aeval
    have hdvd_Q : minpoly ℚ (θ : K) ∣ P_int.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ (θ : K) hP_Q_aeval
    have hdeg_minQ : (minpoly ℚ (θ : K)).natDegree = f.natDegree := by
      let pb_θ := Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K))
      have hadj_dim : Module.finrank ℚ ↥(Algebra.adjoin ℚ {(θ : K)}) =
          (minpoly ℚ (θ : K)).natDegree := by
        rw [PowerBasis.finrank pb_θ, Algebra.adjoin.powerBasis'_dim]
      rw [hadjoin_Q, LinearEquiv.finrank_eq Subalgebra.topEquiv.toLinearEquiv, hfinrank] at hadj_dim
      exact hadj_dim.symm
    have hdeg_PQ : (P_int.map (algebraMap ℤ ℚ)).natDegree ≤ (minpoly ℚ (θ : K)).natDegree := by
      rw [hdeg_minQ, ← hP_deg]
      exact Polynomial.natDegree_map_le
    have heq_Q : P_int.map (algebraMap ℤ ℚ) = Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ θ) := by
      rw [← hmin_Q_θK]
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic (Algebra.IsIntegral.isIntegral (θ : K))) hP_Q_monic hdvd_Q hdeg_PQ
    exact (Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective heq_Q).symm
  -- Show `RingOfIntegers.exponent θ ≠ 0` by clearing denominators on a finite `ℤ`-generating set of `𝓞 K`
  have hexp_ne : RingOfIntegers.exponent θ ≠ 0 := by
    -- For every `z : 𝓞 K`, some positive integer multiple `(d : 𝓞 K) * z` lies in `Algebra.adjoin ℤ {θ}`
    have hclear_elem : ∀ z : 𝓞 K, ∃ d : ℕ, 1 ≤ d ∧ (d : 𝓞 K) * z ∈ Algebra.adjoin ℤ {θ} := by
      intro z
      have hz_mem : (z : K) ∈ Algebra.adjoin ℚ {(θ : K)} := by rw [hadjoin_Q]; trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hz_mem
      obtain ⟨P, hP⟩ := hz_mem
      obtain ⟨b, hb_mem, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
      set Q : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
      have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
      have haev_Q : ((aeval θ Q : 𝓞 K) : K) = (b : K) * (z : K) := by
        have h1 : ((aeval θ Q : 𝓞 K) : K) = aeval (θ : K) (Q.map (algebraMap ℤ ℚ)) := by
          rw [Polynomial.aeval_map_algebraMap]
          exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K) θ Q).symm
        change (aeval (θ : K)) P = (z : K) at hP
        rw [h1, hb, map_zsmul, hP, zsmul_eq_mul]
      have hbz : (b : 𝓞 K) * z = aeval θ Q := by
        apply FaithfulSMul.algebraMap_injective (𝓞 K) K
        simpa [map_mul] using haev_Q.symm
      have haev_mem : aeval θ Q ∈ Algebra.adjoin ℤ {θ} := by
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨Q, rfl⟩
      refine ⟨b.natAbs, Int.natAbs_pos.mpr hb_ne, ?_⟩
      rcases lt_trichotomy b 0 with hneg | h0 | hpos
      · have habsZ : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hneg.le
        have hcast : ((b.natAbs : ℕ) : 𝓞 K) = -(b : 𝓞 K) := by
          simpa using congr_arg (algebraMap ℤ (𝓞 K)) habsZ
        rw [hcast, neg_mul, hbz]
        exact Subalgebra.neg_mem _ haev_mem
      · exact absurd h0 hb_ne
      · have habsZ : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hpos.le
        have hcast : ((b.natAbs : ℕ) : 𝓞 K) = (b : 𝓞 K) := by
          simpa using congr_arg (algebraMap ℤ (𝓞 K)) habsZ
        rw [hcast, hbz]
        exact haev_mem
    choose d_fn hd_pos hd_mem using hclear_elem
    obtain ⟨S_gen, hS_gen⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)
    let D : ℕ := ∏ g ∈ S_gen, d_fn g
    have hD_pos : 1 ≤ D :=
      Nat.one_le_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun g _ ↦ Nat.pos_iff_ne_zero.mp (hd_pos g))
    have hD_cond : (D : 𝓞 K) ∈ conductor ℤ θ := by
      rw [mem_conductor_iff]
      intro z
      have hz_top : z ∈ (⊤ : Submodule ℤ (𝓞 K)) := trivial
      rw [← hS_gen] at hz_top
      refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Subalgebra.add_mem _ hx hy)
        (fun r x _ hx ↦ by
          rw [ Algebra.smul_def, ← mul_assoc, mul_comm (D : 𝓞 K), mul_assoc ]
          exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) hx) hz_top
      obtain ⟨Q_prod, hQ_prod⟩ := Finset.dvd_prod_of_mem d_fn hg
      have hcast_D : (D : 𝓞 K) * g = (Q_prod : 𝓞 K) * ((d_fn g : 𝓞 K) * g) := by
        dsimp [D]
        rw [hQ_prod]; push_cast; ring
      rw [hcast_D]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (Q_prod : ℤ)) (hd_mem g)
    rw [RingOfIntegers.exponent]
    refine mt Ideal.absNorm_eq_zero_iff.mp ?_
    intro hbot
    have hD_in_under : (D : ℤ) ∈ Ideal.under ℤ (conductor ℤ θ) := by
      rw [Ideal.mem_under]
      simpa using hD_cond
    rw [hbot, Ideal.mem_bot] at hD_in_under
    omega
  -- Set `M_bad = a.natAbs * RingOfIntegers.exponent θ ≥ 1`
  let M_bad : ℕ := a.natAbs * RingOfIntegers.exponent θ
  have hM_bad_pos : 1 ≤ M_bad :=
    Nat.mul_pos (Int.natAbs_pos.mpr ha_ne) (Nat.pos_of_ne_zero hexp_ne)
  refine ⟨K, inferInstance, inferInstance, M_bad, hfinrank, hM_bad_pos, ?_⟩
  intro p hp hp_ndvd
  have _ : Fact p.Prime := ⟨hp⟩
  have hp_ndvd_a : ¬ (p ∣ a.natAbs) := fun h ↦ hp_ndvd (dvd_mul_of_dvd_left h _)
  have hp_ndvd_exp : ¬ (p ∣ RingOfIntegers.exponent θ) := fun h ↦ hp_ndvd (dvd_mul_of_dvd_right h _)
  -- Rewrite `idealNormArith K p` via `idealNormArith_prime_eq` and Kummer–Dedekind
  rw [idealNormArith_prime_eq K (p := p)]
  congr 1
  -- Chain 3 finite bijections:
  -- 1. `{y ∈ Ico 0 p | p ∣ f(y)}` ≃ `{x : ZMod p | f_mod.eval x = 0}`
  -- 2. `{x : ZMod p | f_mod.eval x = 0}` ≃ `{z : ZMod p | P_mod.eval z = 0}` (via `x ↦ a * x`)
  -- 3. `{z : ZMod p | P_mod.eval z = 0}` ≃ `{Q ∈ monicFactorsMod θ p | Q.natDegree = 1}`
  --    ≃ `{P ∈ primesOverFinset (span {p}) (𝓞 K) | P.inertiaDeg ℤ = 1}`
  let f_mod : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  let P_mod : (ZMod p)[X] := (minpoly ℤ θ).map (Int.castRingHom (ZMod p))
  have hP_mod_eq : P_mod = P_int.map (Int.castRingHom (ZMod p)) := by
    dsimp [P_mod]
    rw [hminpoly_eq]
  have hP_mod_monic : P_mod.Monic := by
    rw [hP_mod_eq]
    exact hP_monic.map (Int.castRingHom (ZMod p))
  have hP_mod_ne : P_mod ≠ 0 := hP_mod_monic.ne_zero
  have ha_mod_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    have hdvd_Z : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0
    exact hp_ndvd_a (Int.natCast_dvd.mp hdvd_Z)
  -- Step A: `modRootCount f p = #{x : ZMod p | f_mod.eval x = 0}`
  have hstepA : modRootCount f p = #(Finset.univ.filter fun x : ZMod p ↦ f_mod.eval x = 0) := by
    dsimp [modRootCount]
    refine Finset.card_nbij' (fun r : ℕ ↦ (r : ZMod p)) (fun x : ZMod p ↦ x.val) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hev : f_mod.eval (r : ZMod p) = ((f.eval (r : ℤ) : ℤ) : ZMod p) := by
        have hcast : (r : ZMod p) = ((r : ℤ) : ZMod p) := by simp
        rw [hcast]
        dsimp [f_mod]
        rw [Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ f (Int.castRingHom ℤ) (Int.castRingHom (ZMod p)) (r : ℤ)).symm
      rw [hev]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr.2
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨x.val_lt, ?_⟩
      have hx_cast : ((x.val : ℤ) : ZMod p) = x := by simp
      have hev : ((f.eval (x.val : ℤ) : ℤ) : ZMod p) = f_mod.eval x := by
        rw [← hx_cast]
        dsimp [f_mod]
        rw [Polynomial.eval_map]
        simpa using Polynomial.hom_eval₂ f (Int.castRingHom ℤ) (Int.castRingHom (ZMod p)) (x.val : ℤ)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hev.trans hx.2)
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      exact ZMod.val_natCast_of_lt hr.1
    · intro x _
      simp
  -- Step B: `#{x : ZMod p | f_mod.eval x = 0} = #{z : ZMod p | P_mod.eval z = 0}` via `x ↦ a * x`
  have hstepB : #(Finset.univ.filter fun x : ZMod p ↦ f_mod.eval x = 0) =
      #(Finset.univ.filter fun z : ZMod p ↦ P_mod.eval z = 0) := by
    refine Finset.card_nbij' (fun x : ZMod p ↦ (a : ZMod p) * x)
      (fun z : ZMod p ↦ (a : ZMod p)⁻¹ * z) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hP_mod_eq]
      dsimp [P_int]
      rw [Polynomial.eval_map]
      change Polynomial.eval₂ (Int.castRingHom (ZMod p))
        ((Int.castRingHom (ZMod p) f.leadingCoeff) * x) f.integralNormalization = 0
      rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul hf_deg_pos,
        ← Polynomial.eval_map, show f.map (Int.castRingHom (ZMod p)) = f_mod from rfl,
        hx.2, mul_zero]
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hkey : P_mod.eval ((a : ZMod p) * ((a : ZMod p)⁻¹ * z)) =
          (a : ZMod p) ^ (f.natDegree - 1) * f_mod.eval ((a : ZMod p)⁻¹ * z) := by
        rw [hP_mod_eq]
        dsimp [P_int, f_mod]
        rw [Polynomial.eval_map, Polynomial.eval_map]
        exact Polynomial.integralNormalization_eval₂_leadingCoeff_mul hf_deg_pos
          (Int.castRingHom (ZMod p)) ((a : ZMod p)⁻¹ * z)
      rw [← mul_assoc, mul_inv_cancel₀ ha_mod_ne, one_mul, hz.2] at hkey
      exact (mul_eq_zero.mp hkey.symm).resolve_left (pow_ne_zero _ ha_mod_ne)
    · intro x _
      dsimp
      rw [← mul_assoc, inv_mul_cancel₀ ha_mod_ne, one_mul]
    · intro z _
      dsimp
      rw [← mul_assoc, mul_inv_cancel₀ ha_mod_ne, one_mul]
  -- Step C: `#{z : ZMod p | P_mod.eval z = 0} = #{Q ∈ monicFactorsMod θ p | Q.natDegree = 1}`
  have hstepC : #(Finset.univ.filter fun z : ZMod p ↦ P_mod.eval z = 0) =
      #((RingOfIntegers.monicFactorsMod θ p).filter fun Q ↦ Q.natDegree = 1) := by
    refine Finset.card_nbij' (fun z : ZMod p ↦ X - C z) (fun Q : (ZMod p)[X] ↦ - Q.coeff 0)
      ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, Polynomial.natDegree_X_sub_C z⟩
      rw [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset,
        Polynomial.mem_normalizedFactors_iff hP_mod_ne]
      exact ⟨Polynomial.irreducible_X_sub_C z, Polynomial.monic_X_sub_C z,
        Polynomial.dvd_iff_isRoot.mpr hz.2⟩
    · intro Q hQ
      rw [Finset.mem_coe, Finset.mem_filter] at hQ
      rcases hQ with ⟨hQ_fac, hQ_deg⟩
      rw [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset,
        Polynomial.mem_normalizedFactors_iff hP_mod_ne] at hQ_fac
      rcases hQ_fac with ⟨_, hQ_monic, hQ_dvd⟩
      have hQ_eq : Q = X - C (- Q.coeff 0) := by
        have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hQ_deg.le
        have hc1 : Q.coeff 1 = 1 := by
          rw [← hQ_deg]
          exact hQ_monic.leadingCoeff
        rw [hc1, map_one, one_mul] at hlin
        simpa [sub_eq_add_neg] using hlin
      rw [hQ_eq] at hQ_dvd
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Polynomial.dvd_iff_isRoot.mp hQ_dvd⟩
    · intro z _
      simp
    · intro Q hQ
      rw [Finset.mem_coe, Finset.mem_filter] at hQ
      rcases hQ with ⟨hQ_fac, hQ_deg⟩
      rw [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset,
        Polynomial.mem_normalizedFactors_iff hP_mod_ne] at hQ_fac
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hQ_deg.le
      have hc1 : Q.coeff 1 = 1 := hQ_deg ▸ hQ_fac.2.1.leadingCoeff
      rw [hc1, map_one, one_mul] at hlin
      simpa [sub_eq_add_neg] using hlin.symm
  -- Step D: `#{Q ∈ monicFactorsMod θ p | Q.natDegree = 1} = #{P ∈ primesOverFinset ... | inertiaDeg = 1}`
  have hstepD : #((RingOfIntegers.monicFactorsMod θ p).filter fun Q ↦ Q.natDegree = 1) =
      #((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).filter
        fun P ↦ P.inertiaDeg ℤ = 1) := by
    have hp_span_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simp [hp.ne_zero]
    let eqv := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_ndvd_exp
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨Q, hQ⟩ ↦
          let hQ_f := Finset.mem_filter.mp hQ
          let P_sub := eqv.symm ⟨Q, hQ_f.1⟩
          ⟨P_sub.1, Finset.mem_filter.mpr
            ⟨(IsDedekindDomain.mem_primesOverFinset_iff hp_span_ne (𝓞 K)).mpr P_sub.2,
              (NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
                hp_ndvd_exp hQ_f.1).trans hQ_f.2⟩⟩
        invFun := fun ⟨P, hP⟩ ↦
          let hP_f := Finset.mem_filter.mp hP
          let hover := (IsDedekindDomain.mem_primesOverFinset_iff hp_span_ne (𝓞 K)).mp hP_f.1
          let Q_sub := eqv ⟨P, hover⟩
          ⟨Q_sub.1, Finset.mem_filter.mpr ⟨Q_sub.2, by
            have hdeg := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
              hp_ndvd_exp Q_sub.2
            have hsymm : eqv.symm ⟨Q_sub.1, Q_sub.2⟩ = ⟨P, hover⟩ := eqv.symm_apply_apply ⟨P, hover⟩
            have hsymm_val : (eqv.symm ⟨Q_sub.1, Q_sub.2⟩ : Ideal (𝓞 K)) = P :=
              congr_arg Subtype.val hsymm
            rw [hsymm_val] at hdeg
            exact hdeg.symm.trans hP_f.2⟩⟩
        left_inv := fun ⟨Q, hQ⟩ ↦ by
          ext1
          dsimp
          exact congr_arg Subtype.val (eqv.apply_symm_apply ⟨Q, (Finset.mem_filter.mp hQ).1⟩)
        right_inv := fun ⟨P, hP⟩ ↦ by
          ext1
          dsimp
          have hover := (IsDedekindDomain.mem_primesOverFinset_iff hp_span_ne (𝓞 K)).mp
            (Finset.mem_filter.mp hP).1
          exact congr_arg Subtype.val (eqv.symm_apply_apply ⟨P, hover⟩) }
  exact hstepA.trans (hstepB.trans (hstepC.trans hstepD))

/- Section 3: Multiplicative packaging, Dirichlet perturbation, Euler product & Cesàro asymptotic -/

/-- Arithmetic function `d ↦ modRootCount f d` (`0` at `0`). -/
def modRootArith (f : ℤ[X]) : ArithmeticFunction ℤ where
  toFun d := if d = 0 then 0 else (modRootCount f d : ℤ)
  map_zero' := rfl

theorem modRootArith_apply_of_pos (f : ℤ[X]) {d : ℕ} (hd : 1 ≤ d) :
    modRootArith f d = (modRootCount f d : ℤ) := by
  simp [modRootArith, Nat.ne_of_gt hd]

@[simp]
theorem modRootArith_apply_one (f : ℤ[X]) : modRootArith f 1 = 1 := by
  simp [modRootArith, modRootCount_one]

theorem isMultiplicative_modRootArith (f : ℤ[X]) :
    (modRootArith f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨modRootArith_apply_one f, ?_⟩
  intro m n hm hn hcop
  rw [modRootArith_apply_of_pos f (Nat.pos_of_ne_zero (mul_ne_zero hm hn)),
    modRootArith_apply_of_pos f (Nat.pos_of_ne_zero hm),
    modRootArith_apply_of_pos f (Nat.pos_of_ne_zero hn), ← Nat.cast_mul]
  congr 1
  exact modRootCount_mul_of_coprime f hcop

/-- Polynomial bound `0 ≤ coeff k (geomPolyPowerSeries L) ≤ (k + 1) ^ L.length` for `L : List ℕ`,
giving absolute summability of `∑' k, idealNormArith K (p ^ k) / p ^ k`. -/
theorem coeff_geomPolyPowerSeries_bounds (L : List ℕ) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (geomPolyPowerSeries L) ∧
      PowerSeries.coeff k (geomPolyPowerSeries L) ≤ ((k + 1 : ℕ) ^ L.length : ℤ) := by
  induction L generalizing k with
  | nil =>
    rw [geomPolyPowerSeries]
    by_cases hk : k = 0 <;> simp [hk]
  | cons d tail ih =>
    rw [geomPolyPowerSeries, PowerSeries.coeff_mul]
    constructor
    · refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ?_ (ih x.2).1
      rw [PowerSeries.coeff_mk]
      split_ifs <;> norm_num
    · calc
        ∑ x ∈ antidiagonal k,
            PowerSeries.coeff x.1 (PowerSeries.mk fun m ↦ if d ∣ m then (1 : ℤ) else 0) *
              PowerSeries.coeff x.2 (geomPolyPowerSeries tail)
            ≤ ∑ x ∈ antidiagonal k, ((k + 1 : ℕ) ^ tail.length : ℤ) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hx_sum : x.1 + x.2 = k := mem_antidiagonal.mp hx
              have hx2_le : x.2 + 1 ≤ k + 1 := by omega
              have h1 : PowerSeries.coeff x.1 (PowerSeries.mk fun m ↦ if d ∣ m then (1 : ℤ) else 0) ≤ 1 := by
                rw [PowerSeries.coeff_mk]; split_ifs <;> norm_num
              have h2 : PowerSeries.coeff x.2 (geomPolyPowerSeries tail) ≤
                  ((k + 1 : ℕ) ^ tail.length : ℤ) :=
                le_trans (ih x.2).2 (by exact_mod_cast Nat.pow_le_pow_left hx2_le tail.length)
              have h2_nn := (ih x.2).1
              calc
                PowerSeries.coeff x.1 (PowerSeries.mk fun m ↦ if d ∣ m then (1 : ℤ) else 0) *
                    PowerSeries.coeff x.2 (geomPolyPowerSeries tail)
                    ≤ 1 * PowerSeries.coeff x.2 (geomPolyPowerSeries tail) :=
                      mul_le_mul_of_nonneg_right h1 h2_nn
                _ ≤ ((k + 1 : ℕ) ^ tail.length : ℤ) := by linarith
        _ = ((k + 1 : ℕ) ^ (d :: tail).length : ℤ) := by
              simp [Finset.Nat.card_antidiagonal, pow_succ']

/-- Summability of `k ↦ (idealNormArith K (p ^ k) : ℝ) / (p ^ k : ℝ)` for every prime `p`. -/
theorem summable_idealNormArith_prime_pow_div (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ ↦ (idealNormArith K (p ^ k) : ℝ) / ((p ^ k : ℕ) : ℝ)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, _, _, hL_eq⟩ := idealNormArith_prime_pow_eq_coeff_geom K (p := p)
  have hr_lt : ‖(1 / (p : ℝ))‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    exact div_lt_one (by positivity) |>.mpr (by linarith)
  -- Bound `(k + 1) ^ m ≤ 2 ^ m * (1 + k ^ m)` or sum `∑ c_j k^j r^k`: even simpler, `(k + 1) ≤ 2 ^ k * 1`!
  -- Actually `k + 1 ≤ 2 * (k + 1)` and `Summable (fun k ↦ (k : ℝ) ^ m * r ^ k)` shifted by `1`!
  have hsum_shift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) ^ L.length : ℝ) * (1 / (p : ℝ)) ^ k) := by
    have hbase := summable_pow_mul_geometric_of_norm_lt_one L.length hr_lt
    have hshift := (summable_nat_add_iff 1).mpr hbase
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hmul := hshift.mul_left (p : ℝ)
    refine hmul.congr fun k ↦ ?_
    push_cast
    have hpow : (1 / (p : ℝ)) ^ (k + 1) = (1 / (p : ℝ)) ^ k * (1 / (p : ℝ)) := pow_succ _ _
    rw [hpow]
    field_simp
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum_shift
  · exact div_nonneg (by exact_mod_cast idealNormArith_nonneg K (p ^ k)) (by positivity)
  · rw [hL_eq k, div_eq_mul_inv, Nat.cast_pow, ← inv_pow, ← one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (coeff_geomPolyPowerSeries_bounds L k).2

/-- Elementary inequality `Real.exp (- 2 * t) ≤ 1 - t` for `0 ≤ t ≤ 1 / 2`. -/
theorem exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    Real.exp (- (2 * t)) ≤ 1 - t := by
  rw [Real.exp_neg]
  have hexp_ge : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have hprod_ge : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
  rw [inv_eq_one_div, div_le_iff₀ hexp_pos]
  calc
    1 ≤ (1 - t) * (1 + 2 * t) := hprod_ge
    _ ≤ (1 - t) * Real.exp (2 * t) :=
      mul_le_mul_of_nonneg_left hexp_ge (by linarith)

/-- Absolute summability and strict Euler-product positivity for a multiplicative perturbation
`h : ArithmeticFunction ℤ` satisfying `|h (p ^ k)| ≤ B` everywhere, `h p = 0` away from `M_bad ≥ 1`,
and `(a_K * h) (p ^ k) = ρ (p ^ k)` with `ρ (p ^ 0) = 1`, `0 ≤ ρ (p ^ k) ≤ B`. -/
theorem summable_and_tsum_pos_of_dirichlet_perturbation
    (K : Type*) [Field K] [NumberField K]
    (h ρ : ArithmeticFunction ℤ) (hh_mult : h.IsMultiplicative)
    (hconv : idealNormArith K * h = ρ) (hρ1 : ρ 1 = 1) (hρ_nn : ∀ d : ℕ, 0 ≤ ρ d)
    {B : ℝ} (hB : 1 ≤ B)
    (hh_bound : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, |(h (p ^ k) : ℝ)| ≤ B)
    (hρ_bound : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, (ρ (p ^ k) : ℝ) ≤ B)
    {M_bad : ℕ} (hM_bad : 1 ≤ M_bad)
    (hh_good_prime : ∀ {p : ℕ}, p.Prime → ¬ (p ∣ M_bad) → h p = 0) :
    Summable (fun m : ℕ ↦ ‖(h m : ℝ) / (m : ℝ)‖) ∧
      0 < ∑' m : ℕ, (h m : ℝ) / (m : ℝ) := by
  let φ : ℕ → ℝ := fun m ↦ (h m : ℝ) / (m : ℝ)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ, hh_mult.1]
  have hφ_mul : ∀ {m n : ℕ}, m.Coprime n → φ (m * n) = φ m * φ n := by
    intro m n hcop
    by_cases hm0 : m = 0
    · subst hm0; simp [φ]
    by_cases hn0 : n = 0
    · subst hn0; simp [φ]
    dsimp [φ]
    rw [hh_mult.2 hcop, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]
  -- Prime-power geometric summability and bounds for `‖φ (p ^ n)‖`
  have hprime_sum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖φ (p ^ n)‖) := by
    intro p hp
    have hr_lt : (1 / (p : ℝ)) < 1 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      exact (div_lt_one (by positivity)).mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left B)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    change ‖(h (p ^ n) : ℝ) / ((p ^ n : ℕ) : ℝ)‖ ≤ B * (1 / (p : ℝ)) ^ n
    rw [Real.norm_eq_abs, abs_div, Nat.cast_pow, abs_of_pos (pow_pos hp_pos n),
      div_eq_mul_inv, ← inv_pow, ← one_div]
    exact mul_le_mul_of_nonneg_right (hh_bound hp n) (by positivity)
  -- Explicit bound on `∑' n, ‖φ (p ^ n)‖`: `≤ 1 + 2 * B` for all `p`, and `≤ 1 + 2 * B / p ^ 2` for `p ∤ M_bad`
  have htail_bad : ∀ {p : ℕ}, p.Prime → ∑' n : ℕ, ‖φ (p ^ n)‖ ≤ 1 + 2 * B := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hr_lt : (1 / 2 : ℝ) < 1 := by norm_num
    have hgeom : Summable (fun n : ℕ ↦ B * (1 / 2 : ℝ) ^ (n + 1)) := by
      exact ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by positivity) hr_lt)).mul_left B
    rw [(hprime_sum hp).tsum_eq_zero_add]
    have h0 : ‖φ (p ^ 0)‖ = 1 := by simp [hφ1]
    have hle_geom : ∑' n : ℕ, ‖φ (p ^ (n + 1))‖ ≤ ∑' n : ℕ, B * (1 / 2 : ℝ) ^ (n + 1) := by
      refine ((summable_nat_add_iff 1).mpr (hprime_sum hp)).tsum_le_tsum (fun n ↦ ?_) hgeom
      change ‖(h (p ^ (n + 1)) : ℝ) / ((p ^ (n + 1) : ℕ) : ℝ)‖ ≤ B * (1 / 2 : ℝ) ^ (n + 1)
      rw [Real.norm_eq_abs, abs_div, Nat.cast_pow, abs_of_pos (pow_pos hp_pos (n + 1)),
        div_eq_mul_inv, ← inv_pow, ← one_div]
      refine mul_le_mul (hh_bound hp (n + 1)) ?_ (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (one_div_le_one_div_of_le (by norm_num) hp2) (n + 1)
    have hval_geom : ∑' n : ℕ, B * (1 / 2 : ℝ) ^ (n + 1) = B := by
      have hrew : (fun n : ℕ ↦ B * (1 / 2 : ℝ) ^ (n + 1)) =
          fun n : ℕ ↦ (B / 2) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [pow_succ]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
      ring
    linarith [h0, hle_geom, hval_geom, hB]
  have htail_good : ∀ {p : ℕ}, p.Prime → ¬ (p ∣ M_bad) →
      ∑' n : ℕ, ‖φ (p ^ n)‖ ≤ 1 + 2 * B / (p : ℝ) ^ 2 ∧
        ∑' n : ℕ, ‖φ (p ^ (n + 1))‖ ≤ 2 * B / (p : ℝ) ^ 2 := by
    intro p hp hp_good
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hr_lt : (1 / (p : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h1_sum := (summable_nat_add_iff 1).mpr (hprime_sum hp)
    have h2_sum := (summable_nat_add_iff 2).mpr (hprime_sum hp)
    have hp1_zero : ‖φ (p ^ 1)‖ = 0 := by simp [φ, hh_good_prime hp hp_good]
    have hshift1 : ∑' n : ℕ, ‖φ (p ^ (n + 1))‖ = ∑' n : ℕ, ‖φ (p ^ (n + 2))‖ := by
      rw [h1_sum.tsum_eq_zero_add, zero_add, hp1_zero, zero_add]
    have hgeom2 : Summable (fun n : ℕ ↦ (B / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
    have hle2 : ∑' n : ℕ, ‖φ (p ^ (n + 2))‖ ≤
        ∑' n : ℕ, (B / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ n := by
      refine h2_sum.tsum_le_tsum (fun n ↦ ?_) hgeom2
      change ‖(h (p ^ (n + 2)) : ℝ) / ((p ^ (n + 2) : ℕ) : ℝ)‖ ≤
        (B / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ n
      rw [Real.norm_eq_abs, abs_div, Nat.cast_pow, abs_of_pos (pow_pos hp_pos (n + 2)),
        pow_add (p : ℝ) n 2, mul_comm ((p : ℝ) ^ n), div_mul_eq_div_div,
        div_eq_mul_inv _ ((p : ℝ) ^ n), ← inv_pow, ← one_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (hh_bound hp (n + 2)) (by positivity)
    have hval2 : ∑' n : ℕ, (B / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ n ≤ 2 * B / (p : ℝ) ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
      have h1mr : 1 / 2 ≤ 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      calc
        B / (p : ℝ) ^ 2 * (1 - 1 / (p : ℝ))⁻¹
            ≤ B / (p : ℝ) ^ 2 * ((1 / 2 : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left
                (inv_anti₀ (by norm_num) h1mr) (by positivity)
        _ = 2 * B / (p : ℝ) ^ 2 := by ring
    have htail_le : ∑' n : ℕ, ‖φ (p ^ (n + 1))‖ ≤ 2 * B / (p : ℝ) ^ 2 := by
      linarith [hshift1, hle2, hval2]
    refine ⟨?_, htail_le⟩
    rw [(hprime_sum hp).tsum_eq_zero_add]
    have h0 : ‖φ (p ^ 0)‖ = 1 := by simp [hφ1]
    linarith [h0, htail_le]
  -- Deduce global norm-summability `Summable (fun m ↦ ‖φ m‖)` via `summable_of_sum_le`
  have hζ2_sum : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  let C_bad_prod : ℝ := (1 + 2 * B) ^ M_bad
  let C_good_exp : ℝ := Real.exp (2 * B * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹)
  have hnorm_summable : Summable (fun m : ℕ ↦ ‖φ m‖) := by
    let Ψ : ℕ → ℝ := fun m ↦ ‖φ m‖
    have hΨ1 : Ψ 1 = 1 := by simp [Ψ, hφ1]
    have hΨ_mul : ∀ {m n : ℕ}, m.Coprime n → Ψ (m * n) = Ψ m * Ψ n := fun hcop ↦ by
      simp [Ψ, hφ_mul hcop]
    have hΨ_prime : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖Ψ (p ^ n)‖) := fun hp ↦ by
      simpa [Ψ] using hprime_sum hp
    refine summable_of_sum_le (c := C_bad_prod * C_good_exp) (fun _ ↦ norm_nonneg _) fun u ↦ ?_
    let M : ℕ := u.sup id + 1
    let s : Finset ℕ := Finset.range M
    have hfact := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      hΨ1 hΨ_mul hΨ_prime s
    -- Every `m ∈ u.erase 0` lies in `Nat.factoredNumbers s`
    have hu_le : ∑ m ∈ u, Ψ m ≤ ∑' m : Nat.factoredNumbers s, Ψ m := by
      have hu0 : ∑ m ∈ u, Ψ m = ∑ m ∈ u.erase 0, Ψ m := by
        by_cases h0 : 0 ∈ u
        · rw [← Finset.add_sum_erase _ _ h0]
          simp [Ψ, hφ0]
        · rw [Finset.erase_eq_of_notMem h0]
      rw [hu0]
      have hsub_inj : ∀ m ∈ u.erase 0, m ∈ Nat.factoredNumbers s := by
        intro m hm
        rcases Finset.mem_erase.mp hm with ⟨hm0, hmu⟩
        rw [Nat.mem_factoredNumbers_iff_forall_le]
        refine ⟨hm0, fun p hpm _ _ ↦ Finset.mem_range.mpr ?_⟩
        have hm_sup : m ≤ u.sup id := Finset.le_sup (f := id) hmu
        dsimp [M]
        omega
      let u_sub : Finset (Nat.factoredNumbers s) :=
        (u.erase 0).subtype (· ∈ Nat.factoredNumbers s)
      have hsum_eq : ∑ m ∈ u.erase 0, Ψ m = ∑ x ∈ u_sub, Ψ x.1 := by
        dsimp [u_sub]
        rw [Finset.sum_subtype_of_mem _ hsub_inj]
      rw [hsum_eq]
      exact hfact.2.summable.sum_le_tsum u_sub fun _ _ ↦ norm_nonneg _
    rw [hfact.2.tsum_eq] at hu_le
    -- Bound `∏ p ∈ s with p.Prime, ∑' n, Ψ (p ^ n)` by `C_bad_prod * C_good_exp`
    refine le_trans hu_le ?_
    let P_set := s.filter Nat.Prime
    have hsplit_prod :
        ∏ p ∈ P_set, (∑' n : ℕ, Ψ (p ^ n)) =
          (∏ p ∈ P_set.filter (· ∣ M_bad), ∑' n : ℕ, Ψ (p ^ n)) *
            (∏ p ∈ P_set.filter (fun p ↦ ¬ (p ∣ M_bad)), ∑' n : ℕ, Ψ (p ^ n)) :=
      (Finset.prod_filter_mul_prod_filter_not P_set (· ∣ M_bad) _).symm
    rw [hsplit_prod]
    refine mul_le_mul ?_ ?_
      (Finset.prod_nonneg fun p _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    · -- Bad primes divide `M_bad ≥ 1`, so there are at most `M_bad` of them (each `≤ M_bad`)
      have hcard_bad : #(P_set.filter (· ∣ M_bad)) ≤ M_bad := by
        have hsub : P_set.filter (· ∣ M_bad) ⊆ Finset.Icc 1 M_bad := by
          intro p hp_mem
          rw [Finset.mem_filter, Finset.mem_filter] at hp_mem
          exact Finset.mem_Icc.mpr ⟨hp_mem.1.2.pos, Nat.le_of_dvd hM_bad hp_mem.2⟩
        exact le_trans (Finset.card_le_card hsub) (by simp)
      calc
        ∏ p ∈ P_set.filter (· ∣ M_bad), ∑' n : ℕ, Ψ (p ^ n)
            ≤ ∏ _p ∈ P_set.filter (· ∣ M_bad), (1 + 2 * B) := by
              refine Finset.prod_le_prod (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
                fun p hp_mem ↦ htail_bad (Finset.mem_filter.mp (Finset.mem_filter.mp hp_mem).1).2
        _ = (1 + 2 * B) ^ #(P_set.filter (· ∣ M_bad)) := by rw [Finset.prod_const]
        _ ≤ (1 + 2 * B) ^ M_bad := pow_le_pow_right₀ (by linarith) hcard_bad
    · -- Good primes satisfy `∑' n, Ψ (p ^ n) ≤ exp (2 * B / p ^ 2)`
      calc
        ∏ p ∈ P_set.filter (fun p ↦ ¬ (p ∣ M_bad)), ∑' n : ℕ, Ψ (p ^ n)
            ≤ ∏ p ∈ P_set.filter (fun p ↦ ¬ (p ∣ M_bad)), Real.exp (2 * B / (p : ℝ) ^ 2) := by
              refine Finset.prod_le_prod (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
                fun p hp_mem ↦ ?_
              rcases Finset.mem_filter.mp hp_mem with ⟨hp_P, hp_good⟩
              have hp : p.Prime := (Finset.mem_filter.mp hp_P).2
              exact le_trans (htail_good hp hp_good).1
                (by linarith [Real.add_one_le_exp (2 * B / (p : ℝ) ^ 2)])
        _ = Real.exp (∑ p ∈ P_set.filter (fun p ↦ ¬ (p ∣ M_bad)), 2 * B / (p : ℝ) ^ 2) :=
              (Real.exp_sum _ _).symm
        _ ≤ Real.exp (2 * B * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) := by
              refine Real.exp_le_exp.mpr ?_
              have hrew : ∑ p ∈ P_set.filter (fun p ↦ ¬ (p ∣ M_bad)), 2 * B / (p : ℝ) ^ 2 =
                  2 * B * ∑ p ∈ P_set.filter (fun p ↦ ¬ (p ∣ M_bad)), ((p : ℝ) ^ 2)⁻¹ := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
              rw [hrew]
              exact mul_le_mul_of_nonneg_left
                (hζ2_sum.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
  refine ⟨hnorm_summable, ?_⟩
  -- Prove `E_p := ∑' e, φ (p ^ e) > 0` for EVERY prime `p`, and `E_p ≥ exp (- 4 * B / p ^ 2)` for `p ≥ P_0`
  have hEp_pos : ∀ {p : ℕ}, p.Prime → 0 < ∑' e : ℕ, φ (p ^ e) := by
    intro p hp
    have ha_sum := summable_idealNormArith_prime_pow_div K hp
    have hφ_p_sum : Summable (fun e : ℕ ↦ φ (p ^ e)) := (hprime_sum hp).of_norm
    have hprod_sum : Summable (fun x : ℕ × ℕ ↦
        ((idealNormArith K (p ^ x.1) : ℝ) / ((p ^ x.1 : ℕ) : ℝ)) * φ (p ^ x.2)) := by
      refine Summable.of_norm ?_
      have ha_norm : Summable (fun j : ℕ ↦
          ‖(idealNormArith K (p ^ j) : ℝ) / ((p ^ j : ℕ) : ℝ)‖) := by
        refine ha_sum.congr fun j ↦ ?_
        rw [Real.norm_of_nonneg
          (div_nonneg (by exact_mod_cast idealNormArith_nonneg K _) (by positivity))]
      have hmul := ha_norm.mul_of_nonneg (hprime_sum hp)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      exact hmul.congr fun x ↦ (norm_mul _ _).symm
    have hprod_id := ha_sum.tsum_mul_tsum_eq_tsum_sum_antidiagonal hφ_p_sum hprod_sum
    -- Simplify the antidiagonal sum to `(ρ (p ^ n) : ℝ) / p ^ n`
    have hanti_eq : ∀ n : ℕ,
        ∑ kl ∈ antidiagonal n,
            ((idealNormArith K (p ^ kl.1) : ℝ) / ((p ^ kl.1 : ℕ) : ℝ)) * φ (p ^ kl.2) =
          (ρ (p ^ n) : ℝ) / ((p ^ n : ℕ) : ℝ) := by
      intro n
      have h1 : ((idealNormArith K * h) (p ^ n) : ℝ) = (ρ (p ^ n) : ℝ) := by rw [hconv]
      rw [mul_apply_prime_pow (idealNormArith K) h hp n, Int.cast_sum] at h1
      rw [← h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hsum_kl : kl.1 + kl.2 = n := mem_antidiagonal.mp hkl
      dsimp [φ]
      rw [Int.cast_mul, div_mul_div_comm, ← Nat.cast_mul, ← pow_add, hsum_kl]
    have hrhs_pos : 0 < ∑' n : ℕ, (ρ (p ^ n) : ℝ) / ((p ^ n : ℕ) : ℝ) := by
      have hρ_sum : Summable (fun n : ℕ ↦ (ρ (p ^ n) : ℝ) / ((p ^ n : ℕ) : ℝ)) := by
        have hr_lt : (1 / (p : ℝ)) < 1 := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          exact (div_lt_one (by positivity)).mpr (by linarith)
        refine Summable.of_nonneg_of_le
          (fun n ↦ div_nonneg (by exact_mod_cast hρ_nn _) (by positivity))
          (fun n ↦ ?_) ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left B)
        rw [div_eq_mul_inv, Nat.cast_pow, ← inv_pow, ← one_div]
        exact mul_le_mul_of_nonneg_right (hρ_bound hp n) (by positivity)
      rw [hρ_sum.tsum_eq_zero_add]
      have h0 : (ρ (p ^ 0) : ℝ) / ((p ^ 0 : ℕ) : ℝ) = 1 := by simp [hρ1]
      have htail_nn : 0 ≤ ∑' n : ℕ, (ρ (p ^ (n + 1)) : ℝ) / ((p ^ (n + 1) : ℕ) : ℝ) :=
        tsum_nonneg fun n ↦ div_nonneg (by exact_mod_cast hρ_nn _) (by positivity)
      linarith
    have ha_pos : 0 < ∑' j : ℕ, (idealNormArith K (p ^ j) : ℝ) / ((p ^ j : ℕ) : ℝ) := by
      rw [ha_sum.tsum_eq_zero_add]
      have h0 : (idealNormArith K (p ^ 0) : ℝ) / ((p ^ 0 : ℕ) : ℝ) = 1 := by simp
      have htail_nn : 0 ≤ ∑' j : ℕ,
          (idealNormArith K (p ^ (j + 1)) : ℝ) / ((p ^ (j + 1) : ℕ) : ℝ) :=
        tsum_nonneg fun j ↦ div_nonneg (by exact_mod_cast idealNormArith_nonneg K _) (by positivity)
      linarith
    have hprod_eq : (∑' j : ℕ, (idealNormArith K (p ^ j) : ℝ) / ((p ^ j : ℕ) : ℝ)) *
        (∑' e : ℕ, φ (p ^ e)) = ∑' n : ℕ, (ρ (p ^ n) : ℝ) / ((p ^ n : ℕ) : ℝ) := by
      rw [hprod_id]
      exact tsum_congr hanti_eq
    nlinarith [hprod_eq, hrhs_pos, ha_pos]
  -- Lower bound `∏ p ∈ N.primesBelow, E_p ≥ c_low > 0` for all `N ≥ P_0`
  let P_0 : ℕ := Nat.ceil (4 * B) + M_bad + 2
  let c_low : ℝ :=
    (∏ p ∈ P_0.primesBelow, ∑' e : ℕ, φ (p ^ e)) *
      Real.exp (- (4 * B * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹))
  have hc_low_pos : 0 < c_low := by
    dsimp [c_low]
    refine mul_pos (Finset.prod_pos fun p hp_mem ↦ hEp_pos (Nat.prime_of_mem_primesBelow hp_mem))
      (Real.exp_pos _)
  have heuler_tendsto := EulerProduct.eulerProduct hφ1 hφ_mul hnorm_summable hφ0
  refine lt_of_lt_of_le hc_low_pos (ge_of_tendsto heuler_tendsto ?_)
  filter_upwards [eventually_ge_atTop P_0] with N hN
  have hsub_pb : P_0.primesBelow ⊆ N.primesBelow := fun p hp_mem ↦ by
    rw [Nat.mem_primesBelow] at hp_mem ⊢
    exact ⟨lt_of_lt_of_le hp_mem.1 hN, hp_mem.2⟩
  rw [← Finset.prod_sdiff hsub_pb, mul_comm]
  dsimp [c_low]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun p hp_mem ↦ (hEp_pos (Nat.prime_of_mem_primesBelow hp_mem)).le)
  -- For every `p ∈ N.primesBelow \ P_0.primesBelow`, `p ≥ P_0 > M_bad`, so `p ∤ M_bad` and `2 * B / p ^ 2 ≤ 1 / 2`!
  calc
    Real.exp (- (4 * B * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹))
        ≤ Real.exp (∑ p ∈ N.primesBelow \ P_0.primesBelow, - (4 * B / (p : ℝ) ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsum_neg : ∑ p ∈ N.primesBelow \ P_0.primesBelow, - (4 * B / (p : ℝ) ^ 2) =
              - (4 * B * ∑ p ∈ N.primesBelow \ P_0.primesBelow, ((p : ℝ) ^ 2)⁻¹) := by
            rw [Finset.sum_neg_distrib, Finset.mul_sum]
            congr 1
          rw [hsum_neg, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left
            (hζ2_sum.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
    _ = ∏ p ∈ N.primesBelow \ P_0.primesBelow, Real.exp (- (4 * B / (p : ℝ) ^ 2)) :=
          Real.exp_sum _ _
    _ ≤ ∏ p ∈ N.primesBelow \ P_0.primesBelow, ∑' e : ℕ, φ (p ^ e) := by
          refine Finset.prod_le_prod (fun _ _ ↦ (Real.exp_pos _).le) fun p hp_mem ↦ ?_
          rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hp_mem
          have hp : p.Prime := hp_mem.1.2
          have hp_ge : P_0 ≤ p := not_lt.mp fun hlt ↦ hp_mem.2 ⟨hlt, hp⟩
          have hp_gt_M : M_bad < p := by dsimp [P_0] at hp_ge; omega
          have hp_good : ¬ (p ∣ M_bad) := fun hdv ↦
            not_le_of_gt hp_gt_M (Nat.le_of_dvd hM_bad hdv)
          let t : ℝ := 2 * B / (p : ℝ) ^ 2
          have ht0 : 0 ≤ t := by positivity
          have ht_half : t ≤ 1 / 2 := by
            have hp_ge_4B : 4 * B ≤ (p : ℝ) := by
              have hceil : 4 * B ≤ (Nat.ceil (4 * B) : ℝ) := Nat.le_ceil _
              have hp_cast : (Nat.ceil (4 * B) : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (by dsimp [P_0] at hp_ge; omega : Nat.ceil (4 * B) ≤ p)
              linarith
            have hp_ge_1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
            have hp2_ge : 4 * B ≤ (p : ℝ) ^ 2 := by nlinarith
            dsimp [t]
            rw [div_le_iff₀ (by positivity)]
            linarith
          have hexp_le : Real.exp (- (4 * B / (p : ℝ) ^ 2)) ≤ 1 - t := by
            have h4 : - (4 * B / (p : ℝ) ^ 2) = - (2 * t) := by dsimp [t]; ring
            rw [h4]
            exact exp_neg_two_mul_le_one_sub ht0 ht_half
          -- Show `1 - t ≤ ∑' e, φ (p ^ e)` via `|∑' n, φ (p ^ (n + 1))| ≤ ∑' n, ‖φ (p ^ (n + 1))‖ ≤ t`
          have hφ_p_sum : Summable (fun e : ℕ ↦ φ (p ^ e)) := (hprime_sum hp).of_norm
          rw [hφ_p_sum.tsum_eq_zero_add]
          have h0 : φ (p ^ 0) = 1 := by simp [hφ1]
          rw [h0]
          have htail_abs : |∑' n : ℕ, φ (p ^ (n + 1))| ≤ t := by
            have h1_norm := (summable_nat_add_iff 1).mpr (hprime_sum hp)
            calc
              |∑' n : ℕ, φ (p ^ (n + 1))|
                  = ‖∑' n : ℕ, φ (p ^ (n + 1))‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∑' n : ℕ, ‖φ (p ^ (n + 1))‖ := norm_tsum_le_tsum_norm h1_norm
              _ ≤ t := (htail_good hp hp_good).2
          have htail_lb : -t ≤ ∑' n : ℕ, φ (p ^ (n + 1)) := neg_le_of_abs_le htail_abs
          linarith [hexp_le, htail_lb]

/-- Hyperbolic Cesàro convolution: if `(∑_{q=1}^Q a(q)) / Q → κ` and `∑ |h(m)| / m < ∞`,
then `(∑_{d=1}^N (h * a)(d)) / N → κ * ∑' m, h(m) / m`. -/
theorem tendsto_cesaro_dirichlet_mul {a h : ArithmeticFunction ℤ}
    {κ : ℝ} (ha_lim : Tendsto (fun Q : ℕ ↦ (∑ q ∈ Finset.Icc 1 Q, (a q : ℝ)) / (Q : ℝ))
      atTop (𝓝 κ))
    (ha_nn : ∀ q : ℕ, 0 ≤ a q)
    (hh_sum : Summable (fun m : ℕ ↦ ‖(h m : ℝ) / (m : ℝ)‖)) :
    Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, (((h * a) d : ℤ) : ℝ)) / (N : ℝ))
      atTop (𝓝 (κ * ∑' m : ℕ, (h m : ℝ) / (m : ℝ))) := by
  let A : ℕ → ℝ := fun Q ↦ ∑ q ∈ Finset.Icc 1 Q, (a q : ℝ)
  let φ : ℕ → ℝ := fun m ↦ (h m : ℝ) / (m : ℝ)
  have hφ0 : ‖φ 0‖ = 0 := by simp [φ]
  -- Step 1: Hyperbolic identity `∑_{d=1}^N (h * a)(d) = ∑_{m=1}^N h(m) * A(N / m)`
  have hhyp : ∀ N : ℕ,
      ∑ d ∈ Finset.Icc 1 N, (((h * a) d : ℤ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 N, (h m : ℝ) * A (N / m) := by
    intro N
    have hexp_d : ∀ d ∈ Finset.Icc 1 N,
        (((h * a) d : ℤ) : ℝ) =
          ∑ m ∈ Finset.Icc 1 N, if m ∣ d then (h m : ℝ) * (a (d / m) : ℝ) else 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y ↦ h x * a y,
        Int.cast_sum, ← Finset.sum_filter]
      have hdiv_eq : d.divisors = (Finset.Icc 1 N).filter (· ∣ d) := by
        ext m
        rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨hmd, hd0⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hmd hd1,
          le_trans (Nat.le_of_dvd hd1 hmd) hdN⟩, hmd⟩, fun ⟨_, hmd⟩ ↦ ⟨hmd, by omega⟩⟩
      rw [hdiv_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ Int.cast_mul _ _
    rw [Finset.sum_congr rfl hexp_d, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [← Finset.sum_filter]
    dsimp [A]
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (· / m) (m * ·) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨q, rfl⟩ := hd.2
      rw [Nat.mul_div_cancel_left q hm1]
      have hq1 : 1 ≤ q := by nlinarith [hd.1.1]
      have hq_le : q ≤ N / m := (Nat.le_div_iff_mul_le hm1).mpr (by linarith [hd.1.2])
      exact Finset.mem_Icc.mpr ⟨hq1, hq_le⟩
    · intro q hq
      rw [Finset.mem_Icc] at hq
      have hmq_le : m * q ≤ N := by
        have h1 := Nat.mul_le_mul_left m hq.2
        exact le_trans h1 (Nat.mul_div_le N m)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hq.1, hmq_le⟩, dvd_mul_right m q⟩
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact Nat.mul_div_cancel' hd.2
    · intro q _
      exact Nat.mul_div_cancel_left q hm1
    · intro _ _
      rfl
  -- Step 2: Uniform bound `0 ≤ A Q ≤ M_K * Q` for all `Q : ℕ`
  have hA_bound : ∃ M_K > (0 : ℝ), ∀ Q : ℕ, 0 ≤ A Q ∧ A Q ≤ M_K * (Q : ℝ) := by
    obtain ⟨Q₀, hQ₀⟩ := Metric.tendsto_atTop.mp ha_lim 1 one_pos
    let M_fin : ℝ := ∑ q ∈ Finset.Icc 1 Q₀, (a q : ℝ)
    have hM_fin_nn : 0 ≤ M_fin := Finset.sum_nonneg fun q _ ↦ by exact_mod_cast ha_nn q
    refine ⟨M_fin + |κ| + 2, by positivity, fun Q ↦ ?_⟩
    have hAQ_nn : 0 ≤ A Q := Finset.sum_nonneg fun q _ ↦ by exact_mod_cast ha_nn q
    refine ⟨hAQ_nn, ?_⟩
    rcases Nat.eq_zero_or_pos Q with rfl | hQ_pos
    · simp [A]
    by_cases hle : Q ≤ Q₀
    · have hA_le_M : A Q ≤ M_fin :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right hle) fun q _ _ ↦ by exact_mod_cast ha_nn q
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
      nlinarith [abs_nonneg κ]
    · push Not at hle
      have hdist := hQ₀ Q hle.le
      rw [Real.dist_eq] at hdist
      have hdiv_le : A Q / (Q : ℝ) ≤ |κ| + 1 := by
        have h1 : A Q / (Q : ℝ) - κ ≤ 1 := (abs_lt.mp hdist).2.le
        have h2 : κ ≤ |κ| := le_abs_self κ
        linarith
      have hQ_cast_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
      have hAQ_le : A Q ≤ (|κ| + 1) * (Q : ℝ) := (div_le_iff₀ hQ_cast_pos).mp hdiv_le
      nlinarith [hM_fin_nn]
  obtain ⟨M_K, hMK_pos, hMK⟩ := hA_bound
  -- Step 3: For each fixed `m ≥ 1`, `(h m : ℝ) * (A (N / m) / N) → κ * φ m` as `N → ∞`
  have hterm_lim : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun N : ℕ ↦ (h m : ℝ) * (A (N / m) / (N : ℝ))) atTop (𝓝 (κ * φ m)) := by
    intro m hm1
    have hdiv_atTop : Tendsto (fun N : ℕ ↦ N / m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b * m, fun N hN ↦
        (Nat.le_div_iff_mul_le hm1).mpr (by linarith)⟩
    have hA_sub : Tendsto (fun N : ℕ ↦ A (N / m) / ((N / m : ℕ) : ℝ)) atTop (𝓝 κ) :=
      ha_lim.comp hdiv_atTop
    have hratio : Tendsto (fun N : ℕ ↦ ((N / m : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
      -- `N - m < m * (N / m) ≤ N`, so `|(N / m) / N - 1 / m| ≤ 1 / N → 0`
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / ε)
      refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _ |>.trans hN))
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have h1 : ((N / m : ℕ) : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N m
      have h2 : (N : ℝ) - (m : ℝ) < ((N / m : ℕ) : ℝ) * (m : ℝ) := by
        have hlt : N < (N / m) * m + m := by
          calc
            N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
            _ < m * (N / m) + m := Nat.add_lt_add_left (Nat.mod_lt N hm1) _
            _ = (N / m) * m + m := by ring
        have hcast : (N : ℝ) < ((N / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast hlt
        linarith
      rw [Real.dist_eq]
      have hdiff_le : |((N / m : ℕ) : ℝ) / (N : ℝ) - 1 / (m : ℝ)| ≤ 1 / (N : ℝ) := by
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le]
          have : (-(1 / (N : ℝ)) + 1 / (m : ℝ)) * ((N : ℝ) * (m : ℝ)) ≤
              (((N / m : ℕ) : ℝ) / (N : ℝ)) * ((N : ℝ) * (m : ℝ)) := by
            have hl : (-(1 / (N : ℝ)) + 1 / (m : ℝ)) * ((N : ℝ) * (m : ℝ)) = (N : ℝ) - (m : ℝ) := by
              field_simp; ring
            have hr : (((N / m : ℕ) : ℝ) / (N : ℝ)) * ((N : ℝ) * (m : ℝ)) =
                ((N / m : ℕ) : ℝ) * (m : ℝ) := by field_simp
            linarith [h2]
          exact le_of_mul_le_mul_right this (mul_pos hN_pos hm_pos)
        · have : (((N / m : ℕ) : ℝ) / (N : ℝ) - 1 / (m : ℝ)) * ((N : ℝ) * (m : ℝ)) ≤ 0 := by
            have hl : (((N / m : ℕ) : ℝ) / (N : ℝ) - 1 / (m : ℝ)) * ((N : ℝ) * (m : ℝ)) =
                ((N / m : ℕ) : ℝ) * (m : ℝ) - (N : ℝ) := by field_simp
            linarith [h1]
          have hnonpos : ((N / m : ℕ) : ℝ) / (N : ℝ) - 1 / (m : ℝ) ≤ 0 :=
            nonpos_of_mul_nonpos_left this (mul_pos hN_pos hm_pos)
          linarith [ (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) ]
      refine lt_of_le_of_lt hdiff_le ?_
      have hN_gt : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast (le_max_left _ _ |>.trans hN))
      exact (div_lt_iff₀ hN_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hN_gt)
    have hmul_lim := (hA_sub.mul hratio).const_mul (h m : ℝ)
    have htarget : (h m : ℝ) * (κ * (1 / (m : ℝ))) = κ * φ m := by dsimp [φ]; ring
    rw [← htarget]
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_ge_atTop m] with N hNm
    have hdiv_pos : 1 ≤ N / m := (Nat.le_div_iff_mul_le hm1).mpr (by linarith)
    have hq_ne : ((N / m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N / m ≠ 0)
    congr 1
    exact div_mul_div_cancel₀ hq_ne
  -- Step 4: `ε / 3` truncation argument via `Metric.tendsto_atTop`
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_dom : ℝ := M_K + |κ| + 1
  have hC_dom_pos : 0 < C_dom := by positivity
  obtain ⟨M₀, hM₀⟩ := summable_iff_nat_tsum_vanishing.mp hh_sum
    (Metric.ball 0 (ε / (3 * C_dom))) (Metric.ball_mem_nhds 0 (by positivity))
  -- Finite head convergence for `m ∈ Icc 1 M₀`
  have hhead_lim : Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 M₀, (h m : ℝ) * (A (N / m) / (N : ℝ)))
      atTop (𝓝 (∑ m ∈ Finset.Icc 1 M₀, κ * φ m)) :=
    tendsto_finsetSum _ fun m hm ↦ hterm_lim m (Finset.mem_Icc.mp hm).1
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 3) (by positivity)
  refine ⟨max (max N₀ M₀) 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNM₀ : M₀ ≤ N := le_trans (le_max_right N₀ M₀) (le_trans (le_max_left _ _) hN)
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left N₀ M₀) (le_trans (le_max_left _ _) hN)
  have hsplit_N :
      (∑ d ∈ Finset.Icc 1 N, (((h * a) d : ℤ) : ℝ)) / (N : ℝ) =
        (∑ m ∈ Finset.Icc 1 M₀, (h m : ℝ) * (A (N / m) / (N : ℝ))) +
          ∑ m ∈ Finset.Icc (M₀ + 1) N, (h m : ℝ) * (A (N / m) / (N : ℝ)) := by
    rw [hhyp N, Finset.sum_div]
    have hcongr : ∑ m ∈ Finset.Icc 1 N, (h m : ℝ) * A (N / m) / (N : ℝ) =
        ∑ m ∈ Finset.Icc 1 N, (h m : ℝ) * (A (N / m) / (N : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _
    rw [hcongr]
    have hunion : Finset.Icc 1 N = Finset.Icc 1 M₀ ∪ Finset.Icc (M₀ + 1) N := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M₀) (Finset.Icc (M₀ + 1) N) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
    rw [hunion, Finset.sum_union hdisj]
  -- Tail of `∑' m, φ m` beyond `M₀`
  have htail_tsum_lt : ∑' m : ↑((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ, ‖φ m‖ <
      ε / (3 * C_dom) := by
    have hcompl_sub : ((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ ⊆ {n : ℕ | M₀ ≤ n} := by
      intro m hm
      change M₀ ≤ m
      by_contra hlt
      exact hm (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
    have hball := hM₀ ((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ hcompl_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at hball
    exact hball
  -- Bound the finite sum `m ∈ Icc (M₀ + 1) N` by `M_K * ∑'_{m ∉ range (M₀ + 1)} ‖φ m‖`
  have hfin_tail_le :
      |∑ m ∈ Finset.Icc (M₀ + 1) N, (h m : ℝ) * (A (N / m) / (N : ℝ))| < ε / 3 := by
    have hterm_dom : ∀ m ∈ Finset.Icc (M₀ + 1) N,
        |(h m : ℝ) * (A (N / m) / (N : ℝ))| ≤ M_K * ‖φ m‖ := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      rw [abs_mul, abs_div, abs_of_nonneg (hMK (N / m)).1, abs_of_pos hN_pos]
      have hANm_le : A (N / m) / (N : ℝ) ≤ M_K / (m : ℝ) := by
        have h1 : A (N / m) ≤ M_K * ((N / m : ℕ) : ℝ) := (hMK (N / m)).2
        have h2 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]
          exact_mod_cast Nat.div_mul_le_self N m
        calc
          A (N / m) / (N : ℝ) ≤ (M_K * ((N / m : ℕ) : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right h1 hN_pos.le
          _ ≤ (M_K * ((N : ℝ) / (m : ℝ))) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hMK_pos.le) hN_pos.le
          _ = M_K / (m : ℝ) := by field_simp
      calc
        |(h m : ℝ)| * (A (N / m) / (N : ℝ))
            ≤ |(h m : ℝ)| * (M_K / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hANm_le (abs_nonneg _)
        _ = M_K * ‖φ m‖ := by
              change |(h m : ℝ)| * (M_K / (m : ℝ)) = M_K * ‖(h m : ℝ) / (m : ℝ)‖
              rw [Real.norm_eq_abs, abs_div, abs_of_pos hm_pos]
              ring
    have hsub_compl : ∀ m ∈ Finset.Icc (M₀ + 1) N,
        m ∈ ((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ := by
      intro m hm hm_in
      have hm_ge := (Finset.mem_Icc.mp hm).1
      have hm_lt := Finset.mem_range.mp (Finset.mem_coe.mp hm_in)
      omega
    let S_sub : Finset ↑((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ :=
      (Finset.Icc (M₀ + 1) N).subtype (· ∈ ((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ)
    have hsum_norm_le : ∑ m ∈ Finset.Icc (M₀ + 1) N, ‖φ m‖ ≤
        ∑' m : ↑((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ, ‖φ m‖ := by
      have heq : ∑ m ∈ Finset.Icc (M₀ + 1) N, ‖φ m‖ = ∑ x ∈ S_sub, ‖φ x.1‖ :=
        (Finset.sum_subtype_of_mem (fun m ↦ ‖φ m‖) hsub_compl).symm
      rw [heq]
      exact (hh_sum.subtype _).sum_le_tsum S_sub fun _ _ ↦ norm_nonneg _
    calc
      |∑ m ∈ Finset.Icc (M₀ + 1) N, (h m : ℝ) * (A (N / m) / (N : ℝ))|
          ≤ ∑ m ∈ Finset.Icc (M₀ + 1) N, |(h m : ℝ) * (A (N / m) / (N : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc (M₀ + 1) N, M_K * ‖φ m‖ := Finset.sum_le_sum hterm_dom
      _ = M_K * ∑ m ∈ Finset.Icc (M₀ + 1) N, ‖φ m‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ M_K * ∑' m : ↑((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ, ‖φ m‖ :=
            mul_le_mul_of_nonneg_left hsum_norm_le hMK_pos.le
      _ < M_K * (ε / (3 * C_dom)) := mul_lt_mul_of_pos_left htail_tsum_lt hMK_pos
      _ ≤ C_dom * (ε / (3 * C_dom)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C_dom]; linarith [abs_nonneg κ]) (by positivity)
      _ = ε / 3 := by field_simp
  -- Bound the infinite tail `|κ * ∑' m, φ m - ∑ m ∈ Icc 1 M₀, κ * φ m| < ε / 3`
  have hinf_tail_lt :
      |(∑ m ∈ Finset.Icc 1 M₀, κ * φ m) - κ * ∑' m : ℕ, φ m| < ε / 3 := by
    have hsplit_inf := hh_sum.of_norm.sum_add_tsum_compl (s := Finset.range (M₀ + 1))
    have hrange_eq : ∑ m ∈ Finset.range (M₀ + 1), φ m = ∑ m ∈ Finset.Icc 1 M₀, φ m := by
      rw [Finset.range_eq_Ico]
      have h0_mem : 0 ∈ Finset.Ico 0 (M₀ + 1) := by simp
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have hφ0_val : φ 0 = 0 := by simp [φ]
      rw [hφ0_val, zero_add]
      have herase_eq : (Finset.Ico 0 (M₀ + 1)).erase 0 = Finset.Icc 1 M₀ := by
        ext m; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [herase_eq]
    have hdiff_eq : (∑ m ∈ Finset.Icc 1 M₀, κ * φ m) - κ * ∑' m : ℕ, φ m =
        - (κ * ∑' m : ↑((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ, φ m) := by
      rw [← Finset.mul_sum, ← hrange_eq, ← hsplit_inf]
      ring
    rw [hdiff_eq, abs_neg, abs_mul]
    calc
      |κ| * |∑' m : ↑((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ, φ m|
          ≤ |κ| * ∑' m : ↑((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ, ‖φ m‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
            rw [← Real.norm_eq_abs]
            exact norm_tsum_le_tsum_norm (hh_sum.subtype _)
      _ ≤ C_dom * ∑' m : ↑((Finset.range (M₀ + 1) : Finset ℕ) : Set ℕ)ᶜ, ‖φ m‖ :=
            mul_le_mul_of_nonneg_right
              (by dsimp [C_dom]; linarith [hMK_pos])
              (tsum_nonneg fun _ ↦ norm_nonneg _)
      _ < C_dom * (ε / (3 * C_dom)) := mul_lt_mul_of_pos_left htail_tsum_lt hC_dom_pos
      _ = ε / 3 := by field_simp
  -- Combine all three `< ε / 3` pieces!
  have hhead_lt := hN₀ N hNN₀
  rw [Real.dist_eq] at hhead_lt ⊢
  rw [hsplit_N]
  have htri :
      |((∑ m ∈ Finset.Icc 1 M₀, (h m : ℝ) * (A (N / m) / (N : ℝ))) +
          ∑ m ∈ Finset.Icc (M₀ + 1) N, (h m : ℝ) * (A (N / m) / (N : ℝ))) -
            κ * ∑' m : ℕ, φ m| ≤
        |(∑ m ∈ Finset.Icc 1 M₀, (h m : ℝ) * (A (N / m) / (N : ℝ))) -
            ∑ m ∈ Finset.Icc 1 M₀, κ * φ m| +
          |∑ m ∈ Finset.Icc (M₀ + 1) N, (h m : ℝ) * (A (N / m) / (N : ℝ))| +
            |(∑ m ∈ Finset.Icc 1 M₀, κ * φ m) - κ * ∑' m : ℕ, φ m| := by
    have h1 := abs_add_le
      (((∑ m ∈ Finset.Icc 1 M₀, (h m : ℝ) * (A (N / m) / (N : ℝ))) -
          ∑ m ∈ Finset.Icc 1 M₀, κ * φ m) +
        ∑ m ∈ Finset.Icc (M₀ + 1) N, (h m : ℝ) * (A (N / m) / (N : ℝ)))
      ((∑ m ∈ Finset.Icc 1 M₀, κ * φ m) - κ * ∑' m : ℕ, φ m)
    have h2 := abs_add_le
      ((∑ m ∈ Finset.Icc 1 M₀, (h m : ℝ) * (A (N / m) / (N : ℝ))) -
          ∑ m ∈ Finset.Icc 1 M₀, κ * φ m)
      (∑ m ∈ Finset.Icc (M₀ + 1) N, (h m : ℝ) * (A (N / m) / (N : ℝ)))
    have hrew : ((∑ m ∈ Finset.Icc 1 M₀, (h m : ℝ) * (A (N / m) / (N : ℝ))) +
        ∑ m ∈ Finset.Icc (M₀ + 1) N, (h m : ℝ) * (A (N / m) / (N : ℝ))) -
          κ * ∑' m : ℕ, φ m =
        (((∑ m ∈ Finset.Icc 1 M₀, (h m : ℝ) * (A (N / m) / (N : ℝ))) -
            ∑ m ∈ Finset.Icc 1 M₀, κ * φ m) +
          ∑ m ∈ Finset.Icc (M₀ + 1) N, (h m : ℝ) * (A (N / m) / (N : ℝ))) +
        ((∑ m ∈ Finset.Icc 1 M₀, κ * φ m) - κ * ∑' m : ℕ, φ m) := by ring
    rw [hrew]
    linarith [h1, h2]
  linarith [htri, hhead_lt, hfin_tail_le, hinf_tail_lt]

/-- **General Polynomial Congruence Root Cesàro Asymptotic (Nagell–Erdős–Hooley)**:
for every non-constant irreducible polynomial `f : ℤ[X]`, there exists `α > 0` such that
`(∑_{d=1}^N modRootCount f d) / N → α` as `N → ∞`. -/
theorem tendsto_sum_modRootCount_div (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0)
    (hf_irr : Irreducible f) :
    ∃ α > (0 : ℝ),
      Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, (modRootCount f d : ℝ)) / (N : ℝ))
        atTop (𝓝 α) := by
  obtain ⟨C_ρ, hC_ρ_pos, hC_ρ_bound⟩ := exists_modRootCount_prime_pow_bound f hf_deg hf_irr
  obtain ⟨K, _, _, M_bad, hfinrank, hM_bad_pos, hprime_match⟩ :=
    exists_numberField_prime_match f hf_deg hf_irr
  obtain ⟨κ, hκ_pos, hκ_lim⟩ := tendsto_sum_idealNormArith_div K
  -- Define `g_K = (idealNormArith K)⁻¹` and `h_f = modRootArith f * g_K`
  let h1 : Invertible (idealNormArith K 1) := (idealNormArith_apply_one K).symm ▸ invertibleOne
  let g_K : ArithmeticFunction ℤ := ArithmeticFunction.dirichletInverse (idealNormArith K) h1
  let h_f : ArithmeticFunction ℤ := modRootArith f * g_K
  have hg_mult : g_K.IsMultiplicative :=
    isMultiplicative_dirichletInverse (isMultiplicative_idealNormArith K)
  have hh_mult : h_f.IsMultiplicative :=
    (isMultiplicative_modRootArith f).mul hg_mult
  have hag_one : idealNormArith K * g_K = 1 :=
    ArithmeticFunction.self_mul_dirichletInverse (idealNormArith K) h1
  have hconv : idealNormArith K * h_f = modRootArith f := by
    dsimp [h_f]
    calc
      idealNormArith K * (modRootArith f * g_K)
          = modRootArith f * (idealNormArith K * g_K) := by ring
      _ = modRootArith f * 1 := by rw [hag_one]
      _ = modRootArith f := mul_one _
  -- Bound `|(h_f (p ^ k) : ℝ)| ≤ C_ρ * 2 ^ f.natDegree` for all primes `p` and `k : ℕ`
  let B : ℝ := (C_ρ : ℝ) * (2 : ℝ) ^ f.natDegree
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    have h1 : (1 : ℝ) ≤ (C_ρ : ℝ) := by exact_mod_cast hC_ρ_pos
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ f.natDegree := one_le_pow₀ (by norm_num)
    nlinarith
  have hh_bound : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, |(h_f (p ^ k) : ℝ)| ≤ B := by
    intro p hp k
    change |(((modRootArith f * g_K) (p ^ k) : ℤ) : ℝ)| ≤ B
    rw [mul_apply_prime_pow (modRootArith f) g_K hp k, Int.cast_sum]
    have hg_l1 := sum_abs_dirichletInverse_idealNormArith_prime_pow_le K hp (k + 1)
    rw [hfinrank] at hg_l1
    calc
      |∑ x ∈ antidiagonal k, ((modRootArith f (p ^ x.1) * g_K (p ^ x.2) : ℤ) : ℝ)|
          ≤ ∑ x ∈ antidiagonal k, |(modRootArith f (p ^ x.1) : ℝ)| * |(g_K (p ^ x.2) : ℝ)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ ↦ ?_)
            rw [Int.cast_mul, abs_mul]
      _ ≤ ∑ x ∈ antidiagonal k, (C_ρ : ℝ) * |(g_K (p ^ x.2) : ℝ)| := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [modRootArith_apply_of_pos f (pow_pos hp.pos x.1), Int.cast_natCast,
              abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast hC_ρ_bound hp x.1
      _ = (C_ρ : ℝ) * ∑ j ∈ Finset.range (k + 1), |(g_K (p ^ j) : ℝ)| := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.Nat.antidiagonal_eq_map', Finset.sum_map]
            rfl
      _ ≤ B := mul_le_mul_of_nonneg_left hg_l1 (by positivity)
  have hρ_bound : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, (modRootArith f (p ^ k) : ℝ) ≤ B := by
    intro p hp k
    rw [modRootArith_apply_of_pos f (pow_pos hp.pos k), Int.cast_natCast]
    have h1 : (modRootCount f (p ^ k) : ℝ) ≤ (C_ρ : ℝ) := by exact_mod_cast hC_ρ_bound hp k
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ f.natDegree := one_le_pow₀ (by norm_num)
    dsimp [B]
    nlinarith
  have hh_good_prime : ∀ {p : ℕ}, p.Prime → ¬ (p ∣ M_bad) → h_f p = 0 := by
    intro p hp hp_ndvd
    have hp_pow1 : p = p ^ 1 := (pow_one p).symm
    have h0 : (idealNormArith K * g_K) (p ^ 1) = 0 := by
      rw [hag_one, pow_one]
      exact ArithmeticFunction.one_apply_ne hp.ne_one
    rw [hp_pow1]
    change (modRootArith f * g_K) (p ^ 1) = 0
    rw [mul_apply_prime_pow (modRootArith f) g_K hp 1]
    rw [mul_apply_prime_pow (idealNormArith K) g_K hp 1] at h0
    have hanti1 : antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hanti1] at h0 ⊢
    simp only [Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_singleton, pow_zero, pow_one, modRootArith_apply_one,
      idealNormArith_apply_one] at h0 ⊢
    rw [modRootArith_apply_of_pos f hp.pos, hprime_match hp hp_ndvd]
    exact h0
  have hρ_nn : ∀ d : ℕ, 0 ≤ modRootArith f d := by
    intro d
    by_cases hd : d = 0 <;> simp [modRootArith, hd]
  obtain ⟨hh_sum, hh_tsum_pos⟩ :=
    summable_and_tsum_pos_of_dirichlet_perturbation K h_f (modRootArith f) hh_mult hconv
      (modRootArith_apply_one f) hρ_nn hB_ge1 hh_bound hρ_bound hM_bad_pos hh_good_prime
  refine ⟨κ * ∑' m : ℕ, (h_f m : ℝ) / (m : ℝ), mul_pos hκ_pos hh_tsum_pos, ?_⟩
  have hcesaro := tendsto_cesaro_dirichlet_mul hκ_lim (idealNormArith_nonneg K) hh_sum
  have hcomm_conv : h_f * idealNormArith K = modRootArith f := by rw [mul_comm, hconv]
  refine hcesaro.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hcomm_conv, modRootArith_apply_of_pos f (Finset.mem_Icc.mp hd).1]
  simp

/-- **Complete Resolution of Erdős Problem 975 for Degree 2 (Scourfield 1961 / Hooley 1963 / McKee 1999)**:
for every irreducible quadratic `f : ℤ[X]` with `f.natDegree = 2` and `∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n`,
`∃ c > 0` such that `(∑_{n ≤ ⌊x⌋₊} σ_0(⌊f(n)⌋₊)) / (x log x) → c` as `x → ∞`. -/
theorem erdos_975_of_natDegree_eq_two (f : ℤ[X]) (hf2 : f.natDegree = 2)
    (hf_irr : Irreducible f) (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ ↦ (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x))
        atTop (𝓝 c) := by
  obtain ⟨α, hα_pos, hsum⟩ :=
    tendsto_sum_modRootCount_div f (by omega : f.natDegree ≠ 0) hf_irr
  exact erdos_975_of_natDegree_eq_two_of_modRoot_asymptotic f hf2 hf_pos hα_pos hsum

end Erdos975
