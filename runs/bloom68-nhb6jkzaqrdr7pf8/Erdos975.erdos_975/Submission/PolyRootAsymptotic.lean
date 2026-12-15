import Submission.IdealCountMul

/-!
# Erdős Problem 975 — Asymptotic Mean Value of `polyRootCount f d`
-/

open Filter Real Polynomial NumberField
open scoped ArithmeticFunction.sigma Topology nonZeroDivisors

namespace Erdos975

/-
## 1. Prime-Power Bounds for `polyRootCount f (p^k)` via Separability and Hensel Lifting
-/

theorem exists_bezout_derivative_int (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0) (hf_irr : Irreducible f) :
    ∃ (U V : ℤ[X]) (D : ℕ), 0 < D ∧ U * f + V * f.derivative = C (D : ℤ) := by
  have hprim : f.IsPrimitive := hf_irr.isPrimitive hf_deg
  let fQ : ℚ[X] := f.map (algebraMap ℤ ℚ)
  have hfQ_irr : Irreducible fQ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hf_irr
  rcases hfQ_irr.separable with ⟨a, b, hab⟩
  let a' : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ a
  let b' : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ b
  rcases IsLocalization.integerNormalization_spec ℤ⁰ a with ⟨ca, hca_mem, hca_eq⟩
  rcases IsLocalization.integerNormalization_spec ℤ⁰ b with ⟨cb, hcb_mem, hcb_eq⟩
  have hca_ne : (ca : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hca_mem
  have hcb_ne : (cb : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hcb_mem
  let m : ℤ := (ca : ℤ) * (cb : ℤ)
  have hm_ne : m ≠ 0 := mul_ne_zero hca_ne hcb_ne
  let U₀ : ℤ[X] := (cb : ℤ) • a'
  let V₀ : ℤ[X] := (ca : ℤ) • b'
  have h_eq : U₀ * f + V₀ * f.derivative = C m := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective)
    dsimp [U₀, V₀]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_smul, Polynomial.map_C,
      ← Polynomial.derivative_map]
    change (cb : ℤ) • a'.map (algebraMap ℤ ℚ) * fQ +
        (ca : ℤ) • b'.map (algebraMap ℤ ℚ) * fQ.derivative = C (algebraMap ℤ ℚ m)
    rw [hca_eq, hcb_eq]
    simp only [Algebra.smul_def, Polynomial.algebraMap_apply]
    calc C (algebraMap ℤ ℚ cb) * (C (algebraMap ℤ ℚ ca) * a) * fQ +
          C (algebraMap ℤ ℚ ca) * (C (algebraMap ℤ ℚ cb) * b) * fQ.derivative
      _ = C (algebraMap ℤ ℚ ca * algebraMap ℤ ℚ cb) * (a * fQ + b * fQ.derivative) := by
          simp only [map_mul]; ring
      _ = C (algebraMap ℤ ℚ m) := by
          rw [hab, mul_one, ← map_mul]
  let D : ℕ := m.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hm_ne
  rcases Int.natAbs_eq m with hm_pos | hm_neg
  · refine ⟨U₀, V₀, D, hD_pos, ?_⟩
    rw [h_eq, hm_pos]
  · refine ⟨-U₀, -V₀, D, hD_pos, ?_⟩
    have : (-U₀) * f + (-V₀) * f.derivative = -(U₀ * f + V₀ * f.derivative) := by ring
    rw [this, h_eq, hm_neg, map_neg, neg_neg]

theorem hensel_step_dvd_sub (f U V : ℤ[X]) (D p e j k : ℕ) (hp : p.Prime)
    (hbez : U * f + V * f.derivative = C (D : ℤ))
    (hD_not_dvd : ¬ p ^ (e + 1) ∣ D)
    (hj : e + 1 ≤ j) (hk : j + e + 1 ≤ k)
    {x y : ℤ} (hx : ((p ^ k : ℕ) : ℤ) ∣ f.eval x) (hy : ((p ^ k : ℕ) : ℤ) ∣ f.eval y)
    (hxy : ((p ^ j : ℕ) : ℤ) ∣ y - x) :
    ((p ^ (j + 1) : ℕ) : ℤ) ∣ y - x := by
  rcases Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f x (y - x) with ⟨c, h_taylor⟩
  have h_add : x + (y - x) = y := by ring
  rw [h_add] at h_taylor
  let M : ℤ := ((p ^ (j + e + 1) : ℕ) : ℤ)
  have hM_k : M ∣ ((p ^ k : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hk)
  have hM_fx : M ∣ f.eval x := dvd_trans hM_k hx
  have hM_fy : M ∣ f.eval y := dvd_trans hM_k hy
  have hM_sq : M ∣ c * (y - x) ^ 2 := by
    rcases hxy with ⟨z, hz⟩
    have h2j : j + e + 1 ≤ 2 * j := by omega
    have hpow : M ∣ ((p ^ (2 * j) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow p h2j)
    refine dvd_trans hpow ⟨c * z ^ 2, ?_⟩
    rw [hz]
    push_cast
    ring
  have hM_deriv : M ∣ f.derivative.eval x * (y - x) := by
    have h_eq : f.derivative.eval x * (y - x) = f.eval y - f.eval x - c * (y - x) ^ 2 := by
      linarith
    rw [h_eq]
    exact dvd_sub (dvd_sub hM_fy hM_fx) hM_sq
  have hbez_eval : U.eval x * f.eval x + V.eval x * f.derivative.eval x = (D : ℤ) := by
    have h := congr_arg (Polynomial.eval x) hbez
    simpa using h
  have hM_D : M ∣ (y - x) * (D : ℤ) := by
    have h_eq : (y - x) * (D : ℤ) =
        (U.eval x * (y - x)) * f.eval x + V.eval x * (f.derivative.eval x * (y - x)) := by
      linear_combination (y - x) * hbez_eval.symm
    rw [h_eq]
    exact dvd_add (dvd_mul_of_dvd_right hM_fx _) (dvd_mul_of_dvd_right hM_deriv _)
  rcases hxy with ⟨z, hz⟩
  have h_pj_ne : ((p ^ j : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast pow_ne_zero j hp.ne_zero
  have h_pe1_zD : ((p ^ (e + 1) : ℕ) : ℤ) ∣ z * (D : ℤ) := by
    rcases hM_D with ⟨q, hq⟩
    refine ⟨q, mul_left_cancel₀ h_pj_ne ?_⟩
    have hM_split : M = ((p ^ j : ℕ) : ℤ) * ((p ^ (e + 1) : ℕ) : ℤ) := by
      change ((p ^ (j + e + 1) : ℕ) : ℤ) = ((p ^ j : ℕ) : ℤ) * ((p ^ (e + 1) : ℕ) : ℤ)
      rw [← Nat.cast_mul, ← pow_add, Nat.add_assoc]
    rw [hz] at hq
    rw [hM_split] at hq
    linarith
  have h_pe1_zD_nat : p ^ (e + 1) ∣ z.natAbs * D := by
    have h1 : (((p ^ (e + 1) : ℕ) : ℤ)).natAbs ∣ (z * (D : ℤ)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr h_pe1_zD
    simpa [Int.natAbs_mul] using h1
  have hp_dvd_z : p ∣ z.natAbs := by
    by_contra hp_not_z
    have hcop : (p ^ (e + 1)).Coprime z.natAbs :=
      (hp.coprime_iff_not_dvd.mpr hp_not_z).pow_left (e + 1)
    exact hD_not_dvd (hcop.dvd_of_dvd_mul_left h_pe1_zD_nat)
  have hp_dvd_z_int : (p : ℤ) ∣ z := Int.natCast_dvd.mpr hp_dvd_z
  rcases hp_dvd_z_int with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  rw [hz, hw]
  push_cast
  ring

theorem hensel_iter_dvd_sub (f U V : ℤ[X]) (D p e k m : ℕ) (hp : p.Prime)
    (hbez : U * f + V * f.derivative = C (D : ℤ))
    (hD_not_dvd : ¬ p ^ (e + 1) ∣ D)
    (hk : 2 * e + 1 + m ≤ k)
    {x y : ℤ} (hx : ((p ^ k : ℕ) : ℤ) ∣ f.eval x) (hy : ((p ^ k : ℕ) : ℤ) ∣ f.eval y)
    (hxy : ((p ^ (e + 1) : ℕ) : ℤ) ∣ y - x) :
    ((p ^ (e + 1 + m) : ℕ) : ℤ) ∣ y - x := by
  induction m with
  | zero => simpa using hxy
  | succ m ih =>
    have hprev := ih (by omega)
    exact hensel_step_dvd_sub f U V D p e (e + 1 + m) k hp hbez hD_not_dvd
      (by omega) (by omega) hx hy hprev

theorem mod_eq_of_int_dvd_sub {m a b : ℕ} (h : (m : ℤ) ∣ (b : ℤ) - (a : ℤ)) :
    a % m = b % m := by
  have hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] :=
    Int.modEq_iff_dvd.mpr h
  exact Int.natCast_modEq_iff.mp hmod

theorem polyRootCount_prime_le_natDegree (f U V : ℤ[X]) (D p : ℕ) (hp : p.Prime)
    (hbez : U * f + V * f.derivative = C (D : ℤ)) (hD : ¬ p ∣ D) :
    polyRootCount f p ≤ f.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let fp : (ZMod p)[X] := f.map φ
  have hfp_ne : fp ≠ 0 := by
    intro hzero
    have hmap := congr_arg (Polynomial.map φ) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
    have hfp' : (f.derivative).map φ = 0 := by
      rw [← Polynomial.derivative_map]
      change fp.derivative = 0
      rw [hzero, Polynomial.derivative_zero]
    change U.map φ * fp + V.map φ * (f.derivative).map φ = C (φ (D : ℤ)) at hmap
    rw [hzero, hfp', mul_zero, mul_zero, add_zero] at hmap
    have hD0 : φ (D : ℤ) = 0 := by
      simpa using (congr_arg (fun q ↦ q.coeff 0) hmap).symm
    have hp_dvd : p ∣ D := by
      simpa [φ, ZMod.natCast_eq_zero_iff] using hD0
    exact hD hp_dvd
  rw [polyRootCount_prime_eq_card_zmod f p, Fintype.card_subtype]
  have hsub : (Finset.univ.filter (fun r : ZMod p ↦ f.eval₂ φ r = 0)) ⊆ fp.roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfp_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map]
    exact hr
  calc (Finset.univ.filter (fun r : ZMod p ↦ f.eval₂ φ r = 0)).card
    _ ≤ fp.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card fp.roots := Multiset.toFinset_card_le _
    _ ≤ fp.natDegree := Polynomial.card_roots' fp
    _ ≤ f.natDegree := Polynomial.natDegree_map_le

theorem polyRootCount_prime_pow_le_of_not_dvd (f U V : ℤ[X]) (D p k : ℕ) (hp : p.Prime)
    (hk : 1 ≤ k) (hbez : U * f + V * f.derivative = C (D : ℤ)) (hD : ¬ p ∣ D) :
    polyRootCount f (p ^ k) ≤ f.natDegree := by
  suffices hle : polyRootCount f (p ^ k) ≤ polyRootCount f p from
    le_trans hle (polyRootCount_prime_le_natDegree f U V D p hp hbez hD)
  unfold polyRootCount
  refine Finset.card_le_card_of_injOn (fun r ↦ r % p) ?_ ?_
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    have hp_dvd : (p : ℤ) ∣ f.eval (r : ℤ) := by
      refine dvd_trans ?_ hr.2
      exact Int.natCast_dvd_natCast.mpr ( dvd_pow_self p (by omega) )
    exact ⟨Nat.mod_lt r hp.pos, (dvd_eval_iff_dvd_eval_mod f p r).mp hp_dvd⟩
  · intro r₁ hr₁ r₂ hr₂ hmod
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have hp_sub : ((p ^ 1 : ℕ) : ℤ) ∣ (r₂ : ℤ) - (r₁ : ℤ) := by
      rw [pow_one]
      exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod)
    have hD1 : ¬ p ^ 1 ∣ D := by simpa using hD
    have hpk_sub := hensel_iter_dvd_sub f U V D p 0 k (k - 1) hp hbez hD1 (by omega)
      hr₁.2 hr₂.2 hp_sub
    have h_eq_k : 0 + 1 + (k - 1) = k := by omega
    rw [h_eq_k] at hpk_sub
    have hmod_pk := mod_eq_of_int_dvd_sub hpk_sub
    rwa [Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hmod_pk

theorem polyRootCount_prime_pow_le_of_dvd (f U V : ℤ[X]) (D p k : ℕ) (hp : p.Prime)
    (hD_pos : 0 < D) (hbez : U * f + V * f.derivative = C (D : ℤ)) (hD : p ∣ D) :
    polyRootCount f (p ^ k) ≤ D ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  let e : ℕ := padicValNat p D
  have hpe_dvd : p ^ e ∣ D := pow_padicValNat_dvd
  have hpe1_not_dvd : ¬ p ^ (e + 1) ∣ D := pow_succ_padicValNat_not_dvd hD_pos.ne'
  have hp_le_D : p ≤ D := Nat.le_of_dvd hD_pos hD
  have hpe_le_D : p ^ e ≤ D := Nat.le_of_dvd hD_pos hpe_dvd
  have h_2e1_le : p ^ (2 * e + 1) ≤ D ^ 3 := by
    calc p ^ (2 * e + 1) = p ^ e * p ^ e * p := by ring
      _ ≤ D * D * D := Nat.mul_le_mul (Nat.mul_le_mul hpe_le_D hpe_le_D) hp_le_D
      _ = D ^ 3 := by ring
  by_cases hk : k ≤ 2 * e + 1
  · calc polyRootCount f (p ^ k)
      _ ≤ p ^ k := polyRootCount_le f (p ^ k)
      _ ≤ p ^ (2 * e + 1) := Nat.pow_le_pow_right hp.pos hk
      _ ≤ D ^ 3 := h_2e1_le
  · have hk' : 2 * e + 1 < k := by omega
    suffices hle : polyRootCount f (p ^ k) ≤ p ^ (2 * e + 1) from le_trans hle h_2e1_le
    have h_card_prod :
        (Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ e)).card = p ^ (2 * e + 1) := by
      rw [Finset.card_product, Finset.card_range, Finset.card_range, ← pow_add]
      congr 1
      omega
    rw [← h_card_prod]
    unfold polyRootCount
    refine Finset.card_le_card_of_injOn
      (fun r ↦ (r % p ^ (e + 1), r / p ^ (k - e))) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hr ⊢
      refine ⟨Nat.mod_lt r (pow_pos hp.pos _), ?_⟩
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_add, Nat.add_sub_of_le (by omega)]
      exact hr.1
    · intro r₁ hr₁ r₂ hr₂ hpair
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      simp only [Prod.mk.injEq] at hpair
      have hpe1_sub : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (r₂ : ℤ) - (r₁ : ℤ) :=
        Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hpair.1)
      have h_iter := hensel_iter_dvd_sub f U V D p e k (k - (2 * e + 1)) hp
        hbez hpe1_not_dvd (by omega) hr₁.2 hr₂.2 hpe1_sub
      have h_exp : e + 1 + (k - (2 * e + 1)) = k - e := by omega
      rw [h_exp] at h_iter
      have hmod_ke := mod_eq_of_int_dvd_sub h_iter
      rw [← Nat.div_add_mod r₁ (p ^ (k - e)), ← Nat.div_add_mod r₂ (p ^ (k - e)),
        hpair.2, hmod_ke]

theorem exists_polyRootCount_prime_pow_bound (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0)
    (hf_irr : Irreducible f) :
    ∃ C_f : ℕ, 1 ≤ C_f ∧ ∀ (p k : ℕ), p.Prime → polyRootCount f (p ^ k) ≤ C_f := by
  rcases exists_bezout_derivative_int f hf_deg hf_irr with ⟨U, V, D, hD_pos, hbez⟩
  refine ⟨f.natDegree + D ^ 3 + 1, by omega, fun p k hp ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [polyRootCount_one]
  · by_cases hD : p ∣ D
    · have := polyRootCount_prime_pow_le_of_dvd f U V D p k hp hD_pos hbez hD
      omega
    · have := polyRootCount_prime_pow_le_of_not_dvd f U V D p k hp hk hbez hD
      omega

/-
## 2. Number Field Construction and Agreement at Good Primes via Kummer-Dedekind
-/

def ringHomQuotSpanNatEquiv (R : Type*) [CommRing R] (n : ℕ) :
    (R ⧸ Ideal.span {(n : R)} →+* ZMod n) ≃ (R →+* ZMod n) where
  toFun φ := φ.comp (Ideal.Quotient.mk (Ideal.span {(n : R)}))
  invFun ψ := Ideal.Quotient.lift (Ideal.span {(n : R)}) ψ (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨b, rfl⟩
    simp)
  left_inv φ := by
    ext x
    rfl
  right_inv ψ := by
    ext r
    rfl

noncomputable def ringHomQuotSpanPolyZModEquiv (n : ℕ) (P : (ZMod n)[X]) :
    ((ZMod n)[X] ⧸ Ideal.span {P} →+* ZMod n) ≃ {r : ZMod n // P.eval r = 0} where
  toFun φ :=
    ⟨φ (Ideal.Quotient.mk (Ideal.span {P}) X), by
      let ψ : (ZMod n)[X] →+* ZMod n := φ.comp (Ideal.Quotient.mk (Ideal.span {P}))
      have hC : ψ.comp C = RingHom.id (ZMod n) := Subsingleton.elim _ _
      have heval : ∀ Q : (ZMod n)[X], ψ Q = Q.eval (ψ X) := by
        intro Q
        calc ψ Q = ψ (Q.eval₂ C X) := by rw [Polynomial.eval₂_C_X]
          _ = Q.eval₂ (ψ.comp C) (ψ X) := Polynomial.hom_eval₂ Q C ψ X
          _ = Q.eval (ψ X) := by rw [hC]; rfl
      have hP : ψ P = 0 := by
        dsimp [ψ]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self P), map_zero]
      exact (heval P).symm.trans hP⟩
  invFun r :=
    Ideal.Quotient.lift (Ideal.span {P}) (Polynomial.evalRingHom r.1) (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨b, rfl⟩
      simp [r.2])
  left_inv φ := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp
  right_inv r := by
    ext
    simp

theorem polyRootCount_integralNormalization_eq (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0)
    (p : ℕ) [Fact p.Prime] (hp_lc : ¬ p ∣ f.leadingCoeff.natAbs) :
    polyRootCount f.integralNormalization p = polyRootCount f p := by
  rw [polyRootCount_eq_natCard_zmod, polyRootCount_eq_natCard_zmod]
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hdeg1 : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr hf_deg
  let c : ZMod p := φ f.leadingCoeff
  have hc_ne : c ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ f.leadingCoeff :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff p).mp h0
    exact hp_lc (Int.natCast_dvd.mp hdvd)
  have h_iff : ∀ r : ZMod p,
      f.integralNormalization.eval₂ φ (c * r) = 0 ↔ f.eval₂ φ r = 0 := by
    intro r
    have h_ident := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hdeg1 φ r
    change f.integralNormalization.eval₂ φ (c * r) =
      c ^ (f.natDegree - 1) * f.eval₂ φ r at h_ident
    rw [h_ident, mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ hc_ne)
  refine Nat.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨c⁻¹ * y, by
        rw [← h_iff]
        simpa [mul_inv_cancel_left₀ hc_ne] using hy⟩
      invFun := fun ⟨r, hr⟩ ↦ ⟨c * r, (h_iff r).mpr hr⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (mul_inv_cancel_left₀ hc_ne y)
      right_inv := fun ⟨r, _⟩ ↦ Subtype.ext (inv_mul_cancel_left₀ hc_ne r) }

theorem idealQuotCount_prime_eq_polyRootCount_minpoly {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    idealQuotCount (𝓞 K) p = polyRootCount (minpoly ℤ θ) p := by
  rw [idealQuotCount_prime, polyRootCount_eq_natCard_zmod]
  let P : (ZMod p)[X] := (minpoly ℤ θ).map (Int.castRingHom (ZMod p))
  have e1 : (𝓞 K →+* ZMod p) ≃ (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)} →+* ZMod p) :=
    (ringHomQuotSpanNatEquiv (𝓞 K) p).symm
  have e2 : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)} →+* ZMod p) ≃
      ((ZMod p)[X] ⧸ Ideal.span {P} →+* ZMod p) :=
    { toFun := fun φ ↦ φ.comp (RingOfIntegers.ZModXQuotSpanEquivQuotSpan hp).toRingHom
      invFun := fun ψ ↦ ψ.comp (RingOfIntegers.ZModXQuotSpanEquivQuotSpan hp).symm.toRingHom
      left_inv := fun φ ↦ RingHom.ext (fun x ↦ by simp)
      right_inv := fun ψ ↦ RingHom.ext (fun x ↦ by simp) }
  have e3 : ((ZMod p)[X] ⧸ Ideal.span {P} →+* ZMod p) ≃ {r : ZMod p // P.eval r = 0} :=
    ringHomQuotSpanPolyZModEquiv p P
  have e4 : {r : ZMod p // P.eval r = 0} ≃
      {r : ZMod p // (minpoly ℤ θ).eval₂ (Int.castRingHom (ZMod p)) r = 0} :=
    Equiv.subtypeEquivRight (fun r ↦ by simp [P, Polynomial.eval_map])
  exact Nat.card_congr (((e1.trans e2).trans e3).trans e4)

theorem exponent_ne_zero_of_adjoin_eq_top {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (hadj : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    RingOfIntegers.exponent θ ≠ 0 := by
  have hAx : IsIntegral ℤ θ := θ.isIntegral
  have hne₁ : aeval (θ : K) (Polynomial.derivative (minpoly ℚ (θ : K))) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ (θ : K)).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hne₂ : (aeval θ (Polynomial.derivative (minpoly ℤ θ)) : K) ≠ 0 := by
    change algebraMap (𝓞 K) K (aeval θ (Polynomial.derivative (minpoly ℤ θ))) ≠ 0
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hAx, Polynomial.derivative_map,
      aeval_map_algebraMap, aeval_algebraMap_apply] at hne₁
  have hspan_ne_bot : Ideal.span {aeval θ (Polynomial.derivative (minpoly ℤ θ))} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact fun h0 ↦ hne₂ (by simp [h0])
  have hmul := conductor_mul_differentIdeal ℤ ℚ K θ hadj
  have hcond_ne_bot : conductor ℤ θ ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.bot_mul] at hmul
    exact hspan_ne_bot hmul.symm
  have hunder_ne_bot : Ideal.under ℤ (conductor ℤ θ) ≠ ⊥ :=
    Ideal.under_ne_bot ℤ hcond_ne_bot
  rw [RingOfIntegers.exponent, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors,
    mem_nonZeroDivisors_iff_ne_zero]
  exact hunder_ne_bot

theorem exists_good_modulus_of_adjoin_root {K : Type*} [Field K] [NumberField K]
    (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0) (hf_irr : Irreducible f)
    (α : K) (hα_root : aeval α f = 0) (hα_adj : Algebra.adjoin ℚ {α} = ⊤)
    (hfinrank : Module.finrank ℚ K = f.natDegree) :
    ∃ B : ℕ, 0 < B ∧
      ∀ p : ℕ, [Fact p.Prime] → ¬ p ∣ B → idealQuotCount (𝓞 K) p = polyRootCount f p := by
  have hx_eval : aeval (algebraMap ℤ K f.leadingCoeff * α) f.integralNormalization = 0 :=
    Polynomial.integralNormalization_aeval_eq_zero hα_root (fun _ h ↦
      (FaithfulSMul.algebraMap_injective ℤ K).eq_iff.mp (by simpa using h))
  have hf_monic : f.integralNormalization.Monic :=
    Polynomial.monic_integralNormalization hf_irr.ne_zero
  have hx_int : IsIntegral ℤ (algebraMap ℤ K f.leadingCoeff * α) :=
    ⟨f.integralNormalization, hf_monic, hx_eval⟩
  obtain ⟨θ, hθ_coe⟩ : ∃ θ : 𝓞 K, (θ : K) = algebraMap ℤ K f.leadingCoeff * α :=
    ⟨⟨_, hx_int⟩, rfl⟩
  have hθ_int : IsIntegral ℤ (θ : K) := θ.isIntegral_coe
  have hθ_eval : aeval (θ : K) f.integralNormalization = 0 := hθ_coe.symm ▸ hx_eval
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_irr.ne_zero
  have hlc_Q_ne : (algebraMap ℤ ℚ f.leadingCoeff) ≠ 0 := by
    simpa using hlc_ne
  have hα_mem : α ∈ Algebra.adjoin ℚ {(θ : K)} := by
    have hθ_mem : (θ : K) ∈ Algebra.adjoin ℚ {(θ : K)} :=
      Algebra.self_mem_adjoin_singleton ℚ (θ : K)
    have h_eq : (algebraMap ℤ ℚ f.leadingCoeff)⁻¹ • (θ : K) = α := by
      rw [Algebra.smul_def, hθ_coe, IsScalarTower.algebraMap_apply ℤ ℚ K, ← mul_assoc,
        ← map_mul, inv_mul_cancel₀ hlc_Q_ne, map_one, one_mul]
    rw [← h_eq]
    exact Subalgebra.smul_mem _ hθ_mem _
  have hadj : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    rw [eq_top_iff, ← hα_adj, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hα_mem
  have hx_int_Q : IsIntegral ℚ (θ : K) := Algebra.IsIntegral.isIntegral (θ : K)
  have hdeg_Q : (minpoly ℚ (θ : K)).natDegree = f.natDegree := by
    have h1 : (PowerBasis.ofAdjoinEqTop' hx_int_Q hadj).dim = (minpoly ℚ (θ : K)).natDegree :=
      PowerBasis.ofAdjoinEqTop'_dim hx_int_Q hadj
    have h2 : Module.finrank ℚ K = (PowerBasis.ofAdjoinEqTop' hx_int_Q hadj).dim :=
      (PowerBasis.ofAdjoinEqTop' hx_int_Q hadj).finrank
    omega
  have hdeg_Z : (minpoly ℤ (θ : K)).natDegree = f.integralNormalization.natDegree := by
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ_int
    have hmonic : (minpoly ℤ (θ : K)).Monic := minpoly.monic hθ_int
    have hdeg_map : (minpoly ℚ (θ : K)).natDegree = (minpoly ℤ (θ : K)).natDegree := by
      rw [hmap, hmonic.natDegree_map]
    rw [Polynomial.natDegree_integralNormalization, ← hdeg_Q, hdeg_map]
  have hminpoly_coe : minpoly ℤ (θ : K) = f.integralNormalization :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hθ_int) hf_monic
      (minpoly.isIntegrallyClosed_dvd hθ_int hθ_eval) hdeg_Z.symm.le).symm
  have hminpoly : minpoly ℤ θ = f.integralNormalization := by
    rw [← RingOfIntegers.minpoly_coe θ, hminpoly_coe]
  have hexp_ne : RingOfIntegers.exponent θ ≠ 0 :=
    exponent_ne_zero_of_adjoin_eq_top θ hadj
  refine ⟨f.leadingCoeff.natAbs * RingOfIntegers.exponent θ,
    Nat.mul_pos (Int.natAbs_pos.mpr hlc_ne) (Nat.pos_of_ne_zero hexp_ne), ?_⟩
  intro p hp hpB
  have hp_lc : ¬ p ∣ f.leadingCoeff.natAbs := fun hdvd ↦ hpB (dvd_mul_of_dvd_left hdvd _)
  have hp_exp : ¬ p ∣ RingOfIntegers.exponent θ := fun hdvd ↦ hpB (dvd_mul_of_dvd_right hdvd _)
  rw [idealQuotCount_prime_eq_polyRootCount_minpoly θ p hp_exp, hminpoly,
    polyRootCount_integralNormalization_eq f hf_deg p hp_lc]

theorem exists_numberField_idealQuotCount_eq_polyRootCount (f : ℤ[X])
    (hf_deg : f.natDegree ≠ 0) (hf_irr : Irreducible f) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (B : ℕ), 0 < B ∧
      ∀ p : ℕ, [Fact p.Prime] → ¬ p ∣ B → idealQuotCount (𝓞 K) p = polyRootCount f p := by
  have hf_prim : f.IsPrimitive := hf_irr.isPrimitive hf_deg
  let fQ : ℚ[X] := f.map (algebraMap ℤ ℚ)
  have hfQ_irr : Irreducible fQ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim).mp hf_irr
  have : Fact (Irreducible fQ) := ⟨hfQ_irr⟩
  let α : AdjoinRoot fQ := AdjoinRoot.root fQ
  have hα_root : aeval α f = 0 := by
    rw [aeval_def, IsScalarTower.algebraMap_eq ℤ ℚ (AdjoinRoot fQ), ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root fQ
  have hα_adj : Algebra.adjoin ℚ {α} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  have hfinrank : Module.finrank ℚ (AdjoinRoot fQ) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hfQ_irr.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim hfQ_irr.ne_zero]
    exact f.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int
  rcases exists_good_modulus_of_adjoin_root f hf_deg hf_irr α hα_root hα_adj hfinrank with
    ⟨B, hB_pos, hB⟩
  exact ⟨AdjoinRoot fQ, inferInstance, inferInstance, B, hB_pos, hB⟩

/-
## 3. Ideal Möbius Norm-Coefficient Inverse and Prime-Power Estimates
-/

theorem ideal_eq_one_of_mul_eq_one {R : Type*} [CommSemiring R] {I J : Ideal R}
    (h : I * J = 1) : I = 1 := by
  rw [Ideal.one_eq_top] at h ⊢
  exact top_le_iff.mp (h ▸ Ideal.mul_le_left)

theorem finite_normFiber (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) = n}.Finite :=
  (Ideal.finite_setOfPred_absNorm_eq n).preimage Subtype.val_injective.injOn

noncomputable def normFiber (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Finset ((Ideal (𝓞 K))⁰) :=
  (finite_normFiber K n).toFinset

@[simp]
theorem mem_normFiber {K : Type*} [Field K] [NumberField K] {I : (Ideal (𝓞 K))⁰} {n : ℕ} :
    I ∈ normFiber K n ↔ Ideal.absNorm (I : Ideal (𝓞 K)) = n := by
  simp [normFiber]

@[simp]
theorem normFiber_zero (K : Type*) [Field K] [NumberField K] : normFiber K 0 = ∅ := by
  ext I
  rw [mem_normFiber]
  constructor
  · intro hI
    exact (mem_nonZeroDivisors_iff_ne_zero.mp I.property (Ideal.absNorm_eq_zero_iff.mp hI)).elim
  · simp

@[simp]
theorem normFiber_one (K : Type*) [Field K] [NumberField K] : normFiber K 1 = {1} := by
  ext I
  simp [Ideal.absNorm_eq_one_iff, Subtype.ext_iff]

theorem card_normFiber_eq_idealQuotCount (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) :
    (normFiber K n).card = idealQuotCount (𝓞 K) n := by
  rw [idealQuotCount_ringOfIntegers_eq_card_absNorm₀ K hn]
  have hcoe : (normFiber K n : Set ((Ideal (𝓞 K))⁰)) =
      {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) = n} := by
    ext I
    simp
  rw [← Set.ncard_coe_finset, hcoe, ← Nat.card_coe_set_eq]
  rfl

theorem finite_setOf_ideal_mul_eq {K : Type*} [Field K] [NumberField K] (A : (Ideal (𝓞 K))⁰) :
    {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ | p.1 * p.2 = A}.Finite := by
  let _ : Fintype {I : Ideal (𝓞 K) // I ∣ (A : Ideal (𝓞 K))} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd _ (nonZeroDivisors.coe_ne_zero A)
  have hdvd : {I : Ideal (𝓞 K) | I ∣ (A : Ideal (𝓞 K))}.Finite :=
    Set.Finite.ofFinset
      (Finset.univ.image (Subtype.val : {I : Ideal (𝓞 K) // I ∣ (A : Ideal (𝓞 K))} → _))
      (by simp)
  refine Set.Finite.of_finite_image (f := fun p ↦ ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
    (hdvd.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.2 : Ideal (𝓞 K)), by simpa using congrArg Subtype.val hp.symm⟩
  · rintro p hp q hq hpq
    have h1 : p.1 = q.1 := Subtype.ext hpq
    have h2 : p.2 = q.2 := by
      refine mul_left_cancel (a := p.1) ?_
      rw [hp, ← hq, h1]
    exact Prod.ext h1 h2

noncomputable def idealDivisorsAntidiagonal {K : Type*} [Field K] [NumberField K]
    (A : (Ideal (𝓞 K))⁰) : Finset ((Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰) :=
  (finite_setOf_ideal_mul_eq A).toFinset

@[simp]
theorem mem_idealDivisorsAntidiagonal {K : Type*} [Field K] [NumberField K]
    {A : (Ideal (𝓞 K))⁰} {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰} :
    p ∈ idealDivisorsAntidiagonal A ↔ p.1 * p.2 = A := by
  simp [idealDivisorsAntidiagonal]

theorem fst_dvd_of_mem_idealDivisorsAntidiagonal {K : Type*} [Field K] [NumberField K]
    {A : (Ideal (𝓞 K))⁰} {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰}
    (hp : p ∈ idealDivisorsAntidiagonal A) :
    (p.1 : Ideal (𝓞 K)) ∣ (A : Ideal (𝓞 K)) :=
  ⟨(p.2 : Ideal (𝓞 K)), by
    simpa using congrArg Subtype.val (mem_idealDivisorsAntidiagonal.mp hp).symm⟩

@[simp]
theorem idealDivisorsAntidiagonal_one {K : Type*} [Field K] [NumberField K] :
    idealDivisorsAntidiagonal (1 : (Ideal (𝓞 K))⁰) = {(1, 1)} := by
  ext p
  simp only [mem_idealDivisorsAntidiagonal, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · intro h
    refine ⟨Subtype.ext (ideal_eq_one_of_mul_eq_one (congrArg Subtype.val h)),
      Subtype.ext (ideal_eq_one_of_mul_eq_one (I := (p.2 : Ideal (𝓞 K)))
        (J := (p.1 : Ideal (𝓞 K))) ?_)⟩
    simpa [mul_comm] using congrArg Subtype.val h
  · rintro ⟨h1, h2⟩
    rw [h1, h2, mul_one]

theorem sum_moebius_idealDivisorsAntidiagonal_of_ne_one {K : Type*} [Field K] [NumberField K]
    {A : (Ideal (𝓞 K))⁰} (hA : A ≠ 1) :
    ∑ p ∈ idealDivisorsAntidiagonal A,
      UniqueFactorizationMonoid.moebius ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = 0 := by
  classical
  have hA0 : (A : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero A
  set P : Finset (Ideal (𝓞 K)) :=
    (UniqueFactorizationMonoid.normalizedFactors (A : Ideal (𝓞 K))).toFinset with hPdef
  have hPne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, hPdef, Ne, Multiset.toFinset_eq_empty,
      UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff hA0, Ideal.isUnit_iff]
    exact fun h ↦ hA (Subtype.ext (by simpa [Ideal.one_eq_top] using h))
  rw [← Finset.sum_filter_of_ne
    (p := fun p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ ↦ Squarefree ((p.1 : Ideal (𝓞 K))))
    (fun p _ hp ↦ by
      by_contra hcon
      exact hp (UniqueFactorizationMonoid.moebius_of_not_squarefree hcon))]
  have hreindex : ∑ p ∈ {p ∈ idealDivisorsAntidiagonal A | Squarefree ((p.1 : Ideal (𝓞 K)))},
      UniqueFactorizationMonoid.moebius ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      ∑ S ∈ P.powerset, (-1 : ℤ) ^ S.card := by
    refine Finset.sum_nbij
      (fun p ↦ (UniqueFactorizationMonoid.normalizedFactors ((p.1 : Ideal (𝓞 K)))).toFinset)
      ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hp0 : ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero p.1
      refine Finset.mem_powerset.mpr ?_
      rw [hPdef]
      exact Multiset.toFinset_subset.mpr (Multiset.subset_of_le
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hp0 hA0).mp
          (fst_dvd_of_mem_idealDivisorsAntidiagonal hp.1)))
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      have hp0 : ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero p.1
      have hq0 : ((q.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero q.1
      have hpq' :
          (UniqueFactorizationMonoid.normalizedFactors ((p.1 : Ideal (𝓞 K)))).toFinset =
          (UniqueFactorizationMonoid.normalizedFactors ((q.1 : Ideal (𝓞 K)))).toFinset := hpq
      have hfac : UniqueFactorizationMonoid.normalizedFactors ((p.1 : Ideal (𝓞 K))) =
          UniqueFactorizationMonoid.normalizedFactors ((q.1 : Ideal (𝓞 K))) := by
        rw [← ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hp0).mp hp.2).dedup,
          ← ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hq0).mp hq.2).dedup,
          ← Multiset.toFinset_val, ← Multiset.toFinset_val, hpq']
      have hassoc : Associated ((p.1 : Ideal (𝓞 K))) ((q.1 : Ideal (𝓞 K))) := by
        have h := (UniqueFactorizationMonoid.prod_normalizedFactors hp0).symm
        rw [hfac] at h
        exact h.trans (UniqueFactorizationMonoid.prod_normalizedFactors hq0)
      have h1 : p.1 = q.1 := Subtype.ext (associated_iff_eq.mp hassoc)
      have h2 : p.2 = q.2 := by
        refine mul_left_cancel (a := p.1) ?_
        rw [mem_idealDivisorsAntidiagonal.mp hp.1, ← mem_idealDivisorsAntidiagonal.mp hq.1, h1]
      exact Prod.ext h1 h2
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powerset] at hS
      have hsub : (S.val : Multiset (Ideal (𝓞 K))) ⊆
          UniqueFactorizationMonoid.normalizedFactors (A : Ideal (𝓞 K)) :=
        fun _ hx ↦ Multiset.mem_toFinset.mp (hS (Finset.mem_val.mp hx))
      have hB0 : S.val.prod ≠ 0 :=
        UniqueFactorizationMonoid.prod_ne_zero_of_subset_normalizedFactors hsub
      have hBfac : UniqueFactorizationMonoid.normalizedFactors S.val.prod = S.val :=
        UniqueFactorizationMonoid.normalizedFactors_prod_eq_self_of_subset hsub
      obtain ⟨C, hC⟩ : S.val.prod ∣ (A : Ideal (𝓞 K)) :=
        (Multiset.prod_dvd_prod_of_le ((Multiset.le_iff_subset S.nodup).mpr hsub)).trans
          (UniqueFactorizationMonoid.prod_normalizedFactors hA0).dvd
      have hC0 : C ≠ 0 := by
        rintro rfl
        exact hA0 (by rw [hC, mul_zero])
      refine ⟨(⟨S.val.prod, mem_nonZeroDivisors_of_ne_zero hB0⟩,
        ⟨C, mem_nonZeroDivisors_of_ne_zero hC0⟩), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨mem_idealDivisorsAntidiagonal.mpr (Subtype.ext (by simpa using hC.symm)), ?_⟩
        exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hB0).mpr
          (by rw [hBfac]; exact S.nodup)
      · have hval : (UniqueFactorizationMonoid.normalizedFactors S.val.prod).toFinset = S := by
          rw [hBfac, Finset.val_toFinset]
        exact hval
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hp0 : ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero p.1
      rw [hp.2.moebius_eq, UniqueFactorizationMonoid.factors_eq_normalizedFactors,
        Multiset.toFinset_card_of_nodup
          ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hp0).mp hp.2)]
  rw [hreindex]
  exact Finset.sum_powerset_neg_one_pow_card_of_nonempty hPne

noncomputable def a_arith (K : Type*) [Field K] [NumberField K] : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ∑ _I ∈ normFiber K n, (1 : ℝ), by simp [normFiber_zero]⟩

noncomputable def a_inv (K : Type*) [Field K] [NumberField K] : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ∑ I ∈ normFiber K n, (UniqueFactorizationMonoid.moebius (I : Ideal (𝓞 K)) : ℝ),
    by simp [normFiber_zero]⟩

theorem a_arith_apply (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    a_arith K n = ∑ _I ∈ normFiber K n, (1 : ℝ) := rfl

theorem a_arith_apply_of_pos (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 1 ≤ n) :
    a_arith K n = (idealQuotCount (𝓞 K) n : ℝ) := by
  rw [a_arith_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_normFiber_eq_idealQuotCount K hn]

theorem a_inv_apply (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    a_inv K n = ∑ I ∈ normFiber K n, (UniqueFactorizationMonoid.moebius (I : Ideal (𝓞 K)) : ℝ) :=
  rfl

@[simp]
theorem a_inv_one (K : Type*) [Field K] [NumberField K] : a_inv K 1 = 1 := by
  rw [a_inv_apply, normFiber_one, Finset.sum_singleton, Submonoid.coe_one,
    UniqueFactorizationMonoid.moebius_one, Int.cast_one]

theorem isMultiplicative_a_arith (K : Type*) [Field K] [NumberField K] :
    (a_arith K).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [a_arith_apply_of_pos K le_rfl, idealQuotCount_one, Nat.cast_one], ?_⟩
  intro m n hm hn hcop
  rw [a_arith_apply_of_pos K (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hm hn)),
    a_arith_apply_of_pos K (Nat.one_le_iff_ne_zero.mpr hm),
    a_arith_apply_of_pos K (Nat.one_le_iff_ne_zero.mpr hn),
    idealQuotCount_mul_of_coprime (𝓞 K) hcop, Nat.cast_mul]

theorem a_inv_mul_a_arith (K : Type*) [Field K] [NumberField K] :
    a_inv K * a_arith K = 1 := by
  ext n
  rcases n with _ | n
  · simp
  have hconv : (a_inv K * a_arith K) (n + 1) =
      ∑ A ∈ normFiber K (n + 1),
        ∑ p ∈ idealDivisorsAntidiagonal A,
          (UniqueFactorizationMonoid.moebius ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) := by
    simp only [ArithmeticFunction.mul_apply, a_inv_apply, a_arith_apply, mul_one,
      Finset.sum_mul_sum, Finset.sum_sigma']
    symm
    refine Finset.sum_nbij'
      (fun ⟨A, p⟩ ↦
        ⟨(Ideal.absNorm (p.1 : Ideal (𝓞 K)), Ideal.absNorm (p.2 : Ideal (𝓞 K))),
          ⟨p.1, p.2⟩⟩)
      (fun ⟨_d, ⟨B, C⟩⟩ ↦ ⟨B * C, (B, C)⟩) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Finset.mem_sigma, mem_normFiber, mem_idealDivisorsAntidiagonal,
        Nat.mem_divisorsAntidiagonal] <;>
      aesop (add simp [map_mul])
  rw [hconv]
  by_cases hn1 : n + 1 = 1
  · rw [hn1, normFiber_one, Finset.sum_singleton, idealDivisorsAntidiagonal_one,
      Finset.sum_singleton, Submonoid.coe_one, UniqueFactorizationMonoid.moebius_one,
      Int.cast_one, ArithmeticFunction.one_one]
  · rw [ArithmeticFunction.one_apply_ne hn1]
    refine Finset.sum_eq_zero (fun A hA ↦ ?_)
    have hA1 : A ≠ 1 := by
      rintro rfl
      have := mem_normFiber.mp hA
      simp at this
      omega
    exact_mod_cast sum_moebius_idealDivisorsAntidiagonal_of_ne_one hA1

theorem a_arith_mul_a_inv (K : Type*) [Field K] [NumberField K] :
    a_arith K * a_inv K = 1 := by
  rw [mul_comm, a_inv_mul_a_arith]

theorem isMultiplicative_a_inv (K : Type*) [Field K] [NumberField K] :
    (a_inv K).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨a_inv_one K, ?_⟩
  intro m n hm0 hn0 hcop
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  simp only [a_inv_apply]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij'
    (fun p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ ↦ p.1 * p.2)
    (fun I : (Ideal (𝓞 K))⁰ ↦
      (⟨(I : Ideal (𝓞 K)) ⊔ Ideal.span {(m : 𝓞 K)},
        mem_nonZeroDivisors_of_ne_zero (fun hbot ↦ by
          have hm_mem : (m : 𝓞 K) ∈ (I : Ideal (𝓞 K)) ⊔ Ideal.span {(m : 𝓞 K)} :=
            Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
          rw [hbot, Ideal.zero_eq_bot, Ideal.mem_bot, Nat.cast_eq_zero] at hm_mem
          exact hm0 hm_mem)⟩,
       ⟨(I : Ideal (𝓞 K)) ⊔ Ideal.span {(n : 𝓞 K)},
        mem_nonZeroDivisors_of_ne_zero (fun hbot ↦ by
          have hn_mem : (n : 𝓞 K) ∈ (I : Ideal (𝓞 K)) ⊔ Ideal.span {(n : 𝓞 K)} :=
            Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
          rw [hbot, Ideal.zero_eq_bot, Ideal.mem_bot, Nat.cast_eq_zero] at hn_mem
          exact hn0 hn_mem)⟩))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I₁, I₂⟩ hI
    rw [Finset.mem_product, mem_normFiber, mem_normFiber] at hI
    rw [mem_normFiber, Submonoid.coe_mul, map_mul, hI.1, hI.2]
  · intro I hI
    rw [mem_normFiber] at hI
    have hcard : Nat.card (𝓞 K ⧸ (I : Ideal (𝓞 K))) = m * n := hI
    have hsup := natCard_quotient_sup_span_eq hm hn hcop hcard
    rw [Finset.mem_product, mem_normFiber, mem_normFiber]
    exact hsup
  · rintro ⟨I₁, I₂⟩ hI
    rw [Finset.mem_product, mem_normFiber, mem_normFiber] at hI
    have hm_mem : (m : 𝓞 K) ∈ (I₁ : Ideal (𝓞 K)) :=
      natCast_mem_of_natCard_quotient_eq hI.1
    have hn_mem : (n : 𝓞 K) ∈ (I₂ : Ideal (𝓞 K)) :=
      natCast_mem_of_natCard_quotient_eq hI.2
    have hcop_ideal : IsCoprime (I₁ : Ideal (𝓞 K)) (I₂ : Ideal (𝓞 K)) :=
      isCoprime_ideal_of_natCast_mem hcop hm_mem hn_mem
    have hmul_inf : (I₁ : Ideal (𝓞 K)) * (I₂ : Ideal (𝓞 K)) =
        (I₁ : Ideal (𝓞 K)) ⊓ (I₂ : Ideal (𝓞 K)) :=
      Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hcop_ideal)
    exact Prod.ext
      (Subtype.ext (by
        change ((I₁ : Ideal (𝓞 K)) * (I₂ : Ideal (𝓞 K))) ⊔ Ideal.span {(m : 𝓞 K)} = I₁
        rw [hmul_inf]
        exact inf_sup_span_natCast_left hcop hm_mem hn_mem))
      (Subtype.ext (by
        change ((I₁ : Ideal (𝓞 K)) * (I₂ : Ideal (𝓞 K))) ⊔ Ideal.span {(n : 𝓞 K)} = I₂
        rw [hmul_inf]
        exact inf_sup_span_natCast_right hcop hm_mem hn_mem))
  · intro I hI
    rw [mem_normFiber] at hI
    have hcard : Nat.card (𝓞 K ⧸ (I : Ideal (𝓞 K))) = m * n := hI
    have hm_mem : (m : 𝓞 K) ∈ (I : Ideal (𝓞 K)) ⊔ Ideal.span {(m : 𝓞 K)} :=
      Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hn_mem : (n : 𝓞 K) ∈ (I : Ideal (𝓞 K)) ⊔ Ideal.span {(n : 𝓞 K)} :=
      Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hcop_ideal : IsCoprime
        ((I : Ideal (𝓞 K)) ⊔ Ideal.span {(m : 𝓞 K)})
        ((I : Ideal (𝓞 K)) ⊔ Ideal.span {(n : 𝓞 K)}) :=
      isCoprime_ideal_of_natCast_mem hcop hm_mem hn_mem
    refine Subtype.ext ?_
    change ((I : Ideal (𝓞 K)) ⊔ Ideal.span {(m : 𝓞 K)}) *
      ((I : Ideal (𝓞 K)) ⊔ Ideal.span {(n : 𝓞 K)}) = I
    rw [Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hcop_ideal)]
    exact sup_span_inf_sup_span_of_mul_mem hcop (natCast_mem_of_natCard_quotient_eq hcard)
  · rintro ⟨I₁, I₂⟩ hI
    rw [Finset.mem_product, mem_normFiber, mem_normFiber] at hI
    have hm_mem : (m : 𝓞 K) ∈ (I₁ : Ideal (𝓞 K)) :=
      natCast_mem_of_natCard_quotient_eq hI.1
    have hn_mem : (n : 𝓞 K) ∈ (I₂ : Ideal (𝓞 K)) :=
      natCast_mem_of_natCard_quotient_eq hI.2
    have hcop_ideal : IsCoprime (I₁ : Ideal (𝓞 K)) (I₂ : Ideal (𝓞 K)) :=
      isCoprime_ideal_of_natCast_mem hcop hm_mem hn_mem
    rw [Submonoid.coe_mul, hcop_ideal.isRelPrime.moebius_mul, Int.cast_mul]

noncomputable def primesAbove (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)

noncomputable def degSum (K : Type*) [Field K] [NumberField K]
    (S : Finset (Ideal (𝓞 K))) : ℕ :=
  ∑ Q ∈ S, Q.inertiaDeg ℤ

theorem card_primesAbove_le_finrank (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    (primesAbove K p).card ≤ Module.finrank ℚ K := by
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  calc
    (primesAbove K p).card = ∑ _q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K), Set.ncard_coe_finset]
      rfl
    _ ≤ ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
      Finset.sum_le_sum fun q _ ↦ Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Ideal.ramificationIdx_pos q.1 ℤ).ne'
          (Ideal.inertiaDeg_pos q.1 ℤ).ne')
    _ = Module.finrank ℤ (𝓞 K) :=
      Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
    _ = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K

theorem prime_and_absNorm_of_mem_primesAbove {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {Q : Ideal (𝓞 K)} (hQ : Q ∈ primesAbove K p) :
    Prime Q ∧ Ideal.absNorm Q = p ^ (Q.inertiaDeg ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  rcases (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mp hQ with ⟨hQ_prime, hQ_over⟩
  have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q
  have hPrime : Prime Q := Ideal.prime_of_isPrime hQ_ne_bot hQ_prime
  have hunder : Ideal.under ℤ Q = Ideal.span {(p : ℤ)} :=
    (Ideal.over_def Q (Ideal.span {(p : ℤ)})).symm
  have hnorm : Ideal.absNorm Q = p ^ (Q.inertiaDeg ℤ) := by
    rw [← Ideal.absNorm_pow_inertiaDeg (Ideal.under ℤ Q) Q, hunder,
      Ideal.absNorm_span_singleton]
    simp
  exact ⟨hPrime, hnorm⟩

theorem mem_primesAbove_of_mem_normalizedFactors_of_absNorm_prime_pow
    {K : Type*} [Field K] [NumberField K] {p k : ℕ} (hp : p.Prime)
    {I : (Ideal (𝓞 K))⁰} (hI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ k)
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))) :
    Q ∈ primesAbove K p := by
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hPrime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
  have hQ_ne_bot : Q ≠ ⊥ := hPrime.ne_zero
  have hQ_isPrime : Q.IsPrime := Ideal.isPrime_of_prime hPrime
  have : NeZero Q := ⟨hQ_ne_bot⟩
  let q : ℕ := Ideal.absNorm (Ideal.under ℤ Q)
  have hq_prime : q.Prime := Nat.absNorm_under_prime Q
  have hnorm_Q : Ideal.absNorm Q = q ^ (Q.inertiaDeg ℤ) :=
    (Ideal.absNorm_pow_inertiaDeg (Ideal.under ℤ Q) Q).symm
  have hq_dvd_Q : q ∣ Ideal.absNorm Q := by
    rw [hnorm_Q]
    exact dvd_pow_self q (Ideal.inertiaDeg_pos Q ℤ).ne'
  have hQ_dvd_I : Q ∣ (I : Ideal (𝓞 K)) :=
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
  have hq_dvd_pk : q ∣ p ^ k := by
    rw [← hI]
    exact dvd_trans hq_dvd_Q (map_dvd Ideal.absNorm hQ_dvd_I)
  have hqp : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hq_dvd_pk)
  have hunder : Ideal.under ℤ Q = Ideal.span {(p : ℤ)} := by
    rw [← Int.ideal_span_absNorm_eq_self (Ideal.under ℤ Q)]
    change Ideal.span {(q : ℤ)} = Ideal.span {(p : ℤ)}
    rw [hqp]
  exact (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mpr ⟨hQ_isPrime, ⟨hunder.symm⟩⟩

theorem a_inv_prime_pow_eq_sum_powerset (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a_inv K (p ^ k) =
      ∑ S ∈ (primesAbove K p).powerset with degSum K S = k, (-1 : ℝ) ^ S.card := by
  classical
  rw [a_inv_apply]
  rw [← Finset.sum_filter_of_ne
    (p := fun I : (Ideal (𝓞 K))⁰ ↦ Squarefree (I : Ideal (𝓞 K)))
    (fun I _ hI ↦ by
      by_contra hcon
      exact hI (by simp [UniqueFactorizationMonoid.moebius_of_not_squarefree hcon]))]
  refine Finset.sum_nbij
    (fun I ↦ (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).toFinset)
    ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_filter, mem_normFiber] at hI
    have hI0 : (I : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
    have hnodup : (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI0).mp hI.2
    let S := (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).toFinset
    have hS_sub : S ⊆ primesAbove K p := by
      intro Q hQ
      exact mem_primesAbove_of_mem_normalizedFactors_of_absNorm_prime_pow hp hI.1
        (Multiset.mem_toFinset.mp hQ)
    have hS_val : S.val = UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K)) := by
      rw [Multiset.toFinset_val, hnodup.dedup]
    have hprod : S.val.prod = (I : Ideal (𝓞 K)) := by
      rw [hS_val]
      exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
    have hprod_finset : S.val.prod = ∏ Q ∈ S, Q := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    have hnorm_prod : Ideal.absNorm S.val.prod = p ^ (degSum K S) := by
      rw [hprod_finset, degSum, map_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl (fun Q hQ ↦ ?_)
      exact (prime_and_absNorm_of_mem_primesAbove hp (hS_sub hQ)).2
    have hdeg : degSum K S = k := by
      apply Nat.pow_right_injective hp.one_lt
      dsimp
      rw [← hnorm_prod, hprod, hI.1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hdeg⟩
  · intro I₁ hI₁ I₂ hI₂ h_eq
    rw [Finset.mem_coe, Finset.mem_filter, mem_normFiber] at hI₁ hI₂
    have hI₁0 : (I₁ : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I₁
    have hI₂0 : (I₂ : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I₂
    have h_eq' :
        (UniqueFactorizationMonoid.normalizedFactors (I₁ : Ideal (𝓞 K))).toFinset =
        (UniqueFactorizationMonoid.normalizedFactors (I₂ : Ideal (𝓞 K))).toFinset := h_eq
    have hfac : UniqueFactorizationMonoid.normalizedFactors (I₁ : Ideal (𝓞 K)) =
        UniqueFactorizationMonoid.normalizedFactors (I₂ : Ideal (𝓞 K)) := by
      rw [← ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI₁0).mp hI₁.2).dedup,
        ← ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI₂0).mp hI₂.2).dedup,
        ← Multiset.toFinset_val, ← Multiset.toFinset_val, h_eq']
    have hassoc : Associated (I₁ : Ideal (𝓞 K)) (I₂ : Ideal (𝓞 K)) := by
      have h := (UniqueFactorizationMonoid.prod_normalizedFactors hI₁0).symm
      rw [hfac] at h
      exact h.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI₂0)
    exact Subtype.ext (associated_iff_eq.mp hassoc)
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    have hprime_S : ∀ Q ∈ S.val, Prime Q :=
      fun Q hQ ↦ (prime_and_absNorm_of_mem_primesAbove hp (hS.1 (Finset.mem_val.mp hQ))).1
    have hprod0 : S.val.prod ≠ 0 := S.val.prod_ne_zero_of_prime hprime_S
    have hfac : UniqueFactorizationMonoid.normalizedFactors S.val.prod = S.val :=
      UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hprime_S
    have hprod_finset : S.val.prod = ∏ Q ∈ S, Q := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    have hnorm : Ideal.absNorm S.val.prod = p ^ k := by
      rw [← hS.2, hprod_finset, degSum, map_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl (fun Q hQ ↦ ?_)
      exact (prime_and_absNorm_of_mem_primesAbove hp (hS.1 hQ)).2
    refine ⟨⟨S.val.prod, mem_nonZeroDivisors_of_ne_zero hprod0⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, mem_normFiber]
      refine ⟨hnorm, ?_⟩
      exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hprod0).mpr
        (by rw [hfac]; exact S.nodup)
    · change (UniqueFactorizationMonoid.normalizedFactors S.val.prod).toFinset = S
      rw [hfac, Finset.val_toFinset]
  · intro I hI
    rw [Finset.mem_filter] at hI
    have hI0 : (I : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
    rw [hI.2.moebius_eq, UniqueFactorizationMonoid.factors_eq_normalizedFactors,
      Multiset.toFinset_card_of_nodup
        ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI0).mp hI.2)]
    push_cast
    rfl

theorem sum_abs_a_inv_prime_pow_le (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), |a_inv K (p ^ j)| ≤ (2 : ℝ) ^ (Module.finrank ℚ K) := by
  classical
  have hle1 : ∑ j ∈ Finset.range (k + 1), |a_inv K (p ^ j)| ≤
      ∑ j ∈ Finset.range (k + 1),
        ∑ S ∈ (primesAbove K p).powerset with degSum K S = j, (1 : ℝ) := by
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    rw [a_inv_prime_pow_eq_sum_powerset K hp j]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun S _ ↦ ?_)
    simp
  have hfiber :
      ∑ j ∈ Finset.range (k + 1),
        ∑ S ∈ (primesAbove K p).powerset with degSum K S = j, (1 : ℝ) =
      ∑ S ∈ (primesAbove K p).powerset with degSum K S ∈ Finset.range (k + 1), (1 : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := {S ∈ (primesAbove K p).powerset | degSum K S ∈ Finset.range (k + 1)})
      (t := Finset.range (k + 1))
      (g := degSum K)
      (fun S hS ↦ (Finset.mem_filter.mp hS).2)
      (fun _ ↦ (1 : ℝ))]
    refine Finset.sum_congr rfl (fun j hj ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl))
    ext S
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hj⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hle2 :
      ∑ S ∈ (primesAbove K p).powerset with degSum K S ∈ Finset.range (k + 1), (1 : ℝ) ≤
      ∑ _S ∈ (primesAbove K p).powerset, (1 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ zero_le_one)
  have hcard : ∑ _S ∈ (primesAbove K p).powerset, (1 : ℝ) =
      (2 : ℝ) ^ (primesAbove K p).card := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ (primesAbove K p).card ≤ (2 : ℝ) ^ (Module.finrank ℚ K) :=
    pow_le_pow_right₀ (by norm_num) (card_primesAbove_le_finrank K hp)
  linarith

theorem a_inv_prime_pow_eq_zero_of_gt (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : degSum K (primesAbove K p) < j) :
    a_inv K (p ^ j) = 0 := by
  rw [a_inv_prime_pow_eq_sum_powerset K hp j]
  refine Finset.sum_eq_zero (fun S hS ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  have hle : degSum K S ≤ degSum K (primesAbove K p) :=
    Finset.sum_le_sum_of_subset hS.1
  omega

theorem tsum_a_inv_prime_pow_div_pos (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    0 < ∑' j : ℕ, a_inv K (p ^ j) / (p ^ j : ℝ) := by
  classical
  let M := degSum K (primesAbove K p)
  have hvanish : ∀ j ∉ Finset.range (M + 1), a_inv K (p ^ j) / (p ^ j : ℝ) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [a_inv_prime_pow_eq_zero_of_gt K hp (by omega), zero_div]
  rw [tsum_eq_sum hvanish]
  have hsum_eq :
      ∑ j ∈ Finset.range (M + 1), a_inv K (p ^ j) / (p ^ j : ℝ) =
      ∑ S ∈ (primesAbove K p).powerset, (-1 : ℝ) ^ S.card / (p ^ (degSum K S) : ℝ) := by
    have hmaps : ∀ S ∈ (primesAbove K p).powerset, degSum K S ∈ Finset.range (M + 1) := by
      intro S hS
      rw [Finset.mem_range]
      have hle : degSum K S ≤ M := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hS)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun S ↦ (-1 : ℝ) ^ S.card / (p ^ (degSum K S) : ℝ))]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [a_inv_prime_pow_eq_sum_powerset K hp j, Finset.sum_div]
    refine Finset.sum_congr rfl (fun S hS ↦ ?_)
    rw [(Finset.mem_filter.mp hS).2]
  have hprod_eq :
      ∑ S ∈ (primesAbove K p).powerset, (-1 : ℝ) ^ S.card / (p ^ (degSum K S) : ℝ) =
      ∏ Q ∈ primesAbove K p, (1 + (- ((p : ℝ) ^ (Q.inertiaDeg ℤ))⁻¹)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl (fun S _ ↦ ?_)
    rw [Finset.prod_neg, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
      ← degSum, div_eq_mul_inv]
  rw [hsum_eq, hprod_eq]
  refine Finset.prod_pos (fun Q hQ ↦ ?_)
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  rcases (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mp hQ with ⟨hQ_prime, hQ_over⟩
  have hdeg_pos : 1 ≤ Q.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q ℤ
  have hp_gt1 : (1 : ℝ) < (p : ℝ) ^ (Q.inertiaDeg ℤ) := by
    calc (1 : ℝ) < (p : ℝ) ^ 1 := by simp [hp.one_lt]
      _ ≤ (p : ℝ) ^ (Q.inertiaDeg ℤ) :=
        pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hdeg_pos
  have hinv_lt1 : ((p : ℝ) ^ (Q.inertiaDeg ℤ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  linarith

theorem mul_apply_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ j ∈ Finset.range (k + 1), f (p ^ (k - j)) * g (p ^ j) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y ↦ f x * g y),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp.pos]

theorem mul_apply_prime_pow' (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ j ∈ Finset.range (k + 1), f (p ^ j) * g (p ^ (k - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y ↦ f x * g y),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp.pos]

theorem a_inv_prime (K : Type*) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    a_inv K p = - a_arith K p := by
  have h0 : (a_inv K * a_arith K) (p ^ 1) = 0 := by
    rw [a_inv_mul_a_arith, pow_one, ArithmeticFunction.one_apply_ne hp.ne_one]
  rw [mul_apply_prime_pow _ _ hp 1, Finset.sum_range_succ, Finset.sum_range_one] at h0
  have ha1 : a_arith K 1 = 1 := (isMultiplicative_a_arith K).map_one
  simp only [Nat.sub_zero, pow_one, pow_zero, Nat.sub_self, a_inv_one, ha1, mul_one, one_mul] at h0
  linarith

/-
## 4. Dirichlet Convolution Perturbation and Euler Product Convergence
-/

noncomputable def r_arith (f : ℤ[X]) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else (polyRootCount f n : ℝ), by simp⟩

theorem r_arith_apply_of_pos (f : ℤ[X]) {n : ℕ} (hn : 1 ≤ n) :
    r_arith f n = (polyRootCount f n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  simp [r_arith, hn0]

theorem r_arith_nonneg (f : ℤ[X]) (n : ℕ) : 0 ≤ r_arith f n := by
  by_cases hn : n = 0
  · simp [r_arith, hn]
  · simp [r_arith, hn]

theorem isMultiplicative_r_arith (f : ℤ[X]) : (r_arith f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [r_arith_apply_of_pos f le_rfl, polyRootCount_one, Nat.cast_one], ?_⟩
  intro m n hm hn hcop
  rw [r_arith_apply_of_pos f (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hm hn)),
    r_arith_apply_of_pos f (Nat.one_le_iff_ne_zero.mpr hm),
    r_arith_apply_of_pos f (Nat.one_le_iff_ne_zero.mpr hn),
    polyRootCount_mul_of_coprime f hcop, Nat.cast_mul]

noncomputable def h_arith (f : ℤ[X]) (K : Type*) [Field K] [NumberField K] :
    ArithmeticFunction ℝ :=
  r_arith f * a_inv K

theorem h_arith_mul_a_arith (f : ℤ[X]) (K : Type*) [Field K] [NumberField K] :
    h_arith f K * a_arith K = r_arith f := by
  rw [h_arith, mul_assoc, a_inv_mul_a_arith, mul_one]

theorem polyRootCount_eq_sum_divisors_h_arith (f : ℤ[X]) (K : Type*) [Field K] [NumberField K]
    {d : ℕ} (hd : 1 ≤ d) :
    (polyRootCount f d : ℝ) =
      ∑ m ∈ d.divisors, h_arith f K m * (idealQuotCount (𝓞 K) (d / m) : ℝ) := by
  rw [← r_arith_apply_of_pos f hd, ← h_arith_mul_a_arith f K, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ h_arith f K x * a_arith K y)]
  refine Finset.sum_congr rfl (fun m hm ↦ ?_)
  have hd_pos : 0 < d := by omega
  have hm_dvd : m ∣ d := Nat.dvd_of_mem_divisors hm
  have hdiv_pos : 1 ≤ d / m := Nat.div_pos (Nat.le_of_dvd hd_pos hm_dvd)
    (Nat.pos_of_dvd_of_pos hm_dvd hd_pos)
  rw [a_arith_apply_of_pos K hdiv_pos]

theorem isMultiplicative_h_arith (f : ℤ[X]) (K : Type*) [Field K] [NumberField K] :
    (h_arith f K).IsMultiplicative :=
  (isMultiplicative_r_arith f).mul (isMultiplicative_a_inv K)

theorem h_arith_prime_eq_sub (f : ℤ[X]) (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    h_arith f K p = (polyRootCount f p : ℝ) - (idealQuotCount (𝓞 K) p : ℝ) := by
  have h1 : h_arith f K (p ^ 1) =
      ∑ j ∈ Finset.range (1 + 1), r_arith f (p ^ (1 - j)) * a_inv K (p ^ j) :=
    mul_apply_prime_pow (r_arith f) (a_inv K) hp 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  have hr1 : r_arith f 1 = 1 := (isMultiplicative_r_arith f).map_one
  simp only [pow_one, Nat.sub_zero, pow_zero, a_inv_one, mul_one, Nat.sub_self,
    hr1, one_mul, a_inv_prime K hp, r_arith_apply_of_pos f hp.one_lt.le,
    a_arith_apply_of_pos K hp.one_lt.le] at h1
  linarith

theorem abs_h_arith_prime_pow_le (f : ℤ[X]) (K : Type*) [Field K] [NumberField K]
    {C : ℕ} (hC : ∀ p k : ℕ, p.Prime → polyRootCount f (p ^ k) ≤ C)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |h_arith f K (p ^ k)| ≤ (C : ℝ) * (2 : ℝ) ^ (Module.finrank ℚ K) := by
  rw [h_arith, mul_apply_prime_pow (r_arith f) (a_inv K) hp k]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ j ∈ Finset.range (k + 1),
      |r_arith f (p ^ (k - j)) * a_inv K (p ^ j)| ≤ (C : ℝ) * |a_inv K (p ^ j)| := by
    intro j _
    rw [abs_mul, abs_of_nonneg (r_arith_nonneg f _)]
    have hpk_pos : 1 ≤ p ^ (k - j) := Nat.one_le_pow _ _ hp.pos
    rw [r_arith_apply_of_pos f hpk_pos]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC p (k - j) hp) (abs_nonneg _)
  calc ∑ j ∈ Finset.range (k + 1), |r_arith f (p ^ (k - j)) * a_inv K (p ^ j)|
      ≤ ∑ j ∈ Finset.range (k + 1), (C : ℝ) * |a_inv K (p ^ j)| := Finset.sum_le_sum hterm
    _ = (C : ℝ) * ∑ j ∈ Finset.range (k + 1), |a_inv K (p ^ j)| := (Finset.mul_sum _ _ _).symm
    _ ≤ (C : ℝ) * (2 : ℝ) ^ (Module.finrank ℚ K) :=
      mul_le_mul_of_nonneg_left (sum_abs_a_inv_prime_pow_le K hp k) (Nat.cast_nonneg C)

theorem summable_prime_pow_div_of_le {a : ℕ → ℝ} {M : ℝ}
    {p : ℕ} (hp : p.Prime) (ha : ∀ k : ℕ, |a k| ≤ M) :
    Summable (fun k : ℕ ↦ ‖a k / (p ^ k : ℝ)‖) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hgeom : Summable (fun k : ℕ ↦ M * ((p : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hp_inv_nonneg hp_inv_lt1).mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos k),
    div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_right (ha k) (by positivity)

theorem tsum_h_arith_prime_pow_div_pos (f : ℤ[X]) (K : Type*) [Field K] [NumberField K]
    {C : ℕ} (hC : ∀ p k : ℕ, p.Prime → polyRootCount f (p ^ k) ≤ C)
    {p : ℕ} (hp : p.Prime) :
    0 < ∑' k : ℕ, h_arith f K (p ^ k) / (p ^ k : ℝ) := by
  have hr_bound : ∀ k : ℕ, |r_arith f (p ^ k)| ≤ (C : ℝ) := by
    intro k
    rw [abs_of_nonneg (r_arith_nonneg f _), r_arith_apply_of_pos f (Nat.one_le_pow _ _ hp.pos)]
    exact_mod_cast hC p k hp
  have ha_bound : ∀ k : ℕ, |a_inv K (p ^ k)| ≤ (2 : ℝ) ^ (Module.finrank ℚ K) := by
    intro k
    have h1 := sum_abs_a_inv_prime_pow_le K hp k
    have h2 : |a_inv K (p ^ k)| ≤ ∑ j ∈ Finset.range (k + 1), |a_inv K (p ^ j)| :=
      Finset.single_le_sum (f := fun j ↦ |a_inv K (p ^ j)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    linarith
  have hr_sum : Summable (fun k : ℕ ↦ ‖r_arith f (p ^ k) / (p ^ k : ℝ)‖) :=
    summable_prime_pow_div_of_le hp hr_bound
  have ha_sum : Summable (fun k : ℕ ↦ ‖a_inv K (p ^ k) / (p ^ k : ℝ)‖) :=
    summable_prime_pow_div_of_le hp ha_bound
  have h_cauchy :
      (∑' k : ℕ, h_arith f K (p ^ k) / (p ^ k : ℝ)) =
      (∑' j : ℕ, r_arith f (p ^ j) / (p ^ j : ℝ)) *
        (∑' j : ℕ, a_inv K (p ^ j) / (p ^ j : ℝ)) := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hr_sum ha_sum]
    congr 1
    ext k
    rw [h_arith, mul_apply_prime_pow' (r_arith f) (a_inv K) hp k, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (p ^ k : ℝ) = (p ^ j : ℝ) * (p ^ (k - j) : ℝ) := by
      norm_cast
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [hpow, div_mul_div_comm]
  rw [h_cauchy]
  refine mul_pos ?_ (tsum_a_inv_prime_pow_div_pos K hp)
  have hr0 : (1 : ℝ) ≤ ∑' j : ℕ, r_arith f (p ^ j) / (p ^ j : ℝ) := by
    have hle := Summable.le_tsum hr_sum.of_norm 0 (fun j _ ↦
      div_nonneg (r_arith_nonneg f _) (by positivity))
    simpa [(isMultiplicative_r_arith f).map_one] using hle
  linarith

theorem tsum_abs_prime_pow_add_two_div_le {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {p : ℕ} (hp : p.Prime) (ha : ∀ k : ℕ, |a k| ≤ M) :
    ∑' k : ℕ, |a (k + 2)| / (p ^ (k + 2) : ℝ) ≤ (2 * M) / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h_sum1 : Summable (fun k : ℕ ↦ ‖a (k + 2) / (p ^ (k + 2) : ℝ)‖) :=
    (summable_prime_pow_div_of_le hp ha).comp_injective (add_left_injective 2)
  have h_sum1' : Summable (fun k : ℕ ↦ |a (k + 2)| / (p ^ (k + 2) : ℝ)) := by
    refine h_sum1.congr (fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos (k + 2))]
  have h_geom : Summable (fun k : ℕ ↦ (M / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left (M / (p : ℝ) ^ 2)
  have h_le : ∀ k : ℕ, |a (k + 2)| / (p ^ (k + 2) : ℝ) ≤ (M / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hpow : (p ^ (k + 2) : ℝ) = (p : ℝ) ^ 2 * (p : ℝ) ^ k := by
      rw [pow_add, pow_two]
      ring
    rw [hpow, div_mul_eq_div_div, div_eq_mul_inv (|a (k + 2)| / (p : ℝ) ^ 2), ← inv_pow]
    have h1 : |a (k + 2)| / (p : ℝ) ^ 2 ≤ M / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (ha (k + 2)) (by positivity)
    have h2 : ((p : ℝ)⁻¹) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      rw [one_div]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hp_ge2) k
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc ∑' k : ℕ, |a (k + 2)| / (p ^ (k + 2) : ℝ)
      ≤ ∑' k : ℕ, (M / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := h_sum1'.tsum_le_tsum h_le h_geom
    _ = (M / (p : ℝ) ^ 2) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = (2 * M) / (p : ℝ) ^ 2 := by
      rw [tsum_geometric_two]
      ring

theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (- (2 * x)) ≤ 1 - x := by
  have h1 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) := by nlinarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h3

theorem tsum_abs_prime_pow_div_le_exp {h : ArithmeticFunction ℝ} (hh_mul : h.IsMultiplicative)
    {M : ℝ} (hM : 0 ≤ M) {p : ℕ} (hp : p.Prime)
    (hh_bound : ∀ k : ℕ, |h (p ^ k)| ≤ M) (hp0 : h p = 0) :
    ∑' k : ℕ, |h (p ^ k)| / (p ^ k : ℝ) ≤ Real.exp ((2 * M) / (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let u : ℕ → ℝ := fun k ↦ |h (p ^ k)| / (p ^ k : ℝ)
  have hu_sum : Summable u := by
    refine (summable_prime_pow_div_of_le (a := fun k ↦ h (p ^ k)) hp hh_bound).congr (fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos k)]
  have hsplit := (hu_sum.sum_add_tsum_nat_add 2).symm
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  have hu0 : u 0 = 1 := by simp [u, hh_mul.map_one]
  have hu1 : u 1 = 0 := by simp [u, hp0]
  have htail : ∑' k : ℕ, u (k + 2) ≤ (2 * M) / (p : ℝ) ^ 2 :=
    tsum_abs_prime_pow_add_two_div_le (a := fun k ↦ h (p ^ k)) hM hp hh_bound
  have hle1 : ∑' k : ℕ, u k ≤ 1 + (2 * M) / (p : ℝ) ^ 2 := by linarith
  have hle2 : 1 + (2 * M) / (p : ℝ) ^ 2 ≤ Real.exp ((2 * M) / (p : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp ((2 * M) / (p : ℝ) ^ 2)]
  linarith

theorem exp_neg_le_tsum_prime_pow_div {h : ArithmeticFunction ℝ} (hh_mul : h.IsMultiplicative)
    {M : ℝ} (hM : 0 ≤ M) {p : ℕ} (hp : p.Prime)
    (hh_bound : ∀ k : ℕ, |h (p ^ k)| ≤ M) (hp0 : h p = 0)
    (hp_large : (2 * M) / (p : ℝ) ^ 2 ≤ 1 / 2) :
    Real.exp (- ((4 * M) / (p : ℝ) ^ 2)) ≤ ∑' k : ℕ, h (p ^ k) / (p ^ k : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let v : ℕ → ℝ := fun k ↦ h (p ^ k) / (p ^ k : ℝ)
  have hv_norm_sum : Summable (fun k : ℕ ↦ ‖v k‖) :=
    summable_prime_pow_div_of_le (a := fun k ↦ h (p ^ k)) hp hh_bound
  have hsplit := (hv_norm_sum.of_norm.sum_add_tsum_nat_add 2).symm
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  have hv0 : v 0 = 1 := by simp [v, hh_mul.map_one]
  have hv1 : v 1 = 0 := by simp [v, hp0]
  have hv_shift_sum : Summable (fun k : ℕ ↦ ‖v (k + 2)‖) :=
    hv_norm_sum.comp_injective (add_left_injective 2)
  have htail_norm : ‖∑' k : ℕ, v (k + 2)‖ ≤ (2 * M) / (p : ℝ) ^ 2 := by
    refine le_trans (norm_tsum_le_tsum_norm hv_shift_sum) ?_
    have heq : (∑' k : ℕ, ‖v (k + 2)‖) = ∑' k : ℕ, |h (p ^ (k + 2))| / (p ^ (k + 2) : ℝ) := by
      congr 1
      ext k
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos (k + 2))]
    rw [heq]
    exact tsum_abs_prime_pow_add_two_div_le (a := fun k ↦ h (p ^ k)) hM hp hh_bound
  rw [Real.norm_eq_abs] at htail_norm
  have htail_low : - ((2 * M) / (p : ℝ) ^ 2) ≤ ∑' k : ℕ, v (k + 2) := (abs_le.mp htail_norm).1
  have hv_low : 1 - (2 * M) / (p : ℝ) ^ 2 ≤ ∑' k : ℕ, v k := by linarith
  have hexp : Real.exp (- ((4 * M) / (p : ℝ) ^ 2)) ≤ 1 - (2 * M) / (p : ℝ) ^ 2 := by
    have h4 : (4 * M) / (p : ℝ) ^ 2 = 2 * ((2 * M) / (p : ℝ) ^ 2) := by ring
    rw [h4]
    exact exp_neg_two_mul_le_one_sub (by positivity) hp_large
  linarith

theorem summable_abs_div_of_isMultiplicative {h : ArithmeticFunction ℝ}
    (hh_mul : h.IsMultiplicative) {B : ℕ} (hB_pos : 0 < B) {M : ℝ} (hM : 0 ≤ M)
    (hh_prime : ∀ p : ℕ, p.Prime → ¬ p ∣ B → h p = 0)
    (hh_bound : ∀ p k : ℕ, p.Prime → |h (p ^ k)| ≤ M) :
    Summable (fun m : ℕ ↦ |h m| / (m : ℝ)) := by
  let g : ℕ → ℝ := fun m ↦ |h m| / (m : ℝ)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by simp [g, hh_mul.map_one]
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by dsimp [g]; positivity
  have hg_norm : ∀ m : ℕ, ‖g m‖ = g m := fun m ↦ Real.norm_of_nonneg (hg_nonneg m)
  have hg_mul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [g]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [g]
    dsimp [g]
    rw [hh_mul.2 hcop, abs_mul, Nat.cast_mul, div_mul_div_comm]
  have hg_prime_sum : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ ↦ ‖g (p ^ k)‖) := by
    intro p hp
    simp_rw [hg_norm]
    refine (summable_prime_pow_div_of_le (a := fun k ↦ h (p ^ k)) hp (hh_bound p · hp)).congr (fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos k)]
    simp [g]
  let E : ℕ → ℝ := fun p ↦ ∑' k : ℕ, g (p ^ k)
  have hE_ge_one : ∀ {p : ℕ}, p.Prime → 1 ≤ E p := by
    intro p hp
    have hsum : Summable (fun k : ℕ ↦ g (p ^ k)) := by simpa [hg_norm] using hg_prime_sum hp
    have hle := hsum.le_tsum 0 (fun k _ ↦ hg_nonneg _)
    simpa [E, hg1] using hle
  have hp_pseries : Summable (fun n : ℕ ↦ (2 * M) / (n : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (2 * M)
  let C_upper : ℝ :=
    (∏ p ∈ (B + 1).primesBelow, E p) * Real.exp (∑' n : ℕ, (2 * M) / (n : ℝ) ^ 2)
  refine summable_of_sum_range_le (c := C_upper) hg_nonneg (fun N ↦ ?_)
  have h_smooth :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hg1 hg_mul hg_prime_sum N).2
  have h_ind : HasSum (N.smoothNumbers.indicator g) (∏ p ∈ N.primesBelow, E p) :=
    hasSum_subtype_iff_indicator.mp h_smooth
  have h_range_le_prod : ∑ m ∈ Finset.range N, g m ≤ ∏ p ∈ N.primesBelow, E p := by
    have h_eq : ∑ m ∈ Finset.range N, g m =
        ∑ m ∈ Finset.range N, N.smoothNumbers.indicator g m := by
      refine Finset.sum_congr rfl (fun m hm ↦ ?_)
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [Set.indicator_apply, hg0]
      · exact (Set.indicator_of_mem
          (Nat.mem_smoothNumbers_of_lt hm_pos (Finset.mem_range.mp hm)) g).symm
    rw [h_eq, ← h_ind.tsum_eq]
    exact h_ind.summable.sum_le_tsum (Finset.range N)
      (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nonneg _) _)
  refine le_trans h_range_le_prod ?_
  have hunion : N.primesBelow =
      (N.primesBelow ∩ (B + 1).primesBelow) ∪ (N.primesBelow \ (B + 1).primesBelow) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [hunion, Finset.prod_union disjoint_inf_sdiff]
  have h_prod1 : ∏ p ∈ N.primesBelow ∩ (B + 1).primesBelow, E p ≤
      ∏ p ∈ (B + 1).primesBelow, E p := by
    conv_rhs =>
      rw [← Finset.union_sdiff_of_subset (Finset.inter_subset_right :
        N.primesBelow ∩ (B + 1).primesBelow ⊆ (B + 1).primesBelow),
        Finset.prod_union Finset.disjoint_sdiff]
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg (fun p hp ↦ le_trans zero_le_one
        (hE_ge_one (Nat.prime_of_mem_primesBelow (Finset.mem_inter.mp hp).2))))
      (Finset.one_le_prod (fun p hp ↦
        hE_ge_one (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1)))
  have h_prod2 : ∏ p ∈ N.primesBelow \ (B + 1).primesBelow, E p ≤
      Real.exp (∑' n : ℕ, (2 * M) / (n : ℝ) ^ 2) := by
    calc ∏ p ∈ N.primesBelow \ (B + 1).primesBelow, E p
        ≤ ∏ p ∈ N.primesBelow \ (B + 1).primesBelow, Real.exp ((2 * M) / (p : ℝ) ^ 2) := by
          refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
          · exact le_trans zero_le_one
              (hE_ge_one (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1))
          · have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1
            have hp_not_below : p ∉ (B + 1).primesBelow := (Finset.mem_sdiff.mp hp).2
            have hp_gt : B < p := by
              by_contra! hle
              exact hp_not_below (Nat.mem_primesBelow.mpr ⟨by omega, hp_prime⟩)
            have hndvd : ¬ p ∣ B := fun hdvd ↦ by
              have := Nat.le_of_dvd hB_pos hdvd
              omega
            have hE_eq : E p = ∑' k : ℕ, |h (p ^ k)| / (p ^ k : ℝ) := by
              simp [E, g]
            rw [hE_eq]
            exact tsum_abs_prime_pow_div_le_exp hh_mul hM hp_prime
              (hh_bound p · hp_prime) (hh_prime p hp_prime hndvd)
      _ = Real.exp (∑ p ∈ N.primesBelow \ (B + 1).primesBelow, (2 * M) / (p : ℝ) ^ 2) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' n : ℕ, (2 * M) / (n : ℝ) ^ 2) :=
          Real.exp_le_exp.mpr (hp_pseries.sum_le_tsum _ (fun _ _ ↦ by positivity))
  exact mul_le_mul h_prod1 h_prod2
    (Finset.prod_nonneg (fun p hp ↦ le_trans zero_le_one
      (hE_ge_one (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1))))
    (Finset.prod_nonneg (fun p hp ↦ le_trans zero_le_one
      (hE_ge_one (Nat.prime_of_mem_primesBelow hp))))

theorem tsum_div_pos_of_isMultiplicative {h : ArithmeticFunction ℝ}
    (hh_mul : h.IsMultiplicative) {B : ℕ} (hB_pos : 0 < B) {M : ℝ} (hM : 0 ≤ M)
    (hh_prime : ∀ p : ℕ, p.Prime → ¬ p ∣ B → h p = 0)
    (hh_bound : ∀ p k : ℕ, p.Prime → |h (p ^ k)| ≤ M)
    (hh_local_pos : ∀ p : ℕ, p.Prime → 0 < ∑' k : ℕ, h (p ^ k) / (p ^ k : ℝ)) :
    0 < ∑' m : ℕ, h m / (m : ℝ) := by
  let f_signed : ℕ → ℝ := fun m ↦ h m / (m : ℝ)
  have hf0 : f_signed 0 = 0 := by simp [f_signed]
  have hf1 : f_signed 1 = 1 := by simp [f_signed, hh_mul.map_one]
  have hf_mul : ∀ {m n : ℕ}, m.Coprime n → f_signed (m * n) = f_signed m * f_signed n := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [f_signed]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [f_signed]
    dsimp [f_signed]
    rw [hh_mul.2 hcop, Nat.cast_mul, div_mul_div_comm]
  have hf_norm_sum : Summable (fun m : ℕ ↦ ‖f_signed m‖) := by
    refine (summable_abs_div_of_isMultiplicative hh_mul hB_pos hM hh_prime hh_bound).congr (fun m ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  have h_euler := EulerProduct.eulerProduct hf1 hf_mul hf_norm_sum hf0
  let F : ℕ → ℝ := fun p ↦ ∑' k : ℕ, f_signed (p ^ k)
  have hF_eq : ∀ p : ℕ, F p = ∑' k : ℕ, h (p ^ k) / (p ^ k : ℝ) := by
    intro p
    simp [F, f_signed]
  have hF_pos : ∀ {p : ℕ}, p.Prime → 0 < F p := by
    intro p hp
    rw [hF_eq]
    exact hh_local_pos p hp
  let N₀ : ℕ := 2 * ⌈M⌉₊ + B + 2
  have hp_pseries4 : Summable (fun n : ℕ ↦ (4 * M) / (n : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (4 * M)
  let c_low : ℝ :=
    (∏ p ∈ N₀.primesBelow, F p) * Real.exp (- ∑' n : ℕ, (4 * M) / (n : ℝ) ^ 2)
  have hc_low_pos : 0 < c_low :=
    mul_pos (Finset.prod_pos (fun p hp ↦ hF_pos (Nat.prime_of_mem_primesBelow hp))) (Real.exp_pos _)
  refine lt_of_lt_of_le hc_low_pos (ge_of_tendsto h_euler ?_)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hsub : N₀.primesBelow ⊆ N.primesBelow := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 hN, hp.2⟩
  change c_low ≤ ∏ p ∈ N.primesBelow, F p
  rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.disjoint_sdiff]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg (fun p hp ↦ (hF_pos (Nat.prime_of_mem_primesBelow hp)).le))
  calc Real.exp (- ∑' n : ℕ, (4 * M) / (n : ℝ) ^ 2)
      ≤ Real.exp (- ∑ p ∈ N.primesBelow \ N₀.primesBelow, (4 * M) / (p : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (neg_le_neg (hp_pseries4.sum_le_tsum _ (fun _ _ ↦ by positivity)))
    _ = ∏ p ∈ N.primesBelow \ N₀.primesBelow, Real.exp (- ((4 * M) / (p : ℝ) ^ 2)) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ ∏ p ∈ N.primesBelow \ N₀.primesBelow, F p := by
        refine Finset.prod_le_prod (fun _ _ ↦ (Real.exp_pos _).le) (fun p hp ↦ ?_)
        have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1
        have hp_not_below : p ∉ N₀.primesBelow := (Finset.mem_sdiff.mp hp).2
        have hp_ge : N₀ ≤ p := by
          by_contra! hlt
          exact hp_not_below (Nat.mem_primesBelow.mpr ⟨hlt, hp_prime⟩)
        have hp_gt_B : B < p := by dsimp [N₀] at hp_ge; omega
        have hndvd : ¬ p ∣ B := fun hdvd ↦ by
          have := Nat.le_of_dvd hB_pos hdvd
          omega
        have hp_large : (2 * M) / (p : ℝ) ^ 2 ≤ 1 / 2 := by
          have hM_le : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
          have hp_ge_real : (2 * (⌈M⌉₊ : ℝ) + 2) ≤ (p : ℝ) := by
            have : 2 * ⌈M⌉₊ + 2 ≤ p := by dsimp [N₀] at hp_ge; omega
            exact_mod_cast this
          have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hp_prime.pos) 2
          rw [div_le_iff₀ hp_pos]
          nlinarith
        rw [hF_eq]
        exact exp_neg_le_tsum_prime_pow_div hh_mul hM hp_prime
          (hh_bound p · hp_prime) (hh_prime p hp_prime hndvd) hp_large

/-
## 5. Main Asymptotic Mean Value Theorems for `polyRootCount f d`
-/

/-- **Main Asymptotic Mean Value Theorem**: For any irreducible polynomial `f : ℤ[X]` of positive
degree, the Cesàro average `(1 / K) ∑_{1 ≤ d ≤ K} polyRootCount f d` converges as `K → ∞` to a
strictly positive constant `A > 0`. -/
theorem exists_tendsto_sum_polyRootCount_div (f : ℤ[X])
    (hf_deg : f.natDegree ≠ 0) (hf_irr : Irreducible f) :
    ∃ A > (0 : ℝ),
      Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
        atTop (𝓝 A) := by
  rcases exists_polyRootCount_prime_pow_bound f hf_deg hf_irr with ⟨C, _, hC⟩
  rcases exists_numberField_idealQuotCount_eq_polyRootCount f hf_deg hf_irr with
    ⟨K, hField, hNF, B, hB_pos, hB_eq⟩
  let _ : Field K := hField
  let _ : NumberField K := hNF
  let M : ℝ := (C : ℝ) * (2 : ℝ) ^ (Module.finrank ℚ K)
  have hM_nonneg : 0 ≤ M := by positivity
  have hh_mul : (h_arith f K).IsMultiplicative := isMultiplicative_h_arith f K
  have hh_prime : ∀ p : ℕ, p.Prime → ¬ p ∣ B → h_arith f K p = 0 := by
    intro p hp hndvd
    have : Fact p.Prime := ⟨hp⟩
    rw [h_arith_prime_eq_sub f K hp, hB_eq p hndvd, sub_self]
  have hh_bound : ∀ p k : ℕ, p.Prime → |h_arith f K (p ^ k)| ≤ M :=
    fun p k hp ↦ abs_h_arith_prime_pow_le f K hC hp k
  have hh_local_pos : ∀ p : ℕ, p.Prime → 0 < ∑' k : ℕ, h_arith f K (p ^ k) / (p ^ k : ℝ) :=
    fun p hp ↦ tsum_h_arith_prime_pow_div_pos f K hC hp
  have hh_sum : Summable (fun m : ℕ ↦ |h_arith f K m| / (m : ℝ)) :=
    summable_abs_div_of_isMultiplicative hh_mul hB_pos hM_nonneg hh_prime hh_bound
  have hh_tsum_pos : 0 < ∑' m : ℕ, h_arith f K m / (m : ℝ) :=
    tsum_div_pos_of_isMultiplicative hh_mul hB_pos hM_nonneg hh_prime hh_bound hh_local_pos
  have h_conv := tendsto_sum_dirichletConv_div
    (fun n ↦ (idealQuotCount (𝓞 K) n : ℝ)) (fun m ↦ h_arith f K m) (idealDensity K)
    (tendsto_sum_idealQuotCount_div K) hh_sum
  have h_tsum_ite : (∑' m : ℕ, if m = 0 then 0 else h_arith f K m / (m : ℝ)) =
      ∑' m : ℕ, h_arith f K m / (m : ℝ) := by
    congr 1
    ext m
    split_ifs with hm0
    · simp [hm0]
    · rfl
  rw [h_tsum_ite] at h_conv
  refine ⟨idealDensity K * ∑' m : ℕ, h_arith f K m / (m : ℝ),
    mul_pos (idealDensity_pos K) hh_tsum_pos, ?_⟩
  refine h_conv.congr (fun N ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun d hd ↦ ?_)
  exact (polyRootCount_eq_sum_divisors_h_arith f K (Finset.mem_Icc.mp hd).1).symm

/-- **Logarithmic Corollary**: For any irreducible polynomial `f : ℤ[X]` of positive degree,
`(1 / log K) ∑_{1 ≤ d ≤ K} (polyRootCount f d) / d` converges as `K → ∞` to a strictly positive
constant `A > 0`. -/
theorem exists_tendsto_sum_polyRootCount_div_log (f : ℤ[X])
    (hf_deg : f.natDegree ≠ 0) (hf_irr : Irreducible f) :
    ∃ A > (0 : ℝ),
      Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ) / (d : ℝ)) / Real.log (K : ℝ))
        atTop (𝓝 A) := by
  rcases exists_tendsto_sum_polyRootCount_div f hf_deg hf_irr with ⟨A, hA_pos, hA⟩
  exact ⟨A, hA_pos, tendsto_sum_div_log_of_tendsto_sum_div (fun d ↦ (polyRootCount f d : ℝ)) A hA⟩

end Erdos975
