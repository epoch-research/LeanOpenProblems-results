/-
Released under the Apache 2.0 license. The non-monic Newton lifting argument
below is adapted from Mathlib/RingTheory/Henselian.lean, copyright (c) 2021
Johan Commelin, also licensed under Apache 2.0.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Extension
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.FractionRing
namespace Erdos104.SplitFoldJet
noncomputable section
open Polynomial
abbrev Plane (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
section Eval
variable {k R S : Type*} [CommSemiring k] [CommSemiring R] [CommSemiring S]
abbrev val [Algebra k R] (f : Plane k) (z w : R) : R := MvPolynomial.aeval ![z,w] f
abbrev dz (f : Plane k) := MvPolynomial.pderiv 0 f
abbrev dw (f : Plane k) := MvPolynomial.pderiv 1 f
theorem dz_dw (f : Plane k) : dz (dw f) = dw (dz f) := by
  ext m
  simp only [dz, dw, MvPolynomial.coeff_pderiv, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero]
  rw [add_right_comm m]
  ring
theorem chain [Algebra k R] (D : Derivation k R R) (f : Plane k) (z w : R) :
    D (val f z w) = val (dz f) z w * D z + val (dw f) z w * D w := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [val, dz, dw]
  | add p q hp hq => simp only [val, dz, dw, map_add] at *; rw [hp, hq]; ring
  | mul_X p i hp =>
    fin_cases i <;>
      simp [val, dz, dw, D.leibniz, smul_eq_mul] at * <;> rw [hp] <;> ring
def contact [Algebra k R] (f : Plane k) (qz qw : R) : R[X] :=
  ∑ m ∈ f.support, C (algebraMap k R (f.coeff m)) * (C qz + X) ^ m 0 *
    (C qw * X + 1) ^ m 1 * X ^ (f.degreeOf 1 - m 1)
theorem contact_aeval [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (f : Plane k) (qz qw : R) {h u : S} (hu : h * u = 1) :
    aeval h (contact f qz qw) = h ^ f.degreeOf 1 *
      val f (algebraMap R S qz + h) (algebraMap R S qw + u) := by
  classical
  conv_rhs => arg 2; unfold val; arg 2; rw [f.as_sum]
  simp only [contact, map_sum, map_mul, map_pow, map_add, map_one, aeval_C, aeval_X,
    ← IsScalarTower.algebraMap_apply k R S, Finset.mul_sum, MvPolynomial.aeval_monomial]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show algebraMap R S qw * h + 1 = (algebraMap R S qw + u) * h by
    rw [add_mul, mul_comm u, hu], mul_pow]
  have he : h ^ m 1 * h ^ (f.degreeOf 1 - m 1) = h ^ f.degreeOf 1 := by
    rw [← pow_add, Nat.add_sub_of_le (MvPolynomial.monomial_le_degreeOf 1 hm)]
  rw [← he]
  ring
theorem contact_eval {K : Type*} [Field K] [Algebra k K] (f : Plane k) (qz qw : K)
    {h : K} (hh : h ≠ 0) :
    (contact f qz qw).eval h = h ^ f.degreeOf 1 * val f (qz+h) (qw+h⁻¹) := by
  simpa using contact_aeval (S := K) f qz qw (mul_inv_cancel₀ hh)
end Eval
section Jets
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
def mu (f : Plane k) (z w h : K) : K :=
  val (dz (dz f)) z w - 2 * val (dz (dw f)) z w / h^2 + val (dw (dw f)) z w / h^4
private abbrev ct : PowerSeries K →+* K := PowerSeries.constantCoeff
private abbrev delta := PowerSeries.derivative K
private theorem ct_val (f : Plane k) (x y : PowerSeries K) :
    ct (val f x y) = val f (ct x) (ct y) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [val, ct, PowerSeries.algebraMap_apply]
  | add p q hp hq => simp [val] at *; rw [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [val] at * <;> rw [hp] <;> simp
private theorem ct_aeval (p : K[X]) (a : PowerSeries K) : ct (aeval a p) = p.eval (ct a) := by
  let e : PowerSeries K →ₐ[K] K := { ct with commutes' _ := rfl }
  exact (aeval_algHom_apply e a p).symm
private def test (a : K) : PowerSeries K := PowerSeries.C a + PowerSeries.X
@[simp] private theorem ct_test (a : K) : ct (test a) = a := by simp [ct, test]
@[simp] private theorem d_test (a : K) : delta (test a) = 1 := by simp [delta, test]
private def along (f : Plane k) (q r a : K) : PowerSeries K :=
  val f (PowerSeries.C q + test a) (PowerSeries.C r + (test a)⁻¹)
@[simp] private theorem ct_along (f : Plane k) (q r a : K) :
    ct (along f q r a) = val f (q+a) (r+a⁻¹) := by rw [along, ct_val]; simp [ct, test]
private theorem d_along (f : Plane k) (q r a : K) :
    delta (along f q r a) = along (dz f) q r a - along (dw f) q r a * (test a)⁻¹ ^ 2 := by
  unfold along
  rw [← Derivation.restrictScalars_apply k delta, chain]
  simp [delta, test, sub_eq_add_neg]
private theorem d2_along (f : Plane k) (q r a : K) :
    ct (delta (delta (along f q r a))) = mu f (q+a) (r+a⁻¹) a + 2 * val (dw f) (q+a) (r+a⁻¹) / a^3 := by
  rw [d_along, map_sub, delta.leibniz, d_along, d_along]
  simp only [smul_eq_mul, delta, PowerSeries.derivative_pow, PowerSeries.derivative_inv',
    d_test, Nat.cast_ofNat, map_sub, map_mul, map_pow, map_add, ct_along, ← dz_dw,
    PowerSeries.constantCoeff_inv, ct_test, map_neg, map_one, map_ofNat]
  unfold mu
  ring
private theorem test_contact (f : Plane k) (q r : K) {a : K} (ha : a ≠ 0) :
    aeval (test a) (contact f q r) = (test a)^f.degreeOf 1 * along f q r a :=
  contact_aeval f q r (PowerSeries.mul_inv_cancel _ (by change ct (test a) ≠ 0; rwa [ct_test]))
theorem contact_first (f : Plane k) (q r : K) {a : K} (ha : a ≠ 0)
    (hf : val f (q+a) (r+a⁻¹) = 0) :
    (contact f q r).derivative.eval a = a^f.degreeOf 1 *
      (val (dz f) (q+a) (r+a⁻¹) - val (dw f) (q+a) (r+a⁻¹) / a^2) := by
  have e := congrArg (fun s => ct (delta s)) (test_contact f q r ha)
  simp only [Derivation.map_aeval, smul_eq_mul, d_test, mul_one, ct_aeval, ct_test,
    delta.leibniz, map_add, map_mul, map_pow, ct_along, hf, zero_mul, add_zero,
    d_along, map_sub, PowerSeries.constantCoeff_inv] at e
  simpa [div_eq_mul_inv] using e
theorem contact_second (f : Plane k) (q r : K) {a : K} (ha : a ≠ 0)
    (hf : val f (q+a) (r+a⁻¹) = 0)
    (h1 : val (dz f) (q+a) (r+a⁻¹) - val (dw f) (q+a) (r+a⁻¹) / a^2 = 0) :
    (contact f q r).derivative.derivative.eval a = a^f.degreeOf 1 *
      (mu f (q+a) (r+a⁻¹) a + 2 * val (dw f) (q+a) (r+a⁻¹) / a^3) := by
  have d0 : ct (delta (along f q r a)) = 0 := by
    rw [d_along]; simpa [div_eq_mul_inv, ct] using h1
  have e := congrArg (fun s => ct (delta (delta s))) (test_contact f q r ha)
  simp only [Derivation.map_aeval, smul_eq_mul, d_test, mul_one, ct_aeval, ct_test,
    delta.leibniz, map_add, map_mul, map_pow, ct_along, hf, zero_mul, add_zero,
    d2_along, d0, mul_zero] at e
  exact e
end Jets
section Fold
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
structure Normal (D : Derivation k K K) (f : Plane k) (z w t : K) : Prop where
  dt : D t = 1
  onCurve : val f z w = 0
  tangent : val (dw f) z w = t^2 * val (dz f) z w
  smooth : val (dw f) z w ≠ 0
  moving : D z + 1 ≠ 0
variable {D : Derivation k K K} {f : Plane k} {z w t : K}
namespace Normal
theorem t_ne (n : Normal D f z w t) : t ≠ 0 := by
  intro ht; simpa [ht] using n.dt
theorem dw_eq (n : Normal D f z w t) : D w = -(D z) / t^2 := by
  have e := congrArg D n.onCurve
  rw [chain, map_zero] at e
  have nz : val (dz f) z w ≠ 0 := by intro h; exact n.smooth (by rw [n.tangent, h, mul_zero])
  apply (eq_div_iff (pow_ne_zero _ n.t_ne)).2
  apply mul_left_cancel₀ nz
  rw [n.tangent] at e
  linear_combination e
theorem center_velocity (n : Normal D f z w t) :
    D (z+t) ≠ 0 ∧ D (w+t⁻¹) = -D (z+t) / t^2 := by
  simp only [map_add, n.dt, n.dw_eq, D.leibniz_inv, smul_eq_mul, mul_one]
  refine ⟨n.moving, ?_⟩
  ring
theorem mu_velocity (n : Normal D f z w t) :
    mu f z w t * D z = -(2 * val (dw f) z w) / t^3 := by
  have e := congrArg D n.tangent
  simp only [chain, D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    n.dt, mul_one, dw_eq n, ← dz_dw, Nat.cast_ofNat] at e
  unfold mu
  field_simp [n.t_ne] at e ⊢
  rw [n.tangent]
  linear_combination -e
theorem fiber_curvature_ne [CharZero K] (n : Normal D f z w t) :
    mu f z w t - 2 * val (dw f) z w / t^3 ≠ 0 := by
  intro h
  have e := n.mu_velocity
  rw [sub_eq_zero.mp h, neg_div] at e
  have : (2 * val (dw f) z w / t^3) * (D z + 1) = 0 := by linear_combination e
  exact (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) n.smooth) (pow_ne_zero _ n.t_ne))
    n.moving) this
theorem jets (n : Normal D f z w t) :
    let P := contact f (z+t) (w+t⁻¹)
    P.eval (-t) = 0 ∧ P.derivative.eval (-t) = 0 ∧
      P.derivative.derivative.eval (-t) = (-t)^f.degreeOf 1 *
        (mu f z w t - 2 * val (dw f) z w / t^3) := by
  dsimp only
  have hf : val f (z+t+-t) (w+t⁻¹+(-t)⁻¹) = 0 := by simpa using n.onCurve
  have h1 : val (dz f) (z+t+-t) (w+t⁻¹+(-t)⁻¹) -
      val (dw f) (z+t+-t) (w+t⁻¹+(-t)⁻¹) / (-t)^2 = 0 := by
    simp [n.tangent, n.t_ne]
  rw [contact_eval f _ _ (neg_ne_zero.mpr n.t_ne), contact_first f _ _ (neg_ne_zero.mpr n.t_ne) hf,
    contact_second f _ _ (neg_ne_zero.mpr n.t_ne) hf h1, hf, h1]
  simp [mu, sub_eq_add_neg, div_neg, show (-t)^4 = t^4 by ring, show (-t)^3 = -t^3 by ring]
end Normal
theorem collision {q r h : K} (D : Derivation k K K) (g : Plane k) (ht : t ≠ 0) (hh : h ≠ 0)
    (hq : D q ≠ 0) (hr : D r = -(D q) / t^2)
    (hg : (contact g q r).eval h = 0) (hg' : (contact g q r).derivative.eval h = 0)
    (hs : val (dz g) (q+h) (r+h⁻¹) ≠ 0 ∨ val (dw g) (q+h) (r+h⁻¹) ≠ 0) : h^2 = t^2 := by
  rw [contact_eval g q r hh] at hg
  have hg0 := (mul_eq_zero.mp hg).resolve_left (pow_ne_zero _ hh)
  rw [contact_first g q r hh hg0] at hg'
  have e := sub_eq_zero.mp ((mul_eq_zero.mp hg').resolve_left (pow_ne_zero _ hh))
  have ew : val (dw g) (q+h) (r+h⁻¹) = val (dz g) (q+h) (r+h⁻¹) * h^2 :=
    ((eq_div_iff (pow_ne_zero _ hh)).mp e).symm
  have hgz : val (dz g) (q+h) (r+h⁻¹) ≠ 0 := by
    rcases hs with h | h
    · exact h
    · intro hz; exact h (by rw [ew,hz,zero_mul])
  have de := congrArg D hg0
  simp only [chain, map_add, D.leibniz_inv, smul_eq_mul, map_zero, ew, hr] at de
  generalize val (dz g) (q+h) (r+h⁻¹) = v at de hgz
  field_simp [hh,ht] at de
  apply mul_left_cancel₀ hgz
  apply mul_left_cancel₀ hq
  linear_combination -de
end Fold
end
end Erdos104.SplitFoldJet
namespace Erdos104.SplitFoldJet
open Polynomial
open scoped Ring
noncomputable section
theorem adic_root {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (f : R[X]) (a₀ : R) (h₁ : f.eval a₀ ∈ I)
    (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I := by
  classical
  let f' := derivative f
  let c : ℕ → R := fun n => Nat.recOn n a₀ fun _ b => b - f.eval b * (f'.eval b)⁻¹ʳ
  have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * (f'.eval (c n))⁻¹ʳ := by
    intro n
    simp only [c]
  have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => ?_
    rw [hc, sub_eq_add_neg, ← add_zero a₀]
    refine ih.add ?_
    rw [SModEq.zero, Ideal.neg_mem_iff]
    refine I.mul_mem_right _ ?_
    rw [← SModEq.zero] at h₁ ⊢
    exact (ih.eval f).trans h₁
  have hf'c : ∀ n, IsUnit (f'.eval (c n)) := by
    intro n
    have := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    convert! h₂ using 1
    exact SModEq.def.mp ((hc_mod n).eval _)
  have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa only [Nat.rec_zero, zero_add, pow_one] using! h₁
    | succ n ih => ?_
    rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
      add_neg_cancel_comm]
    rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two), ←
      Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
    swap
    · intro i
      rw [zero_mul]
    refine Ideal.add_mem _ ?_ ?_
    · rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
        mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
      exact Ideal.zero_mem _
    · refine Submodule.sum_mem _ ?_
      simp only [Finset.mem_Ico]
      rintro i ⟨h2i, _⟩
      have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
      refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
      rw [pow_mul']
      exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
  have aux : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
    intro m n hmn
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => rw [add_zero]
    | succ k ih => ?_
    rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
    refine ih.add ?_
    symm
    rw [SModEq.zero, Ideal.neg_mem_iff]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
    rw [add_assoc]
    exact le_self_add
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
  refine ⟨a, ?_, ?_⟩
  · show f.IsRoot a
    suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal R)] by exact IsHausdorff.haus' _ this
    intro n
    specialize ha n
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at ha ⊢
    refine (ha.symm.eval f).trans ?_
    rw [SModEq.zero]
    exact Ideal.pow_le_pow_right le_self_add (hfcI _)
  · show a - a₀ ∈ I
    specialize ha (0 + 1)
    rw [hc, pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, sub_eq_add_neg] at ha
    rw [← SModEq.sub_mem, ← add_zero a₀]
    refine ha.symm.trans (SModEq.rfl.add ?_)
    rw [SModEq.zero, Ideal.neg_mem_iff]
    exact Ideal.mul_mem_right _ _ h₁
section Series
variable {K : Type*} [Field K]
abbrev red (P : (PowerSeries K)[X]) : K[X] := P.map PowerSeries.constantCoeff
theorem red_eval (P : (PowerSeries K)[X]) (a : PowerSeries K) :
    PowerSeries.constantCoeff (P.eval a) = (red P).eval (PowerSeries.constantCoeff a) :=
  (eval_map_apply ..).symm
theorem series_hensel (P : (PowerSeries K)[X]) {a : K} (h0 : (red P).IsRoot a)
    (h1 : (red P).derivative.eval a ≠ 0) :
    ∃ u : PowerSeries K, P.IsRoot u ∧ PowerSeries.constantCoeff u = a := by
  let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
  have mem (v : PowerSeries K) : v ∈ I ↔ PowerSeries.constantCoeff v = 0 := by
    rw [Ideal.mem_span_singleton]; exact PowerSeries.X_dvd_iff
  have r0 : P.eval (PowerSeries.C a) ∈ I := (mem _).2 (by simpa [red_eval] using h0)
  have r1 : IsUnit (P.derivative.eval (PowerSeries.C a)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, red_eval]
    simpa [red,derivative_map] using h1
  obtain ⟨u, hu, h⟩ := adic_root I P _ r0 (r1.map _)
  exact ⟨u,hu,by simpa [sub_eq_zero] using (mem _).1 h⟩
end Series
end
end Erdos104.SplitFoldJet
namespace Erdos104.SplitFoldJet
noncomputable section
open Polynomial
variable {K : Type*} [Field K]
private abbrev cK : K →+* PowerSeries K := PowerSeries.C
private abbrev eps := (PowerSeries.X : PowerSeries K)
private def shift (a : K) (e : PowerSeries K) : (PowerSeries K)[X] := C (cK a) + C e * X
private theorem red_shift (a : K) (e : PowerSeries K) (he : PowerSeries.constantCoeff e = 0) :
    red (shift a e) = C a := by simp [red,shift,cK,he]
private theorem red_lift (u : K[X]) : red (u.map cK) = u := by
  rw [red,Polynomial.map_map]; exact u.map_id
private def blow (u : K[X]) (V : (PowerSeries K)[X]) (a : K) (e : PowerSeries K) (m : ℕ) :=
  X^m * (u.map cK).comp (shift a e) + V.comp (shift a e)
private theorem red_blow (u : K[X]) (V : (PowerSeries K)[X]) (a : K) (e : PowerSeries K)
    (he : PowerSeries.constantCoeff e = 0) (m : ℕ) :
    red (blow u V a e m) = X^m * C (u.eval a) + C ((red V).eval a) := by
  simp only [blow,red,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow, map_X, Polynomial.map_comp]
  rw [show (shift a e).map _ = _ from red_shift a e he, show (u.map cK).map _ = u from red_lift u,
    comp_C,comp_C]
private theorem lift_blow {P V : (PowerSeries K)[X]} {p u : K[X]} {a : K}
    {e : PowerSeries K} {m : ℕ} (hP : P = p.map cK + C (eps^2) * V)
    (hp : p = (X-C a)^m * u) (he : e^m = eps^2) {y : PowerSeries K}
    (hy : (blow u V a e m).IsRoot y) : P.IsRoot (cK a + e*y) := by
  change (blow u V a e m).eval y = 0 at hy
  simp only [blow,shift,eval_add,eval_mul,eval_pow,eval_X,eval_comp,eval_C] at hy
  change P.eval _ = 0
  rw [hP,hp]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,
    eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left,mul_pow,he]
  linear_combination eps^2 * hy
theorem linear_factor {R : Type*} [CommRing R] {P : R[X]} {a : R} (h0 : P.IsRoot a) :
    ∃ U : R[X], P = (X-C a)*U ∧ U.eval a = P.derivative.eval a := by
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr h0
  refine ⟨u,hu,?_⟩
  simp [hu,derivative_mul]
theorem square_factor {R : Type*} [CommRing R] {p : R[X]} {a : R} (h0 : p.IsRoot a)
    (h1 : p.derivative.IsRoot a) : ∃ U : R[X], p = (X-C a)^2*U ∧
      2 * U.eval a = p.derivative.derivative.eval a := by
  obtain ⟨q,hq,hq0⟩ := linear_factor h0
  obtain ⟨u,hu,-⟩ := linear_factor (show q.IsRoot a from hq0.trans h1)
  refine ⟨u,by rw [hq,hu]; ring,?_⟩
  simp [hq, hu, derivative_mul]; ring
structure SimpleBranch (P : (PowerSeries K)[X]) (a : K) where
  h : PowerSeries K
  tail : PowerSeries K
  jet : h = PowerSeries.C a + PowerSeries.X^2 * tail
  root : P.IsRoot h
  rest : (PowerSeries K)[X]
  factor : P = (X-C h) * rest
  rest_ne : (red rest).eval a ≠ 0
structure FoldBranches (P : (PowerSeries K)[X]) (a c : K) where
  plus : PowerSeries K
  minus : PowerSeries K
  plus_zero : PowerSeries.constantCoeff plus = a
  minus_zero : PowerSeries.constantCoeff minus = a
  plus_one : PowerSeries.coeff 1 plus = c
  minus_one : PowerSeries.coeff 1 minus = -c
  plus_root : P.IsRoot plus
  minus_root : P.IsRoot minus
  distinct : plus ≠ minus
  rest : (PowerSeries K)[X]
  factor : P = (X-C plus) * (X-C minus) * rest
  rest_ne : (red rest).eval a ≠ 0
theorem simple_lift {P V : (PowerSeries K)[X]} {p : K[X]} {a : K}
    (hP : P = p.map PowerSeries.C + C (PowerSeries.X^2) * V) (h0 : p.IsRoot a)
    (h1 : p.derivative.eval a ≠ 0) : Nonempty (SimpleBranch P a) := by
  obtain ⟨u,hu,hu0⟩ := linear_factor h0
  let y₀ := -((red V).eval a) / u.eval a
  let B := blow u V a (eps^2) 1
  have hb : red B = X * C (u.eval a) + C ((red V).eval a) := by
    simpa [B] using red_blow u V a (eps^2) (by simp [eps]) 1
  have hnu : u.eval a ≠ 0 := hu0 ▸ h1
  obtain ⟨y,hy,-⟩ := series_hensel B (a := y₀) (by simp [hb,IsRoot,y₀]; field_simp; ring)
    (by simpa [hb,derivative_mul] using hnu)
  let h := cK a + eps^2*y
  have hr : P.IsRoot h := lift_blow hP (m := 1) (by simpa using hu) (pow_one _) hy
  obtain ⟨U,hU,hU0⟩ := linear_factor hr
  have hct : PowerSeries.constantCoeff h = a := by simp [h,cK,eps]
  have hred : red P = p := by rw [hP]; simp [red,Polynomial.map_map]
  refine ⟨⟨h,y,rfl,hr,U,hU,?_⟩⟩
  rw [← hct,← red_eval,hU0,red_eval,hct,show red P.derivative = (red P).derivative from (derivative_map _ _).symm,hred]
  exact h1
theorem folded_lift [CharZero K] {P V : (PowerSeries K)[X]} {p : K[X]} {a c : K}
    (hP : P = p.map PowerSeries.C + C (PowerSeries.X^2) * V) (h0 : p.IsRoot a)
    (h1 : p.derivative.IsRoot a) (h2 : p.derivative.derivative.eval a ≠ 0)
    (hc : c^2 = -(2 * (red V).eval a) / p.derivative.derivative.eval a) (hnc : c ≠ 0) :
    Nonempty (FoldBranches P a c) := by
  obtain ⟨u,hu,h2u⟩ := square_factor h0 h1
  have hnu : u.eval a ≠ 0 := fun H => h2 (by rw [← h2u,H,mul_zero])
  let B := blow u V a eps 2
  have hb : red B = X^2 * C (u.eval a) + C ((red V).eval a) := red_blow u V a eps (by simp [eps]) 2
  have res : c^2*u.eval a + (red V).eval a = 0 := by
    have e := (eq_div_iff h2).mp hc
    rw [← h2u] at e; linear_combination e / 2
  have sheet (b : K) (he : b^2*u.eval a + (red V).eval a = 0) (hn : b ≠ 0) :
      ∃ v : PowerSeries K, P.IsRoot v ∧ PowerSeries.constantCoeff v = a ∧ PowerSeries.coeff 1 v = b := by
    obtain ⟨y,hy,hy0⟩ := series_hensel B (a := b) (by simp only [hb,IsRoot,eval_add,eval_mul,eval_pow,eval_X,eval_C]; exact he)
      (by simp [hb,derivative_mul,derivative_pow,hn,hnu])
    refine ⟨cK a + eps*y,lift_blow hP hu rfl hy, by simp [cK,eps],?_⟩
    simp [eps,cK,hy0]
  obtain ⟨x,hx,x0,x1⟩ := sheet c res hnc
  obtain ⟨y,hy,y0,y1⟩ := sheet (-c) (by simpa using res) (neg_ne_zero.mpr hnc)
  have hxy : x ≠ y := by
    intro he; rw [he,y1] at x1; exact hnc (by linear_combination -x1 / 2)
  obtain ⟨L,hL,-⟩ := linear_factor hx
  have hyL : L.IsRoot y := by
    change P.eval y = 0 at hy
    rw [hL,eval_mul,eval_sub,eval_X,eval_C] at hy
    exact (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hxy.symm)
  obtain ⟨U,hU,-⟩ := linear_factor hyL
  have hF : P = (X-C x)*(X-C y)*U := by rw [hL,hU,mul_assoc]
  have hred : red P = p := by rw [hP]; simp [red,Polynomial.map_map]
  have redF : p = (X-C a)^2*red U := by
    rw [← hred,hF]; simp [red,x0,y0,pow_two]
  refine ⟨⟨x,y,x0,y0,x1,y1,hx,hy,hxy,U,hF,?_⟩⟩
  have heu : u = red U := mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero a)) (hu.symm.trans redF)
  rwa [← heu]
end
end Erdos104.SplitFoldJet
namespace Erdos104.SplitFoldJet
open Polynomial
noncomputable section
section Maps
variable {k R S : Type*} [CommSemiring k] [CommSemiring R] [CommSemiring S]
  [Algebra k R] [Algebra k S]
theorem map_contact (e : R →ₐ[k] S) (f : Plane k) (q r : R) :
    (contact f q r).map e.toRingHom = contact f (e q) (e r) := by
  classical
  simp [contact, Polynomial.map_sum]
theorem map_val (e : R →ₐ[k] S) (f : Plane k) (z w : R) :
    e (val f z w) = val f (e z) (e w) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [val]
  | add p q hp hq => simp only [val,map_add] at *; rw [hp,hq]
  | mul_X p i hp => fin_cases i <;> simp only [val, map_mul, MvPolynomial.aeval_X] at * <;> rw [hp] <;> rfl
end Maps
section Vertical
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
def deformed (f : Plane k) (q r : K) : (PowerSeries K)[X] :=
  contact f (PowerSeries.C q) (PowerSeries.C r + PowerSeries.X^2)
set_option maxHeartbeats 600000 in
theorem vertical_expansion (f : Plane k) (q r : K) :
    ∃ V : (PowerSeries K)[X],
      deformed f q r = (contact f q r).map PowerSeries.C + C (PowerSeries.X^2) * V ∧
      ∀ a : K, a ≠ 0 → (V.map PowerSeries.constantCoeff).eval a =
        a^f.degreeOf 1 * val (dw f) (q+a) (r+a⁻¹) := by
  let G := contact f (C q : K[X]) (C r + X)
  let P := contact f q r
  let ev₀ := (aeval (R := K) (0 : K)).restrictScalars k
  have hG : G.map (evalRingHom 0) = P := by
    have e := map_contact ev₀ f (C q) (C r + X)
    change G.map (evalRingHom 0) = _ at e
    simpa [ev₀, P, eval_add] using e
  have hdiv : C X ∣ G - P.map C := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,coeff_sub,coeff_map,eval_sub,eval_C,sub_eq_zero,← hG,
      coeff_map]
    rfl
  obtain ⟨B, hB⟩ := hdiv
  have split : G = P.map C + C X * B := by linear_combination hB
  let s : PowerSeries K := PowerSeries.X ^ 2
  let liftS := aeval (R := K) s
  refine ⟨B.map liftS.toRingHom, ?_, ?_⟩
  · have e := congrArg (fun g : (K[X])[X] => g.map liftS.toRingHom) split
    have em := map_contact (liftS.restrictScalars k) f (C q) (C r + X)
    change G.map liftS.toRingHom = _ at em
    rw [em] at e
    have compC : liftS.toRingHom.comp C = PowerSeries.C := RingHom.ext fun a => aeval_C s a
    rw [Polynomial.map_add,Polynomial.map_map,compC] at e
    simpa [deformed,P,liftS,s] using e
  · intro a ha
    have evalB : (G.eval (C a)).derivative.eval 0 = (B.map (evalRingHom 0)).eval a := by
      rw [split, eval_add, eval_mul, eval_C, eval_map_apply, derivative_add, derivative_C,
        derivative_mul, derivative_X, zero_add, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero]
      simpa using (eval_map_apply (p := B) (evalRingHom (0 : K)) (C a)).symm
    have evalG : G.eval (C a) = (C a)^f.degreeOf 1 * val f (C (q+a)) (C (r+a⁻¹) + X) := by
      have e := contact_aeval (S := K[X]) f (C q) (C r + X) (h := C a) (u := C a⁻¹)
        (by rw [← C_mul,mul_inv_cancel₀ ha,C_1])
      simpa [G, map_add,add_right_comm] using e
    have dc : (val f (C (q+a)) (C (r+a⁻¹) + X)).derivative =
        val (dw f) (C (q+a)) (C (r+a⁻¹) + X) := by
      have e := chain ((derivative' (R := K)).restrictScalars k) f (C (q+a)) (C (r+a⁻¹) + X)
      simpa using e
    have e0 : (val (dw f) (C (q+a)) (C (r+a⁻¹) + X)).eval 0 =
        val (dw f) (q+a) (r+a⁻¹) := by
      have e := map_val ev₀ (dw f) (C (q+a)) (C (r+a⁻¹) + X)
      have ex : ev₀ (C (q+a)) = q+a := eval_C
      have ey : ev₀ (C (r+a⁻¹) + X) = r+a⁻¹ := by
        change (C (r+a⁻¹) + X).eval 0 = _
        rw [eval_add,eval_C,eval_X,add_zero]
      rw [ex,ey] at e
      exact e
    have cte : PowerSeries.constantCoeff.comp liftS.toRingHom = evalRingHom (0 : K) := by
      ext b <;> simp [liftS,s,aeval_def,PowerSeries.algebraMap_eq]
    rw [Polynomial.map_map,cte,← evalB,evalG,← C_pow, derivative_mul, derivative_C,zero_mul,
      zero_add,dc,eval_mul,eval_C,e0]
end Vertical
end
end Erdos104.SplitFoldJet
namespace Erdos104.SplitFoldJet
noncomputable section
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem contact_simple_lift (g : Plane k) {q r a : K} (h0 : (contact g q r).IsRoot a)
    (h1 : (contact g q r).derivative.eval a ≠ 0) : Nonempty (SimpleBranch (deformed g q r) a) := by
  obtain ⟨V,hV,-⟩ := vertical_expansion g q r
  exact simple_lift hV h0 h1
def slopeSq (f : Plane k) (z w t : K) :=
  -(2 * val (dw f) z w) / (mu f z w t - 2 * val (dw f) z w / t^3)
namespace Normal
variable [CharZero K] {D : Derivation k K K} {f : Plane k} {z w t : K} (n : Normal D f z w t)
include n
theorem slopeSq_ne : slopeSq f z w t ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) n.smooth)) n.fiber_curvature_ne
theorem branches_of_sq {c : K} (hc : c^2 = slopeSq f z w t) :
    Nonempty (FoldBranches (deformed f (z+t) (w+t⁻¹)) (-t) c) := by
  obtain ⟨V,hV,hv⟩ := vertical_expansion f (z+t) (w+t⁻¹)
  obtain ⟨h0,h1,h2⟩ := n.jets
  have ht := neg_ne_zero.mpr n.t_ne
  have hd := pow_ne_zero (f.degreeOf 1) ht
  have h2ne : (contact f (z+t) (w+t⁻¹)).derivative.derivative.eval (-t) ≠ 0 := by
    rw [h2]; exact mul_ne_zero hd n.fiber_curvature_ne
  apply folded_lift hV h0 h1 h2ne _
  · intro h; exact n.slopeSq_ne (by rw [← hc,h]; norm_num)
  · rw [h2,hv (-t) ht,hc]; simp only [add_neg_cancel_right,inv_neg]
    unfold slopeSq
    field_simp [hd,n.fiber_curvature_ne]
theorem branches [IsAlgClosed K] :
    ∃ c : K, c ≠ 0 ∧ c^2 = slopeSq f z w t ∧
      Nonempty (FoldBranches (deformed f (z+t) (w+t⁻¹)) (-t) c) := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (slopeSq f z w t) (n := 2) (by decide)
  exact ⟨c,fun h => n.slopeSq_ne (by rw [← hc,h]; norm_num),hc,n.branches_of_sq hc⟩
end Normal
theorem incidence_jets (q r : K) {h : PowerSeries K} (hh : PowerSeries.constantCoeff h ≠ 0) :
    PowerSeries.coeff 1 (PowerSeries.C q + h) = PowerSeries.coeff 1 h ∧
    PowerSeries.coeff 1 (PowerSeries.C r + PowerSeries.X^2 + h⁻¹) =
      -(PowerSeries.coeff 1 h) / (PowerSeries.constantCoeff h)^2 := by
  constructor
  · simp
  · have e := congrArg (PowerSeries.coeff 1) (PowerSeries.mul_inv_cancel h hh)
    simp [PowerSeries.coeff_one_mul] at e
    simp [PowerSeries.coeff_X_pow]
    field_simp [hh] at e ⊢
    linear_combination e
@[simp] theorem SimpleBranch.at_one {P : (PowerSeries K)[X]} {a : K} (b : SimpleBranch P a) :
    PowerSeries.coeff 1 b.h = 0 := by rw [b.jet]; simp [PowerSeries.coeff_one_mul]
end
end Erdos104.SplitFoldJet
namespace Erdos104.SplitFoldJet
noncomputable section
open Polynomial
variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  [Algebra K L] [IsScalarTower k K L]
end
end Erdos104.SplitFoldJet
namespace Erdos104.SplitFoldJet
noncomputable section
open Polynomial
variable {K : Type*} [Field K]
private theorem no_root_reduces (R : (PowerSeries K)[X]) {a : K} (ha : (red R).eval a ≠ 0) :
    a ∉ R.roots.map PowerSeries.constantCoeff := by
  rintro h
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp h
  apply ha
  rw [← red_eval]
  simp [show R.eval u = 0 from isRoot_of_mem_roots hu]
open scoped Classical in
private theorem reduced_count {P L R : (PowerSeries K)[X]} {a : K}
    (h : P = L * R) (hl : L.Splits) (ha : (red R).eval a ≠ 0) (hP : red P ≠ 0) :
    (P.roots.map PowerSeries.constantCoeff).count a = (red P).roots.count a := by
  classical
  have hr : red R ≠ 0 := by intro H; simp [H] at ha
  have hRp : a ∉ (red R).roots := fun H => ha (isRoot_of_mem_roots H)
  have ep : red P = red L * red R := by rw [h]; exact Polynomial.map_mul _
  have eL : red L ≠ 0 := by intro H; simp [ep,H] at hP
  rw [h, roots_mul (by intro H; simp [red,h,H] at hP), Multiset.map_add, Multiset.count_add,
    Multiset.count_eq_zero.mpr (no_root_reduces _ ha), ← hl.roots_map_of_ne_zero eL]
  simp only [red,Polynomial.map_mul,roots_mul (ep ▸ hP),Multiset.count_add,add_right_inj]
  exact (Multiset.count_eq_zero.mpr hRp).symm
theorem roots_reduce {P : (PowerSeries K)[X]} (hn : red P ≠ 0)
    (h : ∀ a, (red P).IsRoot a → Nonempty (SimpleBranch P a) ∨ ∃ c, Nonempty (FoldBranches P a c)) :
    P.roots.map PowerSeries.constantCoeff = (red P).roots := by
  classical
  ext a
  by_cases ha : (red P).IsRoot a
  · rcases h a ha with H | ⟨_, H⟩
    · obtain ⟨u⟩ := H
      exact reduced_count u.factor (Splits.X_sub_C _) u.rest_ne hn
    · obtain ⟨u⟩ := H
      exact reduced_count u.factor ((Splits.X_sub_C _).mul (Splits.X_sub_C _)) u.rest_ne hn
  · rw [Multiset.count_eq_zero.mpr (no_root_reduces _ ha),
      Multiset.count_eq_zero.mpr (mt isRoot_of_mem_roots ha)]
theorem splits_of_disks [IsAlgClosed K] {P : (PowerSeries K)[X]}
    (at_infty : PowerSeries.constantCoeff P.leadingCoeff ≠ 0)
    (h : ∀ a, (red P).IsRoot a → Nonempty (SimpleBranch P a) ∨ ∃ c, Nonempty (FoldBranches P a c)) :
    P.Splits := by
  have hn : red P ≠ 0 := by
    intro e; apply at_infty; simpa [red,coeff_map] using congrArg (fun p : K[X] => p.coeff P.natDegree) e
  rw [splits_iff_card_roots, ← Multiset.card_map (f := (PowerSeries.constantCoeff (R := K))),
    roots_reduce hn h, IsAlgClosed.card_roots_eq_natDegree]
  exact natDegree_map_of_leadingCoeff_ne_zero _ at_infty
theorem SimpleBranch.unique {P : (PowerSeries K)[X]} {a : K} (b : SimpleBranch P a)
    {u : PowerSeries K} (hu : P.IsRoot u) (ha : PowerSeries.constantCoeff u = a) : u = b.h := by
  change P.eval u = 0 at hu
  rw [b.factor,eval_mul,eval_sub,eval_X,eval_C] at hu
  apply sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right ?_)
  intro e; apply b.rest_ne; simpa [red_eval,ha] using congrArg PowerSeries.constantCoeff e
theorem FoldBranches.exhaust {P : (PowerSeries K)[X]} {a c : K} (b : FoldBranches P a c)
    {u : PowerSeries K} (hu : P.IsRoot u) (ha : PowerSeries.constantCoeff u = a) :
    u = b.plus ∨ u = b.minus := by
  change P.eval u = 0 at hu
  rw [b.factor,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_sub,eval_X,eval_C] at hu
  have H := (mul_eq_zero.mp hu).resolve_right (fun e => b.rest_ne (by simpa [red_eval,ha] using congrArg PowerSeries.constantCoeff e))
  simpa only [mul_eq_zero,sub_eq_zero] using H
end
end Erdos104.SplitFoldJet
namespace Erdos104.SplitFoldJet
noncomputable section
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem transcendental_of_derivation {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [CharZero k] (D : Derivation k A A) {x : A} (hx : D x ≠ 0) : Transcendental k x := by
  intro h
  have hs := (minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k x)
  have e := congrArg D (minpoly.aeval k x)
  rw [D.map_aeval,smul_eq_mul,map_zero] at e
  exact (mul_ne_zero hs hx) e
abbrev ArcFrac (K : Type*) [Field K] := FractionRing (PowerSeries K)
abbrev CenterField (k : Type*) [Field k] := FractionRing (Plane k)
theorem independent_center [CharZero K] {q : K} (r : K) (hq : Transcendental k q) :
    AlgebraicIndependent k ![PowerSeries.C q, PowerSeries.C r + PowerSeries.X^2] := by
  let w := PowerSeries.C r + (PowerSeries.X : PowerSeries K)^2
  have hw : Transcendental K w := by
    apply transcendental_of_derivation (PowerSeries.derivative K)
    simp [w,PowerSeries.X_ne_zero]; intro he; have H := congrArg PowerSeries.constantCoeff he; norm_num [map_ofNat] at H
  have hi := (algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ => q)).2 hq
  have hj := (algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ => w)).2 hw
  let v : Fin 2 → Unit ⊕ Unit := ![Sum.inr (),Sum.inl ()]
  have hv : Function.Injective v := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have H := (hi.sumElim_comp hj).comp v hv
  convert H using 1
  ext i; fin_cases i <;> rfl
section Fraction
variable {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
def fracArc (v : A →ₐ[k] PowerSeries K) (hv : Function.Injective v) :
    FractionRing A →ₐ[k] ArcFrac K :=
  IsFractionRing.liftAlgHom (g := (IsScalarTower.toAlgHom k _ _).comp v)
    ((IsFractionRing.injective (PowerSeries K) (ArcFrac K)).comp hv)
@[simp] theorem fracArc_algebraMap (v : A →ₐ[k] PowerSeries K) (hv : Function.Injective v) (x : A) :
    fracArc v hv (algebraMap A _ x) = algebraMap _ (ArcFrac K) (v x) :=
  IsFractionRing.lift_algebraMap (K := FractionRing A)
    (g := (algebraMap _ (ArcFrac K)).comp v.toRingHom)
    ((IsFractionRing.injective _ _).comp hv) x
end Fraction
def centerEmbedding [CharZero K] {q : K} (r : K) (hq : Transcendental k q) :
    CenterField k →ₐ[k] ArcFrac K :=
  fracArc _ (independent_center r hq)
@[simp] theorem centerEmbedding_polynomial [CharZero K] {q : K} (r : K) (hq : Transcendental k q)
    (p : Plane k) :
    centerEmbedding r hq (algebraMap _ _ p) = algebraMap _ (ArcFrac K)
      (val p (PowerSeries.C q) (PowerSeries.C r + PowerSeries.X^2)) :=
  fracArc_algebraMap _ _ p
end
end Erdos104.SplitFoldJet
namespace Erdos104.SplitFoldJet
noncomputable section
open Polynomial
variable {k R K : Type*} [Field k] [CommRing R] [Field K]
def face (f : Plane k) (i j : Fin 2) : k[X] :=
  ∑ m ∈ f.support, if m i = f.degreeOf i then monomial (m j) (f.coeff m) else 0
theorem face_ne {f : Plane k} (hf : f ≠ 0) (i j : Fin 2) (hij : i ≠ j) : face f i j ≠ 0 := by
  classical
  have hs : f.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hf)
  obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup _ hs (fun m : Fin 2 →₀ ℕ => m i)
  rw [← MvPolynomial.degreeOf_eq_sup] at hmax
  suffices (face f i j).coeff (m j) = f.coeff m by
    intro h
    exact (MvPolynomial.mem_support_iff.mp hm) (this.symm.trans (by simp [h]))
  rw [face,finsetSum_coeff,Finset.sum_eq_single m]
  · simp [hmax]
  · intro b _ hb
    by_cases hd : b i = f.degreeOf i
    · have h' : b j ≠ m j := by
        intro he; apply hb; ext l
        have hl : l = i ∨ l = j := by fin_cases l <;> fin_cases i <;> fin_cases j <;> first | decide | exact (hij rfl).elim
        rcases hl with rfl | rfl
        · exact hd.trans hmax
        · exact he
      simp [hd,coeff_monomial,h']
    · simp [hd]
  · exact fun H => (H hm).elim
section Bounds
variable [Algebra k R]
private theorem term_degree (b q r : R) (i j d : ℕ) (hj : j ≤ d) :
    (C b * (C q + X)^i * (C r * X + 1)^j * X^(d-j)).natDegree ≤ i + d := by
  compute_degree; omega
theorem contact_degree_le (f : Plane k) (q r : R) :
    (contact f q r).natDegree ≤ f.degreeOf 0 + f.degreeOf 1 := by
  apply natDegree_sum_le_of_forall_le
  intro m hm
  exact (term_degree _ _ _ _ _ _ (MvPolynomial.monomial_le_degreeOf 1 hm)).trans
    (Nat.add_le_add_right (MvPolynomial.monomial_le_degreeOf 0 hm) _)
private theorem high_term (b q r : R) {i j d e : ℕ} (hj : j ≤ d) (hi : i ≤ e) :
    (C b * (C q + X)^i * (C r * X + 1)^j * X^(d-j)).coeff (e+d) =
      if i=e then b*r^j else 0 := by
  split_ifs with h
  · subst e
    rw [show i+d=i+j+(d-j) by omega,coeff_mul_X_pow]
    have hz : (C q + X).natDegree ≤ 1 := by compute_degree
    have hw : (C r * X + 1).natDegree ≤ 1 := by compute_degree
    rw [coeff_mul_add_eq_of_natDegree_le (by compute_degree) (by compute_degree), coeff_C_mul]
    have eqz := coeff_pow_of_natDegree_le (m := i) hz
    have eqw := coeff_pow_of_natDegree_le (m := j) hw
    simp only [Nat.mul_one] at eqz eqw
    rw [eqz,eqw]; simp [coeff_one]
  · exact coeff_eq_zero_of_natDegree_lt ((term_degree _ _ _ _ _ _ hj).trans_lt (by omega))
theorem contact_edges (f : Plane k) (q r : R) :
    (contact f q r).eval 0 = aeval q (face f 1 0) ∧
    (contact f q r).coeff (f.degreeOf 0 + f.degreeOf 1) = aeval r (face f 0 1) := by
  classical
  constructor
  · simp only [contact, face,eval_finsetSum,map_sum]
    apply Finset.sum_congr rfl; intro m hm
    have hl := MvPolynomial.monomial_le_degreeOf 1 hm
    by_cases h : m 1 = f.degreeOf 1
    · simp [h,aeval_monomial]
    · have hd : f.degreeOf 1 - m 1 ≠ 0 := by omega
      simp [h,hd]
  · simp only [contact,face,finsetSum_coeff,map_sum]
    apply Finset.sum_congr rfl; intro m hm
    rw [high_term _ _ _ (MvPolynomial.monomial_le_degreeOf 1 hm) (MvPolynomial.monomial_le_degreeOf 0 hm)]
    split_ifs <;> simp [aeval_monomial]
end Bounds
variable [Algebra k K]
theorem boundary_generic {g : Plane k} (hg : g ≠ 0) {q r : K}
    (hq : Transcendental k q) (hr : Transcendental k r) :
    (contact g q r).eval 0 ≠ 0 ∧ (contact g q r).coeff (g.degreeOf 0 + g.degreeOf 1) ≠ 0 := by
  obtain ⟨h0,hd⟩ := contact_edges g q r
  rw [h0,hd]
  exact ⟨fun H => face_ne hg 1 0 (by decide) ((transcendental_iff.mp hq) _ H),
    fun H => face_ne hg 0 1 (by decide) ((transcendental_iff.mp hr) _ H)⟩
theorem red_deformed (g : Plane k) (q r : K) : red (deformed g q r) = contact g q r := by
  obtain ⟨V,hV,-⟩ := vertical_expansion g q r
  rw [hV]; simp [red,Polynomial.map_map]
namespace Normal
variable [CharZero k] {D : Derivation k K K} {f : Plane k} {z w t : K} (n : Normal D f z w t)
include n
theorem generic_residues : Transcendental k (z+t) ∧ Transcendental k (w+t⁻¹) := by
  have ⟨hz,hw⟩ := n.center_velocity
  exact ⟨transcendental_of_derivation D hz,transcendental_of_derivation D
    (hw ▸ div_ne_zero (neg_ne_zero.mpr hz) (pow_ne_zero _ n.t_ne))⟩
theorem no_escape {g : Plane k} (hg : g ≠ 0) :
    (contact g (z+t) (w+t⁻¹)).eval 0 ≠ 0 ∧
    (contact g (z+t) (w+t⁻¹)).natDegree = g.degreeOf 0 + g.degreeOf 1 ∧
    PowerSeries.constantCoeff (deformed g (z+t) (w+t⁻¹)).leadingCoeff ≠ 0 := by
  obtain ⟨h0,hd⟩ := boundary_generic hg n.generic_residues.1 n.generic_residues.2
  let N := g.degreeOf 0 + g.degreeOf 1
  let P := deformed g (z+t) (w+t⁻¹)
  have hP : PowerSeries.constantCoeff (P.coeff N) ≠ 0 := by
    have e := congrArg (fun p : K[X] => p.coeff N) (red_deformed g (z+t) (w+t⁻¹))
    exact fun H => hd (e.symm.trans ((coeff_map _ _).trans H))
  have hdeg : P.natDegree = N := natDegree_eq_of_le_of_coeff_ne_zero (contact_degree_le ..)
    (fun H => hP (by simp [H]))
  exact ⟨h0,natDegree_eq_of_le_of_coeff_ne_zero (contact_degree_le ..) hd,by
    change PowerSeries.constantCoeff (P.coeff P.natDegree) ≠ 0; rwa [hdeg]⟩
end Normal
end
end Erdos104.SplitFoldJet
namespace Erdos104.SplitFoldJet
noncomputable section
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
structure Clean (f g : Plane k) (z w t : K) : Prop where
  nonzero : g ≠ 0
  smooth : ∀ a, (contact g (z+t) (w+t⁻¹)).IsRoot a →
    val (dz g) (z+t+a) (w+t⁻¹+a⁻¹) ≠ 0 ∨ val (dw g) (z+t+a) (w+t⁻¹+a⁻¹) ≠ 0
  opposite : (contact g (z+t) (w+t⁻¹)).IsRoot t → (contact g (z+t) (w+t⁻¹)).derivative.eval t ≠ 0
  target : (contact g (z+t) (w+t⁻¹)).IsRoot (-t) →
    g = f ∨ (contact g (z+t) (w+t⁻¹)).derivative.eval (-t) ≠ 0
namespace Normal
variable [CharZero k] [CharZero K] {D : Derivation k K K} {f g : Plane k} {z w t : K}
    (n : Normal D f z w t) (s : Clean f g z w t)
include n s
omit [CharZero K] in
theorem simple_or_target {a : K} (ha : (contact g (z+t) (w+t⁻¹)).IsRoot a) :
    Nonempty (SimpleBranch (deformed g (z+t) (w+t⁻¹)) a) ∨ (g = f ∧ a = -t) := by
  by_cases e : a = -t
  · subst a
    exact (s.target ha).elim (fun H => Or.inr ⟨H,rfl⟩) (fun H => Or.inl (contact_simple_lift _ ha H))
  left; apply contact_simple_lift _ ha; intro hd
  have h0 : a ≠ 0 := by rintro rfl; exact (n.no_escape s.nonzero).1 ha
  have hh := collision D g n.t_ne h0 n.center_velocity.1 n.center_velocity.2 ha hd (s.smooth a ha)
  obtain rfl := (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right e
  exact s.opposite ha hd
theorem splits [IsAlgClosed K] : (deformed g (z+t) (w+t⁻¹)).Splits := by
  apply splits_of_disks (n.no_escape s.nonzero).2.2
  intro a ha
  rw [red_deformed] at ha
  rcases n.simple_or_target s ha with h | ⟨rfl,rfl⟩
  · exact Or.inl h
  · obtain ⟨c,-,-,h⟩ := n.branches
    exact Or.inr ⟨c,h⟩
theorem locate [IsAlgClosed K] {T : Type*} [Field T]
    (j : PowerSeries K →+* T) (hj : Function.Injective j) {x : T}
    (hx : ((deformed g (z+t) (w+t⁻¹)).map j).IsRoot x) :
    ∃ u : PowerSeries K, j u = x ∧ PowerSeries.constantCoeff u ≠ 0 ∧
      (deformed g (z+t) (w+t⁻¹)).IsRoot u ∧
      ((∃ b : SimpleBranch (deformed g (z+t) (w+t⁻¹)) (PowerSeries.constantCoeff u), b.h = u) ∨
        (g = f ∧ PowerSeries.constantCoeff u = -t ∧ (PowerSeries.coeff 1 u)^2 = slopeSq f z w t)) := by
  let P := deformed g (z+t) (w+t⁻¹)
  have hn : P ≠ 0 := by intro e; exact (n.no_escape s.nonzero).2.2 (by change PowerSeries.constantCoeff P.leadingCoeff = 0; simp [e])
  have H := (mem_roots ((Polynomial.map_ne_zero_iff hj).mpr hn)).mpr hx
  rw [(n.splits s).roots_map_of_injective hj] at H
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp H
  have hu0 : P.IsRoot u := isRoot_of_mem_roots hu
  have ha := congrArg PowerSeries.constantCoeff (show P.eval u = 0 from hu0)
  rw [red_eval,map_zero] at ha
  change (red (deformed g _ _)).eval _ = _ at ha
  rw [red_deformed] at ha
  refine ⟨u,rfl,fun h => (n.no_escape s.nonzero).1 (h ▸ ha),hu0,?_⟩
  rcases n.simple_or_target s ha with H | ⟨rfl,h⟩
  · obtain ⟨b⟩ := H
    exact Or.inl ⟨b,(b.unique hu0 rfl).symm⟩
  · obtain ⟨c,-,hc,⟨b⟩⟩ := n.branches
    refine Or.inr ⟨rfl,h,?_⟩
    rcases b.exhaust hu0 h with H | H
    · rw [H,b.plus_one,hc]
    · rw [H,b.minus_one,neg_sq,hc]
end Normal
abbrev coord (k : Type*) [Field k] (i : Fin 2) : CenterField k :=
  algebraMap (Plane k) _ (MvPolynomial.X i)
def ordinary (g : Plane k) : (CenterField k)[X] := contact g (coord k 0) (coord k 1)
theorem ordinary_map [CharZero K] {q : K} (hq : Transcendental k q) (r : K) (g : Plane k) :
    (ordinary g).map (centerEmbedding r hq).toRingHom =
      (deformed g q r).map (algebraMap _ (ArcFrac K)) := by
  let j := IsScalarTower.toAlgHom k (PowerSeries K) (ArcFrac K)
  have e := map_contact j g (PowerSeries.C q) (PowerSeries.C r + PowerSeries.X^2)
  change (deformed g q r).map (algebraMap _ _) = _ at e
  rw [ordinary,map_contact,e]
  simp [coord,val,j]
end
end Erdos104.SplitFoldJet
