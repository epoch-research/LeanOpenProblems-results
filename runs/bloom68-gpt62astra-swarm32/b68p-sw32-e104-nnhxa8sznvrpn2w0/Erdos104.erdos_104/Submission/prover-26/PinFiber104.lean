import Mathlib

/-! # Reduced constant fibers and squares in a finite extension of a rational function field

The different only enters in `eventually_isRadical_X_sub_C`. We use the affine integral
closure and the elementwise radical condition, not completions, places or a genus bound.
-/
namespace Erdos104.PinFiber
open Polynomial Filter
open scoped nonZeroDivisors

variable {K : Type*} [Field K]

lemma eventually_eval_ne_zero {p : K[X]} (hp : p ≠ 0) :
    ∀ᶠ x in cofinite, p.eval x ≠ 0 := by
  apply eventually_cofinite.mpr
  simpa only [not_not, IsRoot] using (finite_setOfPred_isRoot hp)

/-- Away from finitely many constants, `X-a` is a radical element of the affine model.
Here the model can be any module-finite torsion-free Dedekind extension. -/
theorem eventually_isRadical_X_sub_C (B : Type*) [CommRing B] [IsDedekindDomain B]
    [Algebra K[X] B] [Module.IsTorsionFree K[X] B] [Module.Finite K[X] B] [CharZero K] :
    ∀ᶠ a : K in cofinite, IsRadical (algebraMap K[X] B (X - C a)) := by
  classical
  let A := K[X]
  let f := algebraMap A B
  let _ := FractionRing.liftAlgebra A (FractionRing B)
  have := FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  have : Algebra.IsAlgebraic (FractionRing A) (FractionRing B) := isAlgebraic_of_isFractionRing A B ..
  have hn : (differentIdeal A B).comap f ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot differentIdeal_ne_bot
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  filter_upwards [eventually_eval_ne_zero hg0] with a ha
  let x : A := X - C a
  let p : Ideal A := Ideal.span {x}
  have hx : Irreducible x := irreducible_X_sub_C a
  have hp : p ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx.ne_zero
  have : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hx
  have hsq : Squarefree (p.map f) := by
    intro Q hQ
    have hQ2 : Q ^ 2 ∣ p.map f := by simpa [sq] using hQ
    have hd : Q ∣ differentIdeal A B := by
      simpa using pow_sub_one_dvd_differentIdeal A Q 2 hp hQ2
    have h1 : f x ∈ Q := (Ideal.dvd_iff_le.mp ((dvd_pow_self Q two_ne_zero).trans hQ2))
      (Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_singleton x)))
    have h2 : f g ∈ Q := Ideal.dvd_iff_le.mp hd hg
    obtain ⟨u, v, huv⟩ := hx.coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp ha)
    apply Ideal.isUnit_iff.mpr
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← map_one f, ← huv, map_add, map_mul, map_mul]
    exact Q.add_mem (Q.mul_mem_left _ h1) (Q.mul_mem_left _ h2)
  have hmap : p.map f = Ideal.span {f x} := by simp [p, Ideal.map_span]
  intro n y h
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_le_iff_mem,
    ← Ideal.dvd_iff_le, ← hmap]
  apply hsq.isRadical n
  rw [Ideal.span_singleton_pow, Ideal.dvd_iff_le, hmap, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton]
  exact h

/-- The parity obstruction in a domain. After clearing denominators, the second factor
is `p*u - t`; there is no regularity hypothesis on an initially chosen square root. -/
theorem dvd_residue_of_square {B : Type*} [CommRing B] [IsDomain B] {p u t r : B}
    (hp : p ≠ 0) (hred : IsRadical p) (h : r ^ 2 = p*u*(p*u-t)) : p ∣ t*u := by
  obtain ⟨s, rfl⟩ := hred 2 r (show p ∣ r^2 by rw [h]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have he : p * (p * s^2) = p * (u*(p*u-t)) := by linear_combination h
  have he' := mul_left_cancel₀ hp he
  exact ⟨u^2 - s^2, by linear_combination he'⟩

/-- A square in the field gives an actual congruence in the affine normalization. `d`
is a fixed clearing denominator for `w`; it need not be a denominator for the roots. -/
lemma cleared_residue {A E : Type*} [CommRing A] [Field E] [Algebra A E] (p d c : A)
    (w : E) (hW : IsIntegral A (algebraMap A E d * w))
    (hp : algebraMap A (integralClosure A E) p ≠ 0)
    (hred : IsRadical (algebraMap A (integralClosure A E) p))
    (hs : let D := algebraMap A E p * (w - algebraMap A E c); IsSquare (D * (D-4))) :
    let f := algebraMap A (integralClosure A E)
    let W : integralClosure A E := ⟨algebraMap A E d * w, hW⟩
    f p ∣ (4 * f d) * (W - f (d*c)) := by
  let f := algebraMap A (integralClosure A E)
  let F := algebraMap A E
  let W : integralClosure A E := ⟨F d*w, hW⟩
  let u := W - f (d*c)
  let t := 4 * f d
  obtain ⟨r, hr⟩ := hs
  have he : (F d * r)^2 = (f p * u * (f p*u - t) : integralClosure A E).val := by
    change (F d * r)^2 = F p*(F d*w-F (d*c))*(F p*(F d*w-F (d*c))-4*F d)
    rw [map_mul]
    change F p * (w - F c) * (F p*(w - F c)-4) = r*r at hr
    linear_combination -(F d)^2 * hr
  let R : integralClosure A E := ⟨F d*r, IsIntegral.of_pow (n := 2) (by decide) (he ▸
    (f p * u * (f p*u - t)).property)⟩
  exact dvd_residue_of_square (r := R) hp hred (Subtype.ext he)

lemma eq_of_eventually_eval_eq {I : Type*} [Infinite I] {a : I → K}
    (ha : Function.Injective a) {p q : K[X]}
    (h : ∀ᶠ i in cofinite, p.eval (a i) = q.eval (a i)) : p = q := by
  by_contra hpq
  have hne := ha.tendsto_cofinite.eventually (eventually_eval_ne_zero (sub_ne_zero.mpr hpq))
  obtain ⟨i, hi, hi'⟩ := (h.and hne).exists
  exact hi' (by simp [hi])

/-- Proportional residues along infinitely many scalar fibers give a rational scalar of
proportionality. The numerator and denominator also interpolate the given scalar residues. -/
lemma rational_of_residues {I B : Type*} [Infinite I] [CommRing B] [Algebra K[X] B]
    [Module.Free K[X] B] (U V : B) (hV : V ≠ 0) (a b : I → K) (ha : Function.Injective a)
    (h : ∀ᶠ i in cofinite, algebraMap K[X] B (X - C (a i)) ∣ U - C (b i) • V) :
    ∃ p q : K[X], q ≠ 0 ∧ q • U = p • V ∧
      ∀ᶠ i in cofinite, p.eval (a i) = b i * q.eval (a i) := by
  classical
  let e := Module.Free.chooseBasis K[X] B
  have h1 : ∃ j, e.coord j V ≠ 0 := by
    by_contra! hh
    exact hV (e.ext_elem fun j ↦ by simpa [← Module.Basis.coord_apply] using hh j)
  obtain ⟨j, hj⟩ := h1
  have hval l : ∀ᶠ i in cofinite, (e.coord l U).eval (a i) = b i * (e.coord l V).eval (a i) := by
    filter_upwards [h] with i hi
    obtain ⟨v, hv⟩ := hi
    rw [← Algebra.smul_def] at hv
    have hev := congrArg (fun u ↦ (e.coord l u).eval (a i)) hv
    simpa [sub_eq_zero] using hev
  refine ⟨e.coord j U, e.coord j V, hj, e.ext_elem fun l ↦ ?_, hval j⟩
  change e.coord l (_ • U) = e.coord l (_ • V)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  apply eq_of_eventually_eval_eq ha
  filter_upwards [hval j, hval l] with i hi hl
  simp only [eval_mul, hi, hl]; ring

/-- One-variable key lemma. `L` is the rational function field in any fraction-field
presentation; `E/L` is finite. All the square tests take place in `E`, not in `L`. -/
theorem certificate_of_finite (L E : Type*) [Field L] [Field E] [Algebra K[X] L]
    [IsFractionRing K[X] L] [Algebra L E] [Algebra K[X] E] [IsScalarTower K[X] L E]
    [FiniteDimensional L E] [CharZero K] {I : Type*} [Infinite I]
    (w : E) (a b : I → K) (ha : Function.Injective a)
    (hs : ∀ i, let f := algebraMap K[X] E
               let D := f (X - C (a i)) * (w - f (C (b i)))
               IsSquare (D * (D-4))) :
    ∃ p q : K[X], q ≠ 0 ∧ algebraMap K[X] E p = algebraMap K[X] E q * w ∧
      ∀ᶠ i in cofinite, p.eval (a i) = b i * q.eval (a i) := by
  classical
  let A := K[X]
  let B := integralClosure A E
  let f := algebraMap A B
  let F := algebraMap A E
  have : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective A L)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Module.IsTorsionFree A E := .trans_faithfulSMul A L E
  have : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A E
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A L E B
  have : Module.Free A B := IsIntegralClosure.module_free A L E B
  have : Module.Finite A B := IsIntegralClosure.finite A L E B
  obtain ⟨d, hd, hdw⟩ := exists_integral_multiples A L ({w} : Finset E)
  have hW : IsIntegral A (F d * w) := by simpa [F, ← Algebra.smul_def] using hdw w (by simp)
  let W : B := ⟨F d * w, hW⟩
  let U := (4*f d)*W
  let V := (4*f d)*f d
  have hFd : F d ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A E)).mpr hd
  have hV : V ≠ 0 := by
    intro e
    have he : 4 * F d * F d = 0 := congrArg Subtype.val e
    exact mul_ne_zero (mul_ne_zero (by norm_num) hFd) hFd he
  have h := ha.tendsto_cofinite.eventually (eventually_isRadical_X_sub_C (K := K) B)
  have hres : ∀ᶠ i in cofinite, f (X-C (a i)) ∣ U - C (b i) • V := by
    filter_upwards [h] with i hi
    have hx : f (X-C (a i)) ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr
      (X_sub_C_ne_zero _)
    have hdiv := cleared_residue (X-C (a i)) d (C (b i)) w hW hx hi (hs i)
    change f _ ∣ (4*f d) * (W - f (d*C (b i))) at hdiv
    convert hdiv using 1
    simp only [U, V, Algebra.smul_def, map_mul, f]; ring
  obtain ⟨p, q, hq, he, hi⟩ := rational_of_residues U V hV a b ha hres
  refine ⟨p, q, hq, ?_, hi⟩
  rw [Algebra.smul_def, Algebra.smul_def] at he
  have hh : F q * (4*F d*(F d*w)) = F p * (4*F d*F d) := congrArg Subtype.val he
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (show (4:E) ≠ 0 by norm_num) hFd) hFd)
  change F p * _ = (F q * w) * _
  linear_combination -hh

end Erdos104.PinFiber
