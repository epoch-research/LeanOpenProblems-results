import FormalConjecturesUtil

/-! # Generic affine shear of a bivariate polynomial

The inner variable in `k[X][Y]` is `C X`, and the outer one is `Y`.
`shear c` means substitution `(X,Y) ↦ (X + c Y,Y)`; the corresponding
change of coordinates **on points** is `(x,y) ↦ (x - c y,y)`.

For `f ≠ 0` a nonzero direction polynomial detects degree drops. Away from its
roots, `monicShear c f` is monic of degree `totalDegree f`, is irreducible iff
`f` is, and defines the transported zero locus over every commutative `k`-algebra.
See `generic_monic_shear` for the exceptional-set bound and `exists_goodSlope`
for the infinite-field corollary.
-/

noncomputable section
namespace Shear31

open Polynomial
open scoped Polynomial.Bivariate

variable {k : Type*} [Field k]

private abbrev shearHom (c : k) : k[X][Y] →ₐ[k] k[X][Y] :=
  aevalAeval (C X + CC c * Y : k[X][Y]) Y

private theorem shearHom_comp_neg (c : k) :
    (shearHom c).comp (shearHom (-c)) = AlgHom.id _ _ := by
  apply (aevalAevalEquiv k k[X][Y]).symm.injective
  apply Prod.ext <;> simp [shearHom]
  ring

/-- The `k`-algebra automorphism `X ↦ X + c Y`, `Y ↦ Y`; its inverse uses `-c`. -/
def shear (c : k) : k[X][Y] ≃ₐ[k] k[X][Y] :=
  AlgEquiv.ofAlgHom (shearHom c) (shearHom (-c)) (shearHom_comp_neg c)
    (by simpa using shearHom_comp_neg (-c))

theorem shear_apply (c : k) (f : k[X][Y]) : shear c f = aevalAeval (C X + CC c * Y : k[X][Y]) Y f := rfl

@[simp] theorem shear_symm (c : k) : (shear c).symm = shear (-c) := AlgEquiv.ext fun _ ↦ rfl

@[simp] theorem shear_X (c : k) : shear c (C X) = C X + CC c * Y := by
  simp [shear, shearHom]

@[simp] theorem shear_Y (c : k) : shear c Y = Y := by simp [shear, shearHom]

@[simp] theorem shear_CC (a c : k) : shear c (CC a) = CC a := (shear c).commutes a

theorem shear_neg_apply_shear (c : k) (f : k[X][Y]) : shear (-c) (shear c f) = f :=
  (shear c).symm_apply_apply f

@[simp] theorem aevalAeval_shear {A : Type*} [CommRing A] [Algebra k A]
    (x y : A) (c : k) (f : k[X][Y]) :
    aevalAeval x y (shear c f) = aevalAeval (x + algebraMap k A c * y) y f := by
  have h : (aevalAeval x y).comp (shear c).toAlgHom =
      aevalAeval (x + algebraMap k A c * y) y := by
    ext <;> simp [shear, shearHom]
  exact DFunLike.congr_fun h f

theorem aevalAeval_shear_sub {A : Type*} [CommRing A] [Algebra k A]
    (x y : A) (c : k) (f : k[X][Y]) :
    aevalAeval (x - algebraMap k A c * y) y (shear c f) = aevalAeval x y f := by
  rw [aevalAeval_shear, sub_add_cancel]

/-- The usual total degree, via Mathlib's bivariate-to-multivariate equivalence. -/
abbrev totalDegree (f : k[X][Y]) : ℕ := (Bivariate.equivMvPolynomial k f).totalDegree

private abbrev Exp2 := Fin 2 →₀ ℕ

private theorem weight_eq (d : Exp2) : (d.sum fun _ n ↦ n) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

private theorem totalDegree_eq_sup (p : MvPolynomial (Fin 2) k) :
    p.totalDegree = p.support.sup (fun d : Exp2 ↦ d 0 + d 1) := by
  simp only [MvPolynomial.totalDegree, weight_eq]

private theorem exp_eq {s t : Exp2} (h0 : s 0 = t 0) (h1 : s 1 = t 1) : s = t := by
  ext i
  fin_cases i <;> assumption

private theorem symm_monomial (d : Exp2) (a : k) :
    (Bivariate.equivMvPolynomial k).symm (MvPolynomial.monomial d a) =
      monomial (d 1) (monomial (d 0) a) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp [← C_mul_X_pow_eq_monomial, mul_assoc]

private theorem expand_bivariate (f : k[X][Y]) :
    let p := Bivariate.equivMvPolynomial k f
    f = ∑ d ∈ p.support, monomial (d 1) (monomial (d 0) (p.coeff d)) := by
  simpa only [map_sum, symm_monomial, AlgEquiv.symm_apply_apply] using
    congrArg (Bivariate.equivMvPolynomial k).symm (Bivariate.equivMvPolynomial k f).as_sum

/-- The polynomial in the direction parameter: the top homogeneous part of `f` at `(T,1)`. -/
def directionPoly (f : k[X][Y]) : k[X] :=
  let p := Bivariate.equivMvPolynomial k f
  ∑ d ∈ p.support, if d 0 + d 1 = p.totalDegree then monomial (d 0) (p.coeff d) else 0

private theorem weight_le {p : MvPolynomial (Fin 2) k} {d : Exp2} (hd : d ∈ p.support) :
    d 0 + d 1 ≤ p.totalDegree := by
  rw [totalDegree_eq_sup]
  exact Finset.le_sup (f := fun t : Exp2 ↦ t 0 + t 1) hd

private abbrev tilted (c : k) : k[X][Y] := C X + CC c * Y

private theorem natDegree_tilted (c : k) : (tilted c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

private theorem coeff_tilted (c : k) : (tilted c).coeff 1 = C c := by
  simp [tilted, coeff_C]

private theorem shear_monomial (c a : k) (i j : ℕ) :
    shear c (monomial j (monomial i a)) = CC a * (tilted c ^ i * Y ^ j) := by
  simp [← C_mul_X_pow_eq_monomial, tilted, mul_assoc]

private theorem natDegree_shear_monomial (c a : k) (i j : ℕ) :
    (shear c (monomial j (monomial i a))).natDegree ≤ i + j := by
  rw [shear_monomial]
  refine (natDegree_C_mul_le _ _).trans <| natDegree_mul_le.trans <| add_le_add ?_ ?_
  · simpa using natDegree_pow_le_of_le i (natDegree_tilted c)
  · exact natDegree_X_pow_le _

private theorem coeff_shear_monomial (c a : k) (i j n : ℕ) (h : i + j ≤ n) :
    (shear c (monomial j (monomial i a))).coeff n =
      C ((if i + j = n then monomial i a else 0 : k[X]).eval c) := by
  by_cases he : i + j = n
  · subst n
    rw [shear_monomial, coeff_C_mul, coeff_mul_X_pow]
    have hp := coeff_pow_of_natDegree_le (m := i) (natDegree_tilted c)
    simp only [Nat.mul_one, coeff_tilted] at hp
    simp [hp, eval_monomial]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_shear_monomial c a i j).trans_lt
      (lt_of_le_of_ne h he))]
    simp [he]

private theorem shear_eq_sum (c : k) (f : k[X][Y]) :
    let p := Bivariate.equivMvPolynomial k f
    shear c f = ∑ d ∈ p.support, shear c (monomial (d 1) (monomial (d 0) (p.coeff d))) := by
  simpa only [map_sum] using congrArg (shear c) (expand_bivariate f)

theorem natDegree_shear_le (c : k) (f : k[X][Y]) : (shear c f).natDegree ≤ totalDegree f := by
  rw [shear_eq_sum]
  exact natDegree_sum_le_of_forall_le _ _ (fun d hd ↦ (natDegree_shear_monomial c _ _ _).trans
    (weight_le hd))

/-- Even at an exceptional direction, the degree-`D` coefficient is the stated scalar (then 0). -/
theorem coeff_shear_totalDegree (c : k) (f : k[X][Y]) :
    (shear c f).coeff (totalDegree f) = C ((directionPoly f).eval c) := by
  rw [shear_eq_sum]
  simp only [finsetSum_coeff, directionPoly, eval_finsetSum, map_sum]
  exact Finset.sum_congr rfl fun d hd ↦ coeff_shear_monomial c _ _ _ _ (weight_le hd)

/-- Reading the two coefficients in the order `Y` then `X` reads the corresponding
multivariate coefficient. -/
theorem coeff_equivMvPolynomial (f : k[X][Y]) (d : Fin 2 →₀ ℕ) :
    (Bivariate.equivMvPolynomial k f).coeff d = (f.coeff (d 1)).coeff (d 0) := by
  classical
  suffices h : ∀ p : MvPolynomial (Fin 2) k, p.coeff d =
      (((Bivariate.equivMvPolynomial k).symm p).coeff (d 1)).coeff (d 0) by
    simpa only [AlgEquiv.symm_apply_apply] using h (Bivariate.equivMvPolynomial k f)
  intro p
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, MvPolynomial.coeff_add, hp, hq]
  | monomial s a =>
    rw [symm_monomial, MvPolynomial.coeff_monomial]
    by_cases h1 : s 1 = d 1
    · by_cases h0 : s 0 = d 0
      · simp [exp_eq h0 h1]
      · have hn : s ≠ d := fun e ↦ h0 (e ▸ rfl)
        simp [hn, h1, h0, coeff_monomial]
    · have hn : s ≠ d := fun e ↦ h1 (e ▸ rfl)
      simp [hn, h1, coeff_monomial]

theorem coeff_coeff_swap (f : k[X][Y]) (i j : ℕ) :
    ((Bivariate.swap f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m b =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hn : n = j <;> by_cases hm : m = i <;> simp [coeff_monomial, hn, hm]

/-- The usual total degree is bounded by the sum of the two coordinate degrees. -/
theorem totalDegree_le_add (f : k[X][Y]) :
    totalDegree f ≤ f.natDegree + (Bivariate.swap f).natDegree := by
  rw [totalDegree, totalDegree_eq_sup]
  refine Finset.sup_le fun d hd ↦ ?_
  have h := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_equivMvPolynomial] at h
  have hy : d 1 ≤ f.natDegree := le_natDegree_of_ne_zero (fun e ↦ h (by simp [e]))
  rw [← coeff_coeff_swap] at h
  have hx : d 0 ≤ (Bivariate.swap f).natDegree := le_natDegree_of_ne_zero (fun e ↦ h (by simp [e]))
  omega

theorem totalDegree_le_two_mul_max (f : k[X][Y]) :
    totalDegree f ≤ 2 * max f.natDegree (Bivariate.swap f).natDegree := by
  have := totalDegree_le_add f
  omega

theorem natDegree_directionPoly_le (f : k[X][Y]) :
    (directionPoly f).natDegree ≤ totalDegree f := by
  apply natDegree_sum_le_of_forall_le
  intro t ht
  split
  · exact (natDegree_monomial_le _).trans ((Nat.le_add_right _ _).trans (weight_le ht))
  · simp

theorem directionPoly_ne_zero {f : k[X][Y]} (hf : f ≠ 0) : directionPoly f ≠ 0 := by
  classical
  let p := Bivariate.equivMvPolynomial k f
  have hp : p ≠ 0 := by
    simpa only [p, map_zero] using (Bivariate.equivMvPolynomial k).injective.ne hf
  obtain ⟨d, hd, hm⟩ := p.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hp)
    (fun t : Exp2 ↦ t 0 + t 1)
  have hw : d 0 + d 1 = p.totalDegree := hm.symm.trans (totalDegree_eq_sup p).symm
  have hcoeff : (directionPoly f).coeff (d 0) = p.coeff d := by
    change (∑ t ∈ p.support, if t 0 + t 1 = p.totalDegree then monomial (t 0) (p.coeff t)
      else 0).coeff (d 0) = p.coeff d
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem d hd]
    · simp [hw]
    · intro t _ ht
      by_cases w : t 0 + t 1 = p.totalDegree
      · have hx : t 0 ≠ d 0 := fun h ↦ ht <| exp_eq h (by omega)
        simp [w, coeff_monomial, hx]
      · simp [w]
  intro h0
  exact (MvPolynomial.mem_support_iff.mp hd) (by simpa only [h0, coeff_zero] using hcoeff.symm)

/-- The finite set of exceptional directions. For `f ≠ 0` these are precisely the
roots of the degree-`D` scalar coefficient polynomial. -/
def badSlopes (f : k[X][Y]) : Finset k := by classical exact (directionPoly f).roots.toFinset

theorem card_badSlopes_le (f : k[X][Y]) : (badSlopes f).card ≤ totalDegree f := by
  classical
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_directionPoly_le f))

theorem mem_badSlopes_iff {f : k[X][Y]} (hf : f ≠ 0) (c : k) :
    c ∈ badSlopes f ↔ (directionPoly f).eval c = 0 := by
  classical rw [badSlopes, Multiset.mem_toFinset, mem_roots (directionPoly_ne_zero hf), IsRoot.def]

theorem natDegree_shear_eq {f : k[X][Y]} {c : k} (hc : (directionPoly f).eval c ≠ 0) :
    (shear c f).natDegree = totalDegree f :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_shear_le _ _) (by
    rw [coeff_shear_totalDegree]; exact C_ne_zero.mpr hc)

theorem leadingCoeff_shear {f : k[X][Y]} {c : k} (hc : (directionPoly f).eval c ≠ 0) :
    (shear c f).leadingCoeff = C ((directionPoly f).eval c) := by
  rw [← coeff_natDegree, natDegree_shear_eq hc, coeff_shear_totalDegree]

/-- The normalized sheared equation. Use it **outside** `badSlopes f` when `f ≠ 0`. -/
def monicShear (c : k) (f : k[X][Y]) : k[X][Y] := CC ((directionPoly f).eval c)⁻¹ * shear c f

theorem isMonicOfDegree_monicShear {f : k[X][Y]} {c : k} (hc : (directionPoly f).eval c ≠ 0) :
    (monicShear c f).IsMonicOfDegree (totalDegree f) := by
  rw [isMonicOfDegree_iff]
  refine ⟨(natDegree_C_mul_le _ _).trans (natDegree_shear_le _ _), ?_⟩
  rw [monicShear, coeff_C_mul, coeff_shear_totalDegree, ← map_mul, inv_mul_cancel₀ hc, map_one]

theorem irreducible_shear_iff (c : k) (f : k[X][Y]) :
    Irreducible (shear c f) ↔ Irreducible f := MulEquiv.irreducible_iff _

theorem irreducible_monicShear_iff {f : k[X][Y]} {c : k} (hc : (directionPoly f).eval c ≠ 0) :
    Irreducible (monicShear c f) ↔ Irreducible f := by
  have hu : IsUnit (CC ((directionPoly f).eval c)⁻¹) := ((inv_ne_zero hc).isUnit.map C).map C
  rw [monicShear, irreducible_isUnit_mul hu, irreducible_shear_iff]

/-- Normalize and transport an equation over any commutative `k`-algebra. The sign of the
change of coordinates on points is the opposite of the sign in `shear`. -/
theorem aevalAeval_monicShear_sub {A : Type*} [CommRing A] [Algebra k A]
    (x y : A) (c : k) (f : k[X][Y]) :
    aevalAeval (x - algebraMap k A c * y) y (monicShear c f) =
      algebraMap k A ((directionPoly f).eval c)⁻¹ * aevalAeval x y f := by
  rw [monicShear, map_mul, aevalAeval_shear_sub]
  exact congrArg (· * _) ((aevalAeval (x - algebraMap k A c * y) y : k[X][Y] →ₐ[k] A).commutes _)

theorem aevalAeval_monicShear_sub_eq_zero_iff {A : Type*} [CommRing A] [Algebra k A]
    (x y : A) {c : k} {f : k[X][Y]} (hc : (directionPoly f).eval c ≠ 0) :
    aevalAeval (x - algebraMap k A c * y) y (monicShear c f) = 0 ↔ aevalAeval x y f = 0 := by
  rw [aevalAeval_monicShear_sub]
  constructor
  · intro h
    have hh := congrArg (fun z : A ↦ algebraMap k A ((directionPoly f).eval c) * z) h
    simpa only [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, mul_zero] using hh
  · intro h
    rw [h, mul_zero]

theorem evalEval_shear (x y c : k) (f : k[X][Y]) :
    (shear c f).evalEval x y = f.evalEval (x + c * y) y := by
  simpa only [coe_aevalAeval_eq_evalEval, Algebra.algebraMap_self_apply] using
    aevalAeval_shear x y c f

theorem evalEval_shear_sub (x y c : k) (f : k[X][Y]) :
    (shear c f).evalEval (x - c * y) y = f.evalEval x y := by
  simpa only [coe_aevalAeval_eq_evalEval, Algebra.algebraMap_self_apply] using
    aevalAeval_shear_sub x y c f

theorem evalEval_monicShear_sub (x y c : k) (f : k[X][Y]) :
    (monicShear c f).evalEval (x - c * y) y = ((directionPoly f).eval c)⁻¹ * f.evalEval x y := by
  simpa only [coe_aevalAeval_eq_evalEval, Algebra.algebraMap_self_apply] using
    aevalAeval_monicShear_sub x y c f

/-- Both individual degrees are bounded by the usual total degree. -/
theorem natDegree_le_totalDegree (f : k[X][Y]) : f.natDegree ≤ totalDegree f := by
  nth_rw 1 [expand_bivariate f]
  exact natDegree_sum_le_of_forall_le _ _ fun d hd ↦ (natDegree_monomial_le _).trans
    ((Nat.le_add_left _ _).trans (weight_le hd))

theorem natDegree_swap_le_totalDegree (f : k[X][Y]) : (Bivariate.swap f).natDegree ≤ totalDegree f := by
  have h := congrArg (Bivariate.swap (R := k)) (expand_bivariate f)
  simp only [map_sum, Bivariate.swap_monomial_monomial] at h
  rw [h]
  exact natDegree_sum_le_of_forall_le _ _ fun d hd ↦ (natDegree_monomial_le _).trans
    ((Nat.le_add_right _ _).trans (weight_le hd))

private lemma totalDegree_tilted (c : k) : totalDegree (tilted c) ≤ 1 := by
  simp only [totalDegree, tilted, map_add, map_mul, Bivariate.equivMvPolynomial_C_X,
    Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_X]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private lemma totalDegree_shear_monomial (c a : k) (i j : ℕ) :
    totalDegree (shear c (monomial j (monomial i a))) ≤ i + j := by
  let p := Bivariate.equivMvPolynomial k (tilted c)
  have h : (p ^ i).totalDegree ≤ i := (MvPolynomial.totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left i (totalDegree_tilted c))
  simp only [shear_monomial, totalDegree, map_mul, map_pow,
    Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_X]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  exact add_le_add h (by simp)

private lemma totalDegree_shear_le (c : k) (f : k[X][Y]) : totalDegree (shear c f) ≤ totalDegree f := by
  change (Bivariate.equivMvPolynomial k (shear c f)).totalDegree ≤ _
  rw [shear_eq_sum, map_sum]
  exact MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ (totalDegree_shear_monomial c _ _ _).trans
    (weight_le hd)

/-- Total degree is unchanged by *every* shear, including an exceptional one. -/
theorem totalDegree_shear (c : k) (f : k[X][Y]) : totalDegree (shear c f) = totalDegree f := by
  refine (totalDegree_shear_le c f).antisymm ?_
  simpa only [shear_neg_apply_shear] using totalDegree_shear_le (-c) (shear c f)

theorem totalDegree_monicShear {f : k[X][Y]} {c : k} (hc : (directionPoly f).eval c ≠ 0) :
    totalDegree (monicShear c f) = totalDegree f := by
  refine le_antisymm ?_ ?_
  · unfold monicShear totalDegree
    rw [map_mul, Bivariate.equivMvPolynomial_C_C]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_shear c f).le
  · rw [← (isMonicOfDegree_monicShear hc).natDegree_eq]
    exact natDegree_le_totalDegree _

/-- A slope is exceptional exactly when the `Y`-degree drops below the total degree. -/
theorem mem_badSlopes_iff_natDegree_lt {f : k[X][Y]} (hf : f ≠ 0) (c : k) :
    c ∈ badSlopes f ↔ (shear c f).natDegree < totalDegree f := by
  rw [mem_badSlopes_iff hf]
  constructor
  · intro h
    have hz : (shear c f).coeff (totalDegree f) = 0 := by rw [coeff_shear_totalDegree, h, map_zero]
    refine lt_of_le_of_ne (natDegree_shear_le _ _) fun he ↦ ?_
    rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hz
    exact hf ((shear c).injective (hz.trans (map_zero (shear c)).symm))
  · intro h
    by_contra hn
    exact h.ne (natDegree_shear_eq hn)

/-- All conclusions needed for a regular direction. `monicShear c f` is the explicit
scalar multiple in the definition above; `GoodSlope.unit` below supplies the scalar in `kˣ`. -/
structure GoodSlope (c : k) (f : k[X][Y]) : Prop where
  eval_ne_zero : (directionPoly f).eval c ≠ 0
  leadingCoeff_eq : (shear c f).leadingCoeff = C ((directionPoly f).eval c)
  natDegree_eq : (shear c f).natDegree = totalDegree f
  isMonicOfDegree : (monicShear c f).IsMonicOfDegree (totalDegree f)
  totalDegree_eq : totalDegree (monicShear c f) = totalDegree f
  irreducible_iff : Irreducible (monicShear c f) ↔ Irreducible f

def GoodSlope.unit {c : k} {f : k[X][Y]} (g : GoodSlope c f) : kˣ :=
  Units.mk0 _ g.eval_ne_zero

theorem GoodSlope.leadingCoeff_eq_unit {c : k} {f : k[X][Y]} (g : GoodSlope c f) :
    (shear c f).leadingCoeff = C (g.unit : k) := g.leadingCoeff_eq

theorem GoodSlope.monicShear_eq {c : k} {f : k[X][Y]} (g : GoodSlope c f) :
    monicShear c f = CC (↑g.unit⁻¹ : k) * shear c f := by simp [monicShear, GoodSlope.unit]

theorem goodSlope_of_notMem_badSlopes {f : k[X][Y]} (hf : f ≠ 0) {c : k} (hc : c ∉ badSlopes f) :
    GoodSlope c f := by
  have hn := (mem_badSlopes_iff hf c).not.mp hc
  exact ⟨hn, leadingCoeff_shear hn, natDegree_shear_eq hn, isMonicOfDegree_monicShear hn,
    totalDegree_monicShear hn, irreducible_monicShear_iff hn⟩

/-- Finite-exception version: the `Finset` is explicitly `badSlopes f`. -/
theorem generic_monic_shear {f : k[X][Y]} (hf : f ≠ 0) :
    ∃ bad : Finset k, bad.card ≤ totalDegree f ∧ ∀ c ∉ bad, GoodSlope c f :=
  ⟨badSlopes f, card_badSlopes_le f, fun _ ↦ goodSlope_of_notMem_badSlopes hf⟩

theorem exists_goodSlope [Infinite k] {f : k[X][Y]} (hf : f ≠ 0) : ∃ c, GoodSlope c f := by
  obtain ⟨c, hc⟩ := (badSlopes f).exists_notMem
  exact ⟨c, goodSlope_of_notMem_badSlopes hf hc⟩

/-- One may avoid any prescribed additional finite set of directions. -/
theorem exists_goodSlope_avoiding [Infinite k] {f : k[X][Y]} (hf : f ≠ 0) (s : Finset k) :
    ∃ c ∉ s, GoodSlope c f := by
  classical
  obtain ⟨c, hc⟩ := (s ∪ badSlopes f).exists_notMem
  exact ⟨c, fun hs ↦ hc (Finset.mem_union_left _ hs),
    goodSlope_of_notMem_badSlopes hf (fun h ↦ hc (Finset.mem_union_right _ h))⟩

end Shear31
end

#print axioms Shear31.generic_monic_shear
#print axioms Shear31.exists_goodSlope_avoiding
#print axioms Shear31.totalDegree_le_two_mul_max
#print axioms Shear31.totalDegree_shear
#print axioms Shear31.mem_badSlopes_iff_natDegree_lt
#print axioms Shear31.GoodSlope.leadingCoeff_eq_unit
#print axioms Shear31.GoodSlope.monicShear_eq
#print axioms Shear31.aevalAeval_monicShear_sub_eq_zero_iff
