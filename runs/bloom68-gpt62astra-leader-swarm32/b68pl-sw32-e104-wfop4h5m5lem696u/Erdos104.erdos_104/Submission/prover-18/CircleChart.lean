import FormalConjecturesUtil

/-!
# Real half-angle coordinates for complex circles

A coordinate on an arbitrary finite circle set, with bounded bidegree transfer
of complex polynomial zero loci to nonnegative real polynomial zero loci.
-/
namespace Erdos104.CircleChart

open Complex Polynomial
open scoped Polynomial.Bivariate

private noncomputable def den (x : ℝ) : ℂ := 1 - Complex.I * (x : ℂ)
private noncomputable def num (x : ℝ) : ℂ := 1 + Complex.I * (x : ℂ)
private noncomputable def unitParam (x : ℝ) : ℂ := num x / den x

private lemma den_ne (x : ℝ) : den x ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [den, Complex.mul_re] at this

private lemma param_injective : Function.Injective unitParam := by
  intro x y h
  have he := (div_eq_div_iff (den_ne x) (den_ne y)).mp h
  have := congrArg Complex.im he
  simp [num, den, Complex.mul_im, Complex.mul_re] at this
  linarith

private lemma param_norm (x : ℝ) : ‖unitParam x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, ← Complex.normSq_eq_norm_sq, unitParam, map_div₀]
  have e : Complex.normSq (num x) = Complex.normSq (den x) := by
    simp [Complex.normSq_apply, num, den, Complex.mul_im, Complex.mul_re]
  rw [e, div_self (mt Complex.normSq_eq_zero.mp (den_ne x))]

private lemma param_inverse (z : ℂ) (hn : ‖z‖ = 1) (hz : z ≠ -1) :
    unitParam (z.im / (1+z.re)) = z := by
  have hsq : z.re*z.re + z.im*z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    simpa [Complex.normSq_apply, hn] using this
  have h0 : (1+z.re) ≠ 0 := by
    intro h
    have hr : z.re = -1 := by linarith
    have hi : z.im = 0 := by rw [hr] at hsq; nlinarith [sq_nonneg z.im]
    apply hz
    apply Complex.ext <;> simpa using (by first | exact hr | exact hi)
  let t : ℝ := z.im / (1+z.re)
  change unitParam t = z
  apply (div_eq_iff (den_ne _)).mpr
  apply Complex.ext <;> simp [num, den, Complex.mul_re, Complex.mul_im] <;>
    dsimp only [t] <;> field_simp [h0] <;> nlinarith

private lemma choose_chart (r : ℝ) (hr : 0 < r) (A : Finset ℂ)
    (ha : ∀ a ∈ A, ‖a‖ = r) :
    ∃ (u : ℂ) (_ : u ≠ 0) (e : ℂ → ℝ), Set.InjOn e (A : Set ℂ) ∧
      ∀ a ∈ A, u * unitParam (e a) = a := by
  classical
  have hrC : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hI : Function.Injective (fun x : ℝ => (r:ℂ)*unitParam x) :=
    fun _ _ h => param_injective (mul_left_cancel₀ hrC h)
  obtain ⟨v, ⟨x,rfl⟩, hx⟩ := (Set.infinite_range_of_injective hI).exists_notMem_finset A
  let u : ℂ := -((r:ℂ)*unitParam x)
  have hu : ‖u‖ = r := by simp [u, param_norm, abs_of_pos hr]
  have h0 : u ≠ 0 := fun e => by rw [e, norm_zero] at hu; linarith
  let e (z : ℂ) : ℝ := (z/u).im/(1+(z/u).re)
  have he (a) (ha' : a ∈ A) : u * unitParam (e a) = a := by
    have hn : ‖a/u‖ = 1 := by rw [norm_div, ha a ha', hu, div_self hr.ne']
    have hne : a/u ≠ -1 := by
      intro h
      have := (div_eq_iff h0).mp h
      have eq : a = (r:ℂ)*unitParam x := by simpa [u] using this
      apply hx
      change (r:ℂ)*unitParam x ∈ A
      rwa [← eq]
    dsimp only [e]
    rw [param_inverse _ hn hne, mul_comm u _, div_mul_cancel₀ _ h0]
  exact ⟨u,h0,e, fun x hx y hy h => (he x hx).symm.trans ((congrArg (fun n => u*unitParam n) h).trans (he y hy)), he⟩

private noncomputable def factor (u : ℂ) (d i : ℕ) : ℂ[X] :=
   C (u^i) * ((1 + C Complex.I * X)^i * (1-C Complex.I*X)^(d-i))

private lemma factor_bound (u : ℂ) (d i : ℕ) (hi : i ≤ d) : (factor u d i).natDegree ≤ d := by
  have hx : ((C Complex.I)*X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h1 : (1+C Complex.I * X).natDegree ≤ 1 := (natDegree_add_le_of_le (by simp : (1 : ℂ[X]).natDegree ≤ 1) hx).trans (by decide)
  have h2 : (1-C Complex.I * X).natDegree ≤ 1 := (natDegree_sub_le_of_le (by simp : (1 : ℂ[X]).natDegree ≤ 1) hx).trans (by decide)
  exact (natDegree_C_mul_le ..).trans ((natDegree_mul_le_of_le (natDegree_pow_le_of_le i h1)
    (natDegree_pow_le_of_le (d-i) h2)).trans (by omega))

private lemma factor_eval (u : ℂ) (d i : ℕ) (hi : i ≤ d) (x : ℝ) :
    (factor u d i).eval (x:ℂ) = (den x)^d * (u*unitParam x)^i := by
  simp only [factor, eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one]
  change u ^ i * (num x ^ i * den x ^ (d-i)) = _
  unfold unitParam
  have hf : den x^d = den x^(d-i) * den x^i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hf, mul_pow, div_pow]
  field_simp [den_ne]

private noncomputable def transported (u : ℂ) (d : ℕ) (H : ℂ[X][Y]) : ℂ[X][Y] :=
    ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
      C (C ((H.coeff i).coeff j) * factor u d j) * ((factor u d i).map C)

private lemma swap_pair {K : Type*} [CommRing K] (P Q : K[X]) :
    Bivariate.swap (C P * Q.map C) = P.map C * C Q := by
  rw [map_mul, Bivariate.swap_C, Bivariate.swap_map_C]

private lemma transported_bound (u : ℂ) (d : ℕ) (H : ℂ[X][Y]) :
    (transported u d H).natDegree ≤ d ∧ (Bivariate.swap (transported u d H)).natDegree ≤ d := by
  dsimp only [transported]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (natDegree_C_mul_le ..).trans (natDegree_map_le.trans (factor_bound _ d i (by simpa using hi)))
  · simp only [map_sum, swap_pair]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (natDegree_mul_C_le ..).trans (natDegree_map_le.trans ((natDegree_C_mul_le ..).trans (factor_bound _ d j (by simpa using hj))))

private lemma eval_square_sum {K : Type*} [CommRing K] (x y : K) (H : K[X][Y]) (d : ℕ)
    (hD : H.natDegree ≤ d) (hI : ∀ i, (H.coeff i).natDegree ≤ d) :
    H.evalEval x y = ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
      (H.coeff i).coeff j * x^j * y^i := by
  rw [← eval₂_evalRingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (hI i)) _, Finset.sum_mul]

private lemma transported_eval (u : ℂ) (d : ℕ) (H : ℂ[X][Y])
    (hD : H.natDegree ≤ d) (hI : ∀ i, (H.coeff i).natDegree ≤ d) (x y : ℝ) :
    (transported u d H).evalEval (x:ℂ) (y:ℂ) = (den x ^ d * den y ^ d) *
      H.evalEval (u*unitParam x) (u*unitParam y) := by
  simp only [transported, evalEval_finsetSum, evalEval_mul, evalEval_C, evalEval_map_C, eval_mul, eval_C]
  rw [eval_square_sum _ _ _ d hD hI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [factor_eval u d i (by simpa using hi), factor_eval u d j (by simpa using hj)]
  ring

private lemma swap_coeff {K : Type*} [CommRing K] (P : K[X][Y]) (i j : ℕ) :
    ((Bivariate.swap P).coeff j).coeff i = (P.coeff i).coeff j := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp [coeff_add, hf, hg]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, coeff_add, coeff_add, coeff_add, coeff_add, hf, hg]
    | monomial m a =>
      simp only [Bivariate.swap_monomial_monomial, coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private noncomputable def part (L : ℂ →ₗ[ℝ] ℝ) (d : ℕ) (P : ℂ[X][Y]) : ℝ[X][Y] :=
    ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
      monomial i (monomial j (L ((P.coeff i).coeff j)))

private lemma part_bound (L : ℂ →ₗ[ℝ] ℝ) (d : ℕ) (P : ℂ[X][Y]) :
    (part L d P).natDegree ≤ d ∧ (Bivariate.swap (part L d P)).natDegree ≤ d := by
  dsimp only [part]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (natDegree_monomial_le _).trans (by simpa using hi)
  · simp only [map_sum, Bivariate.swap_monomial_monomial]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (natDegree_monomial_le _).trans (by simpa using hj)

private lemma part_eval (L : ℂ →ₗ[ℝ] ℝ) (d : ℕ) (P : ℂ[X][Y])
    (hD : P.natDegree ≤ d) (hS : (Bivariate.swap P).natDegree ≤ d) (x y : ℝ) :
    (part L d P).evalEval x y = L (P.evalEval (x:ℂ) (y:ℂ)) := by
  have hI (i) : (P.coeff i).natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [← swap_coeff, natDegree_le_iff_coeff_eq_zero.mp hS j hj, coeff_zero]
  rw [eval_square_sum _ _ _ d hD hI]
  simp only [part, evalEval, eval_finsetSum, eval_monomial, eval_mul, eval_pow, eval_C, map_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have h : ((P.coeff i).coeff j) * (x:ℂ)^j * (y:ℂ)^i = (x^j*y^i) • ((P.coeff i).coeff j) := by
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  rw [h, L.map_smul, smul_eq_mul]
  ring

private lemma grid_nonvanishing {H : ℂ[X][Y]} (hne : H ≠ 0) {v : ℝ → ℂ}
    (hv : Function.Injective v) : ∃ x y : ℝ, H.evalEval (v x) (v y) ≠ 0 := by
  by_contra! h
  apply hne
  have hm (x) : H.map (evalRingHom (v x)) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective hv).mono ?_
    rintro _ ⟨y,rfl⟩
    exact (map_evalRingHom_eval _ _ H).trans (h x y)
  apply Polynomial.ext
  intro i
  simp only [coeff_zero]
  apply eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective hv).mono ?_
  rintro _ ⟨x,rfl⟩
  simpa [Polynomial.IsRoot, coeff_map] using congrArg (fun q : ℂ[X] => q.coeff i) (hm x)

/-- A single real coordinate chart injective on the finite input. Each complex
polynomial zero locus on pairs of input points becomes the zero locus of a
*nonnegative*, nonzero real polynomial of at most twice the bidegree. -/
theorem chart_transfer (r : ℝ) (hr : 0 < r) (A : Finset ℂ)
    (ha : ∀ a ∈ A, ‖a‖ = r) :
    ∃ e : ℂ → ℝ, Set.InjOn e (A : Set ℂ) ∧
    ∀ (d : ℕ) (H : ℂ[X][Y]), H ≠ 0 → H.natDegree ≤ d → (∀ i, (H.coeff i).natDegree ≤ d) →
    ∃ W : ℝ[X][Y], W ≠ 0 ∧ W.natDegree ≤ 2*d ∧ (Bivariate.swap W).natDegree ≤ 2*d ∧
      (∀ x y : ℝ, 0 ≤ W.evalEval x y) ∧
      ∀ x ∈ A, ∀ y ∈ A, W.evalEval (e x) (e y) = 0 ↔ H.evalEval x y = 0 := by
  obtain ⟨u,hu,e,heI,he⟩ := choose_chart r hr A ha
  refine ⟨e,heI,?_⟩
  intro d H hne hD hI
  let V := transported u d H
  let P := part Complex.reCLM.toLinearMap d V
  let Q := part Complex.imCLM.toLinearMap d V
  let W := P^2 + Q^2
  have hV := transported_bound u d H
  have hP := part_bound Complex.reCLM.toLinearMap d V
  have hQ := part_bound Complex.imCLM.toLinearMap d V
  have hW (x y : ℝ) : W.evalEval x y = Complex.normSq (V.evalEval (x:ℂ) (y:ℂ)) := by
    dsimp only [W, P, Q]
    rw [evalEval_add, evalEval_pow, evalEval_pow,
      part_eval _ d V hV.1 hV.2, part_eval _ d V hV.1 hV.2]
    simp [Complex.normSq_apply, pow_two]
  have zeros (x y : ℝ) : W.evalEval x y = 0 ↔ H.evalEval (u*unitParam x) (u*unitParam y) = 0 := by
    rw [hW, Complex.normSq_eq_zero, show V.evalEval (x:ℂ) (y:ℂ) = _ from transported_eval u d H hD hI x y]
    simp [den_ne]
  refine ⟨W,?_,?_,?_,fun x y => hW x y ▸ Complex.normSq_nonneg _,?_⟩
  · obtain ⟨x,y,hxy⟩ := grid_nonvanishing hne (v := fun x => u*unitParam x)
      (fun _ _ h => param_injective (mul_left_cancel₀ hu h))
    exact fun h => hxy ((zeros x y).mp (by rw [h, evalEval_zero]))
  · exact (natDegree_add_le_of_le (natDegree_pow_le_of_le 2 hP.1) (natDegree_pow_le_of_le 2 hQ.1)).trans (max_le le_rfl le_rfl)
  · dsimp only [W]
    rw [map_add, map_pow, map_pow]
    exact (natDegree_add_le_of_le (natDegree_pow_le_of_le 2 hP.2) (natDegree_pow_le_of_le 2 hQ.2)).trans (max_le le_rfl le_rfl)
  · intro x hx y hy
    simpa only [he x hx, he y hy] using zeros (e x) (e y)

end Erdos104.CircleChart
