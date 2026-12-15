import Submission.HN.OrbitAverage
import Submission.HN.OrbitPolynomialAverage
import Submission.HN.OrbitPolynomialContent
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Polynomial cancellation on a field line

A vector orthogonal to all vectors continuous for the ordinary topology of a
field line has zero weak average along each nonconstant polynomial on that line.
The argument uses shifts of size `j/J²`, the degree drop of differences, and
Jensen's inequality; the orbit maps need not be measurable.
-/

namespace HN.Orbit

open Filter Topology Polynomial HN.Regularize
open scoped InnerProductSpace

/-- Two distinct shifts of a nonconstant polynomial have a difference of degree
exactly one less. This is independent of the particular real subfield. -/
theorem natDegree_taylor_sub {F : Type*} [Field F] [CharZero F] (Q : F[X])
    (hQ : 0 < Q.natDegree) {r s : F} (hrs : r ≠ s) :
    (Q.taylor r - Q.taylor s).natDegree = Q.natDegree - 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hQ.ne'
  change Q.natDegree = n + 1 at hn
  have h₁ : (Q.hasseDeriv n).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le Q n).trans (by omega)
  have hChoose : (1 + n).choose n = n + 1 := by rw [Nat.add_comm 1 n, Nat.choose_succ_self_right]
  have hcoeff (u : F) : (Q.taylor u).coeff n = (n + 1 : ℕ) * Q.leadingCoeff * u + Q.coeff n := by
    rw [taylor_coeff, eval_eq_sum_range' (n := 2) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
      hasseDeriv_coeff, Nat.choose_self, Nat.cast_one, one_mul]
    rw [hChoose, show 1 + n = Q.natDegree by omega, coeff_natDegree]
    ring
  rw [hn, Nat.add_sub_cancel]
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro m hm
    rw [coeff_sub]
    by_cases heq : m = Q.natDegree
    · simp only [heq, coeff_taylor_natDegree, sub_self]
    · have hbig : Q.natDegree < m := by omega
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_taylor Q r).trans_lt hbig),
        coeff_eq_zero_of_natDegree_lt ((natDegree_taylor Q s).trans_lt hbig), sub_zero]
  · rw [coeff_sub, hcoeff, hcoeff, show
      (↑(n + 1) : F) * Q.leadingCoeff * r + Q.coeff n -
        ((↑(n + 1) : F) * Q.leadingCoeff * s + Q.coeff n) =
        (↑(n + 1) : F) * Q.leadingCoeff * (r - s) from by ring]
    have hQ₀ : Q ≠ 0 := by intro h; simp [h] at hQ
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hQ₀))
      (sub_ne_zero.mpr hrs)

section ShiftAveraging

variable {E : Subfield ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- Average `J` shifts of size at most `1/J`. If the distinct shifted maps are
orthogonal after scalar averaging, Jensen gives the `1/√J` bound and the
translation boundary estimate costs `2/J`. -/
private theorem norm_weakAverage_le_of_shift_orthogonal (M : IntervalAverage E)
    (F : BoundedVectors E H) (B : ℝ) (hF : ∀ t, ‖F.1 t‖ = B)
    (J : ℕ) (hJ : 0 < J) (shift : ℕ → E)
    (hshift : ∀ j ∈ Finset.range J, |(shift j : ℝ)| ≤ (J : ℝ)⁻¹)
    (hpair : ∀ j ∈ Finset.range J, ∀ k ∈ Finset.range J, j ≠ k →
      M.toLinearMap ((BoundedVectors.precomp (· + shift j) F).inner
        (BoundedVectors.precomp (· + shift k) F)) = 0) :
    ‖M.weakAverage F‖ ≤ 2 * (J : ℝ)⁻¹ * B + Real.sqrt ((J : ℝ)⁻¹) * B := by
  let W (j : ℕ) := BoundedVectors.precomp (· + shift j) F
  let S := ∑ j ∈ Finset.range J, W j
  let V := M.weakAverage F
  let U : H := (J : ℝ)⁻¹ • M.weakAverage S
  have hJR : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hJin : 0 ≤ (J : ℝ)⁻¹ := inv_nonneg.mpr hJR.le
  have hB : 0 ≤ B := (hF 0) ▸ norm_nonneg _
  have hGram : S.normSq = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, (W j).inner (W k) := by
    apply BoundedFunctions.ext
    intro t
    simp only [S, BoundedVectors.normSq, BoundedVectors.inner_apply, BoundedVectors.sum_apply,
      BoundedFunctions.sum_apply]
    rw [sum_inner]
    simp only [inner_sum]
  have hdiag (j : ℕ) : (W j).inner (W j) = BoundedFunctions.const (B^2) := by
    apply BoundedFunctions.ext
    intro t
    simp only [W, BoundedVectors.inner_apply, real_inner_self_eq_norm_sq, BoundedVectors.precomp_apply,
      hF, BoundedFunctions.const_apply]
  have hsum : M.toLinearMap S.normSq = (J : ℝ) * B^2 := by
    rw [hGram, map_sum]
    calc
      _ = ∑ j ∈ Finset.range J, B^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_sum, Finset.sum_eq_single j]
        · rw [hdiag, M.map_const]
        · intro k hk hne
          exact hpair j hj k hk hne.symm
        · exact fun h => (h hj).elim
      _ = _ := by simp [nsmul_eq_mul]
  have hUnorm : ‖U‖ ≤ Real.sqrt ((J : ℝ)⁻¹) * B := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hJin]
    change ‖(J : ℝ)⁻¹ • M.weakAverage S‖^2 ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hJin, mul_pow]
    calc
      _ ≤ ((J : ℝ)⁻¹)^2 * ((J : ℝ) * B^2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [hsum] using M.norm_weakAverage_sq_le S
      _ = _ := by field_simp
  have hcenter : U - V = (J : ℝ)⁻¹ • ∑ j ∈ Finset.range J, (M.weakAverage (W j) - V) := by
    dsimp only [U, S]
    rw [map_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hJR.ne', one_smul]
  have hbd : ‖U - V‖ ≤ 2 * (J : ℝ)⁻¹ * B := by
    rw [hcenter, norm_smul, Real.norm_eq_abs, abs_of_nonneg hJin]
    calc
      _ ≤ (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ‖M.weakAverage (W j) - V‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hJin
      _ ≤ (J : ℝ)⁻¹ * ∑ _j ∈ Finset.range J, (2 * (J : ℝ)⁻¹ * B) := by
        apply mul_le_mul_of_nonneg_left _ hJin
        apply Finset.sum_le_sum
        intro j hj
        have h := M.norm_weakAverage_shift_sub_le (shift j) F B (fun t => (hF t).le)
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hshift j hj) (by norm_num)) hB)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hJR.ne', one_mul]
  calc
    ‖V‖ = ‖U - (U - V)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖U‖ + ‖U - V‖ := norm_sub_le _ _
    _ ≤ 2 * (J : ℝ)⁻¹ * B + Real.sqrt ((J : ℝ)⁻¹) * B := by linarith

end ShiftAveraging

variable {E : Subfield ℝ} {A H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The additive parametrization `t ↦ t • a` of a field line. -/
noncomputable def fieldLine (E : Subfield ℝ) {A : Type*} [AddCommGroup A] [Module E A] (a : A) : E →+ A where
  toFun t := t • a
  map_zero' := zero_smul E a
  map_add' s t := add_smul s t a

@[simp] theorem fieldLine_apply (E : Subfield ℝ) {A : Type*} [AddCommGroup A] [Module E A]
    (a : A) (t : E) : fieldLine E a t = t • a := rfl

namespace Action

variable [AddGroup A] (ρ : Action A H) (line : E →+ A)

/-- Ordinary continuity along a line at the origin. The action itself is discrete. -/
def LineContinuous (y : H) : Prop := Tendsto (fun t : E => ρ.T (line t) y) (𝓝 0) (𝓝 y)

/-- Translating by a displacement in the line preserves line continuity. -/
theorem lineContinuous_translate {y : H} (hy : ρ.LineContinuous line y) (s : E) :
    ρ.LineContinuous line (ρ.T (line s) y) := by
  refine Tendsto.congr' (Eventually.of_forall fun t => ?_)
    (((ρ.T (line s)).continuous.tendsto _).comp hy)
  change ρ.T (line s) (ρ.T (line t) y) = ρ.T (line t) (ρ.T (line s) y)
  rw [← ρ.add_apply, ← ρ.add_apply, ← line.map_add, ← line.map_add, add_comm s t]

/-- Removing the translation on the right of an inner product. -/
theorem inner_translate_translate (x y : A) (v w : H) :
    ⟪ρ.T x v, ρ.T y w⟫_ℝ = ⟪ρ.T (-y + x) v, w⟫_ℝ := calc
  _ = ⟪ρ.T (-y) (ρ.T x v), ρ.T (-y) (ρ.T y w)⟫_ℝ :=
    ((ρ.T (-y)).inner_map_map _ _).symm
  _ = _ := by rw [← ρ.add_apply, ← ρ.add_apply, neg_add_cancel, ρ.zero_apply]

/-- The paired displacement on a field line is a difference of its parameters. -/
theorem inner_line_translate_translate (x y : E) (v w : H) :
    ⟪ρ.T (line x) v, ρ.T (line y) w⟫_ℝ = ⟪ρ.T (line (x - y)) v, w⟫_ℝ := by
  rw [ρ.inner_translate_translate, sub_eq_neg_add, line.map_add, line.map_neg]

/-- The orbit map along a polynomial is uniformly bounded, with norm `‖w‖` at each point. -/
noncomputable def polynomialOrbit (Q : E[X]) (w : H) : BoundedVectors E H :=
  BoundedVectors.ofBound (fun t => ρ.T (line (Q.eval t)) w) ‖w‖ fun _ =>
    (LinearIsometryEquiv.norm_map _ _).le

@[simp] theorem polynomialOrbit_apply (Q : E[X]) (w : H) (t : E) :
    (ρ.polynomialOrbit line Q w).1 t = ρ.T (line (Q.eval t)) w := rfl

@[simp] theorem norm_polynomialOrbit_apply (Q : E[X]) (w : H) (t : E) :
    ‖(ρ.polynomialOrbit line Q w).1 t‖ = ‖w‖ := (ρ.T (line (Q.eval t))).norm_map w

variable [CompleteSpace H] (M : IntervalAverage E) (w : H)

private theorem weakAverage_polynomial_eq_zero_of_natDegree_one
    (hw : ∀ y : H, ρ.LineContinuous line y → ⟪y, w⟫_ℝ = 0)
    (Q : E[X]) (hQ : Q.natDegree = 1) :
    M.weakAverage (ρ.polynomialOrbit line Q w) = 0 := by
  obtain ⟨c, hc, d, hcd⟩ := natDegree_eq_one.mp hQ
  let F := ρ.polynomialOrbit line Q w
  let V := M.weakAverage F
  have hmove (s : E) : BoundedVectors.mapIso (ρ.T (line s)) F =
      BoundedVectors.precomp (· + s / c) F := by
    apply BoundedVectors.ext
    intro t
    change ρ.T (line s) (ρ.T (line (Q.eval t)) w) = ρ.T (line (Q.eval (t + s / c))) w
    have hEval : Q.eval (t + s / c) = s + Q.eval t := by
      rw [← hcd]
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_add, mul_div_cancel₀ _ hc]
      ring
    rw [← ρ.add_apply, ← line.map_add, hEval]
  have hcont : ρ.LineContinuous line V := by
    have hbd (s : E) : ‖ρ.T (line s) V - V‖ ≤ 2 * |((s : ℝ) / (c : ℝ))| * ‖w‖ := by
      dsimp only [V]
      rw [← M.weakAverage_mapIso, hmove]
      simpa only [Subfield.coe_div] using M.norm_weakAverage_shift_sub_le (s / c) F ‖w‖
        (fun t => (ρ.norm_polynomialOrbit_apply line Q w t).le)
    have hu : Continuous (fun s : E => 2 * |((s : ℝ) / (c : ℝ))| * ‖w‖) :=
      (continuous_const.mul (continuous_subtype_val.div_const _).abs).mul continuous_const
    have hlim := hu.tendsto (0 : E)
    simp only [Subfield.coe_zero, zero_div, abs_zero, mul_zero, zero_mul] at hlim
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hbd hlim)
  have horth (y : H) (hy : ρ.LineContinuous line y) : ⟪V, y⟫_ℝ = 0 := by
    change ⟪M.weakAverage F, y⟫_ℝ = 0
    rw [M.inner_weakAverage, show F.innerConst y = 0 from ?_, map_zero]
    apply BoundedFunctions.ext
    intro t
    change ⟪ρ.T (line (Q.eval t)) w, y⟫_ℝ = 0
    have hi := ρ.inner_translate_translate 0 (line (Q.eval t)) y w
    rw [ρ.zero_apply, add_zero, ← line.map_neg] at hi
    exact (real_inner_comm _ _).trans (hi.trans (hw _ (ρ.lineContinuous_translate line hy _)))
  exact inner_self_eq_zero.mp (horth V hcont)

/-- Exact weak cancellation for every nonconstant polynomial on a field line.
The hypothesis is orthogonality only to vectors ordinarily continuous on that line. -/
theorem weakAverage_polynomial_eq_zero
    (hw : ∀ y : H, ρ.LineContinuous line y → ⟪y, w⟫_ℝ = 0)
    (Q : E[X]) (hQ : 0 < Q.natDegree) : M.weakAverage (ρ.polynomialOrbit line Q w) = 0 := by
  suffices aux : ∀ n : ℕ, ∀ P : E[X], P.natDegree = n → 0 < n →
      M.weakAverage (ρ.polynomialOrbit line P w) = 0 from aux _ Q rfl hQ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hPn hn
    by_cases h₁ : n = 1
    · exact ρ.weakAverage_polynomial_eq_zero_of_natDegree_one line M w hw P (hPn.trans h₁)
    have h₂ : 2 ≤ n := by omega
    have hAll (J : ℕ) (hJ : 0 < J) :
        ‖M.weakAverage (ρ.polynomialOrbit line P w)‖ ≤
          2 * (J : ℝ)⁻¹ * ‖w‖ + Real.sqrt ((J : ℝ)⁻¹) * ‖w‖ := by
      let shift (j : ℕ) : E := (j : E) / (J : E)^2
      have hJR : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
      have hJE : (J : E) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
      have hshiftInj : Function.Injective shift := fun _ _ h =>
        Nat.cast_injective ((div_left_inj' (pow_ne_zero _ hJE)).mp h)
      refine norm_weakAverage_le_of_shift_orthogonal M (ρ.polynomialOrbit line P w) ‖w‖
        (ρ.norm_polynomialOrbit_apply line P w) J hJ shift ?_ ?_
      · intro j hj
        dsimp [shift]
        rw [abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) / (J : ℝ)^2)]
        calc
          _ ≤ (J : ℝ) / (J : ℝ)^2 := div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) (by positivity)
          _ = _ := by field_simp
      · intro j _ k _ hjk
        let D := P.taylor (shift j) - P.taylor (shift k)
        have hd : D.natDegree = P.natDegree - 1 :=
          natDegree_taylor_sub P (hPn ▸ hn) (fun h => hjk (hshiftInj h))
        have hD := ih D.natDegree (by omega) D rfl (by omega)
        have hinner : (BoundedVectors.precomp (· + shift j) (ρ.polynomialOrbit line P w)).inner
            (BoundedVectors.precomp (· + shift k) (ρ.polynomialOrbit line P w)) =
            (ρ.polynomialOrbit line D w).innerConst w := by
          apply BoundedFunctions.ext
          intro t
          simp only [D, BoundedVectors.inner_apply, BoundedVectors.precomp_apply,
            BoundedVectors.innerConst_apply, polynomialOrbit_apply, ρ.inner_line_translate_translate,
            eval_sub, taylor_eval]
        rw [hinner, ← M.inner_weakAverage, hD, inner_zero_left]
    have hInv : Tendsto (fun J : ℕ => (J : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hInv
    have hleft := ((tendsto_const_nhds (x := (2 : ℝ))).mul hInv).mul
      (tendsto_const_nhds (x := ‖w‖))
    have hright := hSqrt.mul (tendsto_const_nhds (x := ‖w‖))
    have hlim : Tendsto (fun J : ℕ => 2 * (J : ℝ)⁻¹ * ‖w‖ + Real.sqrt ((J : ℝ)⁻¹) * ‖w‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, zero_mul, Real.sqrt_zero, add_zero] using hleft.add hright
    apply norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    exact eventually_atTop.2 ⟨1, fun J hJ => hAll J (by omega)⟩

/-- The scalar coefficient of the residual vector has zero local average along
any polynomial of positive natural degree. -/
theorem polynomial_coefficient_average_eq_zero
    (hw : ∀ y : H, ρ.LineContinuous line y → ⟪y, w⟫_ℝ = 0)
    (Q : E[X]) (hQ : 0 < Q.natDegree) :
    M.toLinearMap ((ρ.polynomialOrbit line Q w).innerConst w) = 0 := by
  rw [← M.inner_weakAverage, ρ.weakAverage_polynomial_eq_zero line M w hw Q hQ, inner_zero_left]

/-- Cancellation stated for the interval-only interface used by midpoint arguments. -/
theorem polynomial_coefficient_onInterval_eq_zero
    (hw : ∀ y : H, ρ.LineContinuous line y → ⟪y, w⟫_ℝ = 0)
    (Q : E[X]) (hQ : 0 < Q.natDegree) :
    M.onInterval (BoundedFunctions.precomp (Subtype.val : Set.Icc (0 : E) 1 → E)
      ((ρ.polynomialOrbit line Q w).innerConst w)) = 0 :=
  (M.onInterval_precomp _).trans (ρ.polynomial_coefficient_average_eq_zero line M w hw Q hQ)

end Action
end HN.Orbit
