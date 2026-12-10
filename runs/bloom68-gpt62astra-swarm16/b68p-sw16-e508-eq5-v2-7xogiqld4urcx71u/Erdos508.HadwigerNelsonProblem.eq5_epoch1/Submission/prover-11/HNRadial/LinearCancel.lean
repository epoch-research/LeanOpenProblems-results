import Submission.HNRadial.RadialAction

/-! # Affine cancellation for arbitrary real translation representations

We take weak averages against `LocalIntegral.Λ`, using Hilbert space duality rather
than a Bochner integral. For a nonconstant affine parameter, translating the weak
average only translates its test weight. A continuous test thus gives a continuous
vector even if the original orbit is nonmeasurable.
-/

noncomputable section

namespace RadialAction

open LocalIntegral Filter Topology MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : Rep H)

private def absTest (ψ : LocalFun) : LocalFun := by
  refine ⟨fun t => |ψ t|, ?_, (compactSupport ψ).abs⟩
  obtain ⟨B, hB⟩ := bounded ψ
  exact ⟨B, fun t => (abs_abs _).trans_le (hB t)⟩

/-- Domination of a weighted scalar coefficient by any local majorant of `|ψ|`. -/
theorem Rep.abs_Λ_weightedCoeff_le (ψ χ : LocalFun) (v w : H) (u : ℝ → ℝ)
    (hχ : ∀ t, |ψ t| ≤ χ t) :
    |Λ (T.weightedCoeff ψ v w u)| ≤ (‖v‖ * Λ χ) * ‖w‖ := by
  calc
    |Λ (T.weightedCoeff ψ v w u)| ≤ Λ ((‖v‖ * ‖w‖) • χ) := by
      apply abs_Λ_le
      intro t
      simp only [Rep.weightedCoeff_apply, abs_mul, LocalIntegral.smul_apply]
      rw [mul_comm (‖v‖ * ‖w‖)]
      exact mul_le_mul (hχ t) (by simpa using abs_real_inner_le_norm (T.U (u t) v) w)
        (abs_nonneg _) ((abs_nonneg _).trans (hχ t))
    _ = (‖v‖ * Λ χ) * ‖w‖ := by simp only [map_smul, smul_eq_mul]; ring

private def Rep.coeffMap (ψ : LocalFun) (v : H) (u : ℝ → ℝ) : H →ₗ[ℝ] LocalFun where
  toFun w := T.weightedCoeff ψ v w u
  map_add' x y := LocalIntegral.ext fun t => by simp [inner_add_right, mul_add]
  map_smul' r x := LocalIntegral.ext fun t => by simp [inner_smul_right, mul_left_comm]

private def Rep.weakFunctional (ψ : LocalFun) (v : H) (u : ℝ → ℝ) : H →L[ℝ] ℝ :=
  (Λ.comp (T.coeffMap ψ v u)).mkContinuous (‖v‖ * Λ (absTest ψ)) fun w =>
    T.abs_Λ_weightedCoeff_le ψ (absTest ψ) v w u (fun _ => le_rfl)

/-- The vector representing the scalar weak averages; `u` and the orbit need not
be measurable. -/
def Rep.weakAverage [CompleteSpace H] (ψ : LocalFun) (v : H) (u : ℝ → ℝ) : H :=
  (InnerProductSpace.toDual ℝ H).symm (T.weakFunctional ψ v u)

@[simp] theorem Rep.inner_weakAverage [CompleteSpace H] (ψ : LocalFun) (v w : H) (u : ℝ → ℝ) :
    inner ℝ (T.weakAverage ψ v u) w = Λ (T.weightedCoeff ψ v w u) :=
  InnerProductSpace.toDual_symm_apply (y := T.weakFunctional ψ v u)

/-- The pointwise domination estimate also bounds the norm of the representing vector. -/
theorem Rep.norm_weakAverage_le [CompleteSpace H] (ψ χ : LocalFun) (v : H) (u : ℝ → ℝ)
    (hχ : ∀ t, |ψ t| ≤ χ t) : ‖T.weakAverage ψ v u‖ ≤ ‖v‖ * Λ χ := by
  rw [Rep.weakAverage, LinearIsometryEquiv.norm_map]
  exact (T.weakFunctional ψ v u).opNorm_le_bound
    (mul_nonneg (norm_nonneg _) (Λ_nonneg fun t => (abs_nonneg _).trans (hχ t)))
    (fun w => T.abs_Λ_weightedCoeff_le ψ χ v w u hχ)

private theorem Rep.inner_U_left (h : ℝ) (x y : H) :
    inner ℝ (T.U h x) y = inner ℝ x (T.U (-h) y) := by
  simpa only [T.zero, zero_sub, neg_neg] using (T.inner_move 0 (-h) x y).symm

private theorem Rep.weakAverage_sub [CompleteSpace H] (p q : LocalFun) (v : H) (u : ℝ → ℝ) :
    T.weakAverage (p - q) v u = T.weakAverage p v u - T.weakAverage q v u := by
  apply ext_inner_right ℝ
  intro w
  simp only [inner_sub_left, Rep.inner_weakAverage, ← map_sub]
  exact congrArg Λ (LocalIntegral.ext fun t => by simp [sub_mul])

/-- Translating the Riesz vector pulls the affine reparametrization back to a shift
of the test. This uses invariance of `Λ`, not a change of variables for an integral. -/
theorem Rep.translate_weakAverage_affine [CompleteSpace H] (ψ : LocalFun) (v : H)
    (a b : ℝ) (ha : a ≠ 0) (h : ℝ) :
    T.U h (T.weakAverage ψ v (fun t => a*t+b)) =
      T.weakAverage (shift (-h/a) ψ) v (fun t => a*t+b) := by
  apply ext_inner_right ℝ
  intro w
  rw [T.inner_U_left, T.inner_weakAverage, T.inner_weakAverage,
    ← Λ_shift (-h/a) (T.weightedCoeff ψ v (T.U (-h) w) _)]
  apply congrArg Λ
  ext t
  simp only [shift_apply, Rep.weightedCoeff_apply, T.inner_move]
  rw [show a*(t + -h/a) + b - -h = a*t+b by field_simp [ha]; ring]

/-- The translation modulus is controlled by the ordinary `L¹` shift modulus of the test. -/
theorem Rep.norm_translate_weakAverage_sub_le [CompleteSpace H]
    (ψ : LocalFun) (hψ : Continuous (ψ : ℝ → ℝ)) (v : H) (a b : ℝ) (ha : a ≠ 0) (h : ℝ) :
    ‖T.U h (T.weakAverage ψ v (fun t => a*t+b)) - T.weakAverage ψ v (fun t => a*t+b)‖ ≤
      ‖v‖ * Λ (shiftOsc ψ hψ (compactSupport ψ) (-h/a)) := by
  rw [T.translate_weakAverage_affine ψ v a b ha, ← T.weakAverage_sub]
  exact T.norm_weakAverage_le _ _ _ _ fun t => by simp [Real.norm_eq_abs]

/-- A weak average with a continuous compactly supported affine test has continuous orbit. -/
theorem Rep.continuous_orbit_weakAverage_affine [CompleteSpace H]
    (ψ : LocalFun) (hψ : Continuous (ψ : ℝ → ℝ)) (v : H) (a b : ℝ) (ha : a ≠ 0) :
    Continuous (fun h : ℝ => T.U h (T.weakAverage ψ v (fun t => a*t+b))) := by
  let A := T.weakAverage ψ v (fun t => a*t+b)
  have hscale : Tendsto (fun h : ℝ => -h/a) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.div_const a).tendsto (0 : ℝ)
  have hosc : Tendsto (fun h : ℝ => ‖v‖ * Λ (shiftOsc ψ hψ (compactSupport ψ) (-h/a)))
      (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_Λ_shiftOsc ψ hψ (compactSupport ψ)).comp hscale).const_mul ‖v‖
  have hzero : Tendsto (fun h : ℝ => T.U h A) (𝓝 0) (𝓝 A) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
      (T.norm_translate_weakAverage_sub_le ψ hψ v a b ha) hosc
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hdiff : Tendsto (fun t : ℝ => t-s) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self] using
      (show Continuous (fun t : ℝ => t-s) from continuous_id.sub continuous_const).tendsto s
  change Tendsto (fun h : ℝ => T.U h A) (𝓝 s) (𝓝 (T.U s A))
  simpa [Function.comp_def, ← T.add, add_comm s] using
    ((T.U s).continuous.tendsto A).comp (hzero.comp hdiff)

/-- Nonconstant affine coefficients of a vector orthogonal to the continuous vectors
cancel against every continuous compactly supported test. -/
theorem Rep.cancel_linear (T : Rep H) [CompleteSpace H] {v : H}
    (hv : ∀ w : H, Continuous (fun s : ℝ => T.U s w) → inner ℝ v w = 0)
    (w : H) (ψ : LocalIntegral.LocalFun) (hψ : Continuous (ψ : ℝ → ℝ))
    (a b : ℝ) (ha : a ≠ 0) :
    LocalIntegral.Λ (T.weightedCoeff ψ v w (fun t => a*t+b)) = 0 := by
  let A := T.weakAverage ψ v (fun t => a*t+b)
  have hA : Continuous (fun s : ℝ => T.U s A) :=
    T.continuous_orbit_weakAverage_affine ψ hψ v a b ha
  have horth (s : ℝ) : inner ℝ (T.U s v) A = 0 := by
    rw [T.inner_U_left]
    apply hv
    simpa only [Function.comp_def, id_eq, T.add] using hA.comp (continuous_id.add_const (-s))
  have htest : T.weightedCoeff ψ v A (fun t => a*t+b) = 0 := LocalIntegral.ext fun t => by
    change ψ t * inner ℝ (T.U (a*t+b) v) A = 0
    rw [horth, mul_zero]
  have hAA : inner ℝ A A = 0 := (T.inner_weakAverage ψ v A _).trans (by rw [htest, map_zero])
  have hz : A = 0 := inner_self_eq_zero.mp hAA
  calc
    Λ (T.weightedCoeff ψ v w (fun t => a*t+b)) = inner ℝ A w := (T.inner_weakAverage ψ v w _).symm
    _ = 0 := by rw [hz, inner_zero_left]

/-- For `v = vₛ + v꜀` with `vₛ` singular and `v꜀` continuous, the affine local
integral is the ordinary Lebesgue integral of the continuous part alone. -/
theorem Rep.linear_eq_integral_continuousPart (T : Rep H) [CompleteSpace H] {v vs vc : H}
    (hdec : v = vs + vc)
    (hs : ∀ x : H, Continuous (fun s : ℝ => T.U s x) → inner ℝ vs x = 0)
    (hc : Continuous (fun s : ℝ => T.U s vc))
    (w : H) (ψ : LocalFun) (hψ : Continuous (ψ : ℝ → ℝ)) (a b : ℝ) (ha : a ≠ 0) :
    Λ (T.weightedCoeff ψ v w (fun t => a*t+b)) =
      ∫ t : ℝ, ψ t * inner ℝ (T.U (a*t+b) vc) w := by
  let u := fun t : ℝ => a*t+b
  have hsplit : T.weightedCoeff ψ v w u = T.weightedCoeff ψ vs w u + T.weightedCoeff ψ vc w u := by
    ext t
    simp [hdec, inner_add_left, mul_add]
  have hu : Continuous u := (continuous_const.mul continuous_id).add_const b
  change Λ (T.weightedCoeff ψ v w u) = _
  rw [hsplit, map_add, T.cancel_linear hs w ψ hψ a b ha, zero_add]
  exact Λ_eq_integral_of_continuous _ (hψ.mul ((hc.comp hu).inner continuous_const))

end RadialAction
