import Submission.HN.OrbitPolynomialInterval
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Construction of local interval content

On bounded functions of bounded ordinary support, extend integration of compactly
supported continuous real tests by positive extension. Average its translates
under the discrete additive invariant mean and restrict the resulting content to
`[0,1]`. Only the real continuous tests are integrated against Lebesgue measure.
-/

namespace HN.Orbit

open HN.Regularize BoundedFunctions
open Set MeasureTheory
open Function (Injective)
open CompactlySupported CompactlySupportedContinuousMap

noncomputable section

private def localFunctions (E : Subfield ℝ) : Submodule ℝ (BoundedFunctions E) where
  carrier := {f | ∃ R : ℝ, ∀ t : E, R < |(t : ℝ)| → f.1 t = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨R, hR⟩ ⟨S, hS⟩
    refine ⟨max R S, fun t ht => ?_⟩
    change f.1 t + g.1 t = 0
    rw [hR t ((le_max_left _ _).trans_lt ht), hS t ((le_max_right _ _).trans_lt ht), add_zero]
  smul_mem' c := by
    rintro f ⟨R, hR⟩
    refine ⟨R, fun t ht => ?_⟩
    change c * f.1 t = 0
    rw [hR t ht, mul_zero]

private abbrev LocalFunctions (E : Subfield ℝ) := ↥(localFunctions E)

variable {E : Subfield ℝ}

private theorem local_ext {f g : LocalFunctions E} (h : ∀ t, f.1.1 t = g.1.1 t) : f = g :=
  Subtype.ext (BoundedFunctions.ext h)

private def localShift (s : E) : LocalFunctions E →ₗ[ℝ] LocalFunctions E where
  toFun f := ⟨precomp (· + s) f.1, by
    obtain ⟨R, hR⟩ := f.2
    refine ⟨R + |(s : ℝ)|, fun t ht => hR (t + s) ?_⟩
    have h : |(t : ℝ)| ≤ |((t + s : E) : ℝ)| + |(s : ℝ)| := by
      simpa only [Subfield.coe_add, add_neg_cancel_right, abs_neg] using
        abs_add_le ((t : ℝ) + (s : ℝ)) (-(s : ℝ))
    linarith⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem localShift_apply (s : E) (f : LocalFunctions E) (t : E) :
    (localShift s f).1.1 t = f.1.1 (t + s) := rfl

private def cut (E : Subfield ℝ) (a b : ℝ) : BoundedFunctions E →ₗ[ℝ] LocalFunctions E := by
  classical
  let F (f : BoundedFunctions E) : LocalFunctions E :=
    ⟨⟨fun t => if (t : ℝ) ∈ Icc a b then f.1 t else 0, by
      obtain ⟨B, hB⟩ := f.2
      refine ⟨B, fun t => ?_⟩
      change |(if (t : ℝ) ∈ Icc a b then f.1 t else 0)| ≤ B
      split_ifs
      · exact hB t
      · simpa only [abs_zero] using (abs_nonneg _).trans (hB t)⟩,
      ⟨|a| + |b|, fun t ht => if_neg (fun ⟨ha, hb⟩ => not_lt_of_ge (abs_le.mpr
        ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩) ht)⟩⟩
  exact
    { toFun := F
      map_add' f g := local_ext fun t => by
        change (if (t : ℝ) ∈ Icc a b then f.1 t + g.1 t else 0) =
          (if (t : ℝ) ∈ Icc a b then f.1 t else 0) + (if (t : ℝ) ∈ Icc a b then g.1 t else 0)
        split_ifs <;> simp
      map_smul' c f := local_ext fun t => by
        change (if (t : ℝ) ∈ Icc a b then c * f.1 t else 0) =
          c * (if (t : ℝ) ∈ Icc a b then f.1 t else 0)
        split_ifs <;> simp }

private theorem cut_apply (a b : ℝ) (f : BoundedFunctions E) (t : E) :
    (cut E a b f).1.1 t = (if (t : ℝ) ∈ Icc a b then f.1 t else 0) := rfl

private def testRestrict (E : Subfield ℝ) : C_c(ℝ, ℝ) →ₗ[ℝ] LocalFunctions E where
  toFun f :=
    ⟨ofBound (fun t : E => f (t : ℝ)) ‖f.toBoundedContinuousFunction‖ (fun t =>
      f.toBoundedContinuousFunction.norm_coe_le_norm (t : ℝ)), by
      obtain ⟨a, ha⟩ := f.hasCompactSupport.bddBelow
      obtain ⟨b, hb⟩ := f.hasCompactSupport.bddAbove
      refine ⟨|a| + |b|, fun t ht => ?_⟩
      change f (t : ℝ) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      have h₁ := ha hs
      have h₂ := hb hs
      exact not_lt_of_ge (abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg b],
        by linarith [le_abs_self b, abs_nonneg a]⟩) ht⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem testRestrict_apply (f : C_c(ℝ, ℝ)) (t : E) :
    (testRestrict E f).1.1 t = f (t : ℝ) := rfl

private theorem dense_subfield : DenseRange ((↑) : E → ℝ) := by
  apply (Rat.denseRange_cast (𝕜 := ℝ)).mono
  rintro _ ⟨q, rfl⟩
  exact ⟨(q : E), map_ratCast E.subtype q⟩

private theorem exists_majorant (f : LocalFunctions E) :
    ∃ b : C_c(ℝ, ℝ), ∀ t : E, |f.1.1 t| ≤ b (t : ℝ) := by
  obtain ⟨R, hR⟩ := f.2
  obtain ⟨B, hB⟩ := f.1.2
  have hB₀ := (abs_nonneg _).trans (hB 0)
  obtain ⟨b, hbK, hb, -, hb01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_Icc (α := ℝ) (a := -R) (b := R)) isOpen_univ (subset_univ _)
  refine ⟨B • ⟨b, hb⟩, fun t => ?_⟩
  change |f.1.1 t| ≤ B * b (t : ℝ)
  by_cases ht : (t : ℝ) ∈ Icc (-R) R
  · have h : b (t : ℝ) = 1 := hbK ht
    rw [h, mul_one]
    exact hB t
  · have h : R < |(t : ℝ)| := lt_of_not_ge fun h => ht (abs_le.mp h)
    rw [hR t h, abs_zero]
    exact mul_nonneg hB₀ (hb01 _).1

private structure LocalContent (E : Subfield ℝ) where
  integral : LocalFunctions E →ₗ[ℝ] ℝ
  nonneg : ∀ f, (∀ t, 0 ≤ f.1.1 t) → 0 ≤ integral f
  onTest : ∀ b : C_c(ℝ, ℝ), integral (testRestrict E b) = ∫ x, b x
  invariant : ∀ (s : E) f, integral (localShift s f) = integral f

private theorem local_mono (I : LocalContent E) {f g : LocalFunctions E}
    (h : ∀ t, f.1.1 t ≤ g.1.1 t) : I.integral f ≤ I.integral g := by
  have hn := I.nonneg (g - f) (fun t => sub_nonneg.mpr (h t))
  exact sub_nonneg.mp ((I.integral.map_sub g f) ▸ hn)

private theorem exists_localContent (E : Subfield ℝ) : Nonempty (LocalContent E) := by
  let P : PointedCone ℝ (LocalFunctions E) :=
    { carrier := {f | ∀ t, 0 ≤ f.1.1 t}
      zero_mem' := fun _ => le_rfl
      add_mem' := fun hf hg t => add_nonneg (hf t) (hg t)
      smul_mem' := fun ⟨_, hr⟩ _ hf t => mul_nonneg hr (hf t) }
  have hd : DenseRange ((↑) : E → ℝ) := dense_subfield
  have hj : Injective (testRestrict E) := by
    intro b c hbc
    apply DFunLike.ext
    intro x
    exact hd.induction_on x (isClosed_eq b.continuous c.continuous) fun t =>
      congrArg (fun f : LocalFunctions E => f.1.1 t) hbc
  have hp (b : C_c(ℝ, ℝ)) (hb : testRestrict E b ∈ P) :
      0 ≤ (integralPositiveLinearMap (volume : Measure ℝ)).toLinearMap b := by
    change 0 ≤ ∫ x, b x
    exact integral_nonneg (fun x => hd.induction_on x
      (isClosed_le continuous_const b.continuous) hb)
  have hcof (f : LocalFunctions E) : ∃ b, testRestrict E b + f ∈ P := by
    obtain ⟨b, hb⟩ := exists_majorant f
    exact ⟨b, fun t => by
      change 0 ≤ b (t : ℝ) + f.1.1 t
      linarith [hb t, neg_abs_le (f.1.1 t)]⟩
  obtain ⟨I₀, hI₀, hI₀pos⟩ := exists_positive_extension (D := C_c(ℝ, ℝ)) (E := LocalFunctions E) P (testRestrict E) hj
    (integralPositiveLinearMap (volume : Measure ℝ)).toLinearMap hp hcof
  let S (s : E) : C_c(ℝ, ℝ) →ₗ[ℝ] C_c(ℝ, ℝ) :=
    compLinearMap (Homeomorph.addRight (s : ℝ)).toCocompactMap
  have hshift (s : E) (b : C_c(ℝ, ℝ)) :
      localShift s (testRestrict E b) = testRestrict E (S s b) := rfl
  have hI₀shift (s : E) (b : C_c(ℝ, ℝ)) :
      I₀ (localShift s (testRestrict E b)) = ∫ x, b x := by
    rw [hshift, hI₀]
    exact integral_add_right_eq_self b (s : ℝ)
  have hbdd (f : LocalFunctions E) : ∃ B : ℝ, ∀ s : E, |I₀ (localShift s f)| ≤ B := by
    obtain ⟨b, hb⟩ := exists_majorant f
    refine ⟨∫ x, b x, fun s => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hn := hI₀pos (localShift s (testRestrict E b) + localShift s f) (by
        intro t
        change 0 ≤ b (↑(t + s) : ℝ) + f.1.1 (t + s)
        linarith [hb (t + s), neg_abs_le (f.1.1 (t + s))])
      rw [map_add, hI₀shift] at hn
      linarith
    · have hn := hI₀pos (localShift s (testRestrict E b) - localShift s f) (by
        intro t
        change 0 ≤ b (↑(t + s) : ℝ) - f.1.1 (t + s)
        exact sub_nonneg.mpr ((le_abs_self _).trans (hb (t + s))))
      calc
        I₀ (localShift s f) ≤ I₀ (localShift s (testRestrict E b)) :=
          sub_nonneg.mp ((I₀.map_sub (localShift s (testRestrict E b)) (localShift s f)) ▸ hn)
        _ = _ := hI₀shift s b
  let F : LocalFunctions E →ₗ[ℝ] BoundedFunctions (Multiplicative E) :=
    { toFun := fun f => ⟨fun s => I₀ (localShift s.toAdd f), by
        obtain ⟨B, hB⟩ := hbdd f
        exact ⟨B, fun s => hB s.toAdd⟩⟩
      map_add' f g := BoundedFunctions.ext fun s => by
        change I₀ (localShift (Multiplicative.toAdd s) (f + g)) = _
        rw [map_add, map_add]; rfl
      map_smul' c f := BoundedFunctions.ext fun s => by
        change I₀ (localShift (Multiplicative.toAdd s) (c • f)) = _
        rw [map_smul, map_smul]; rfl }
  obtain ⟨M⟩ := RightMean.exists_of_commutative (Multiplicative E)
  refine ⟨⟨M.toLinearMap.comp F, fun f hf => M.nonneg (F f) fun s => ?_, ?_, ?_⟩⟩
  · exact hI₀pos _ (fun t => hf (t + s.toAdd))
  · intro b
    change M.toLinearMap (F (testRestrict E b)) = _
    rw [show F (testRestrict E b) = const (∫ x, b x) from
      BoundedFunctions.ext fun s => hI₀shift s.toAdd b, M.map_const]
  · intro s f
    change M.toLinearMap (F (localShift s f)) = M.toLinearMap (F f)
    rw [show F (localShift s f) = precomp (· * Multiplicative.ofAdd s) (F f) from ?_, M.invariant]
    apply BoundedFunctions.ext
    intro g
    change I₀ (localShift g.toAdd (localShift s f)) = I₀ (localShift (g.toAdd + s) f)
    congr 1
    apply local_ext
    intro t
    simp only [localShift_apply, add_assoc]

private theorem integral_indicator_one (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ x, S.indicator (fun _ => (1 : ℝ)) x) = volume.real S := by
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

private theorem integrable_indicator_one {S : Set ℝ} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) : Integrable (S.indicator (fun _ => (1 : ℝ))) := by
  apply (integrable_indicator_iff hS).2
  exact integrableOn_const hfin

/-- Continuous lower and upper cutoffs give exact interval lengths (including singletons). -/
private theorem content_Icc (I : LocalContent E) {a b : ℝ} (hab : a ≤ b) :
    I.integral (cut E a b (const 1)) = b - a := by
  apply le_antisymm <;> apply le_of_forall_pos_le_add
  · intro ε hε
    let δ := ε / 2
    have hδ : 0 < δ := by positivity
    obtain ⟨g, hgK, hg, hgV, hg01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_Icc (a := a) (b := b)) (isOpen_Ioo (a := a - δ) (b := b + δ)) (fun _ hx => by
        exact ⟨lt_of_lt_of_le (by linarith) hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩)
    let c : C_c(ℝ, ℝ) := ⟨g, hg⟩
    have h₁ : I.integral (cut E a b (const 1)) ≤ ∫ x, c x := by
      rw [← I.onTest c]
      apply local_mono I
      intro t
      rw [cut_apply, testRestrict_apply, const_apply]
      split_ifs with ht
      · exact (hgK ht).ge
      · exact (hg01 _).1
    let S := Ioo (a - δ) (b + δ)
    have h₂ : (∫ x, c x) ≤ ∫ x, S.indicator (fun _ => (1 : ℝ)) x := by
      apply integral_mono (c.continuous.integrable_of_hasCompactSupport c.hasCompactSupport)
      · exact integrable_indicator_one measurableSet_Ioo (by simp [S, Real.volume_Ioo])
      · intro x
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]; exact (hg01 _).2
        · rw [indicator_of_notMem hx]
          exact (image_eq_zero_of_notMem_tsupport (fun hh => hx (hgV hh)) : g x = 0).le
    rw [integral_indicator_one _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith : a - δ ≤ b + δ)] at h₂
    have h₃ := h₁.trans h₂
    dsimp [δ] at h₃
    linarith
  · intro ε hε
    let δ := ε / 2
    have hδ : 0 < δ := by positivity
    obtain ⟨g, hgK, hg, hgV, hg01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_Icc (a := a + δ) (b := b - δ)) (isOpen_Ioo (a := a) (b := b)) (fun _ hx => by
        exact ⟨lt_of_lt_of_le (by linarith) hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩)
    let c : C_c(ℝ, ℝ) := ⟨g, hg⟩
    have h₁ : (∫ x, c x) ≤ I.integral (cut E a b (const 1)) := by
      rw [← I.onTest c]
      apply local_mono I
      intro t
      rw [cut_apply, testRestrict_apply, const_apply]
      split_ifs with ht
      · exact (hg01 _).2
      · exact (image_eq_zero_of_notMem_tsupport (fun hh =>
          ht ⟨(hgV hh).1.le, (hgV hh).2.le⟩) : g (t : ℝ) = 0).le
    have h₂ : (∫ x, (Icc (a + δ) (b - δ)).indicator (fun _ => (1 : ℝ)) x) ≤ ∫ x, c x := by
      apply integral_mono
      · exact integrable_indicator_one measurableSet_Icc (by simp [Real.volume_Icc])
      · exact c.continuous.integrable_of_hasCompactSupport c.hasCompactSupport
      · intro x
        by_cases hx : x ∈ Icc (a + δ) (b - δ)
        · rw [indicator_of_mem hx]; exact (hgK hx).symm.le
        · rw [indicator_of_notMem hx]; exact (hg01 _).1
    rw [integral_indicator_one _ measurableSet_Icc, Real.volume_real_Icc] at h₂
    have h₃ := (le_max_left ((b - δ) - (a + δ)) 0).trans (h₂.trans h₁)
    dsimp [δ] at h₃
    linarith

private theorem interval_diff_mem {a b c d x : ℝ} (hx : x ∈ Icc c d) (hy : x ∉ Icc a b) :
    x ∈ Icc (min a c) (max a c) ∨ x ∈ Icc (min b d) (max b d) := by
  by_cases h : a ≤ x
  · have hb : b < x := lt_of_not_ge fun h' => hy ⟨h, h'⟩
    exact Or.inr ⟨(min_le_left _ _).trans hb.le, hx.2.trans (le_max_right _ _)⟩
  · exact Or.inl ⟨(min_le_right _ _).trans hx.1, (le_of_not_ge h).trans (le_max_left _ _)⟩

private theorem boundary_bound (a b c d x u B : ℝ) (hB : |u| ≤ B) :
    |(if x ∈ Icc c d then u else 0) - (if x ∈ Icc a b then u else 0)| ≤
      B * ((if x ∈ Icc (min a c) (max a c) then 1 else 0) +
        (if x ∈ Icc (min b d) (max b d) then 1 else 0)) := by
  have hB₀ := (abs_nonneg _).trans hB
  have h₀ : 0 ≤ B * ((if x ∈ Icc (min a c) (max a c) then (1 : ℝ) else 0) +
        (if x ∈ Icc (min b d) (max b d) then 1 else 0)) := by split_ifs <;> positivity
  have h₁ (h : x ∈ Icc (min a c) (max a c) ∨ x ∈ Icc (min b d) (max b d)) :
      B ≤ B * ((if x ∈ Icc (min a c) (max a c) then (1 : ℝ) else 0) +
        (if x ∈ Icc (min b d) (max b d) then 1 else 0)) := by
    split_ifs at * <;> simp_all
    linarith
  by_cases hc : x ∈ Icc c d <;> by_cases ha : x ∈ Icc a b
  · simpa [hc, ha] using h₀
  · simpa [hc, ha] using hB.trans (h₁ (interval_diff_mem hc ha))
  · have h := interval_diff_mem ha hc
    rw [min_comm c a, max_comm c a, min_comm d b, max_comm d b] at h
    simpa [hc, ha] using hB.trans (h₁ h)
  · simpa [hc, ha] using h₀

/-- Every real subfield has a positive normalized interval average. The construction
uses positive extension followed by the discrete invariant mean of the additive group. -/
theorem IntervalAverage.exists_of_subfield (E : Subfield ℝ) : Nonempty (IntervalAverage E) := by
  obtain ⟨I⟩ := exists_localContent E
  refine ⟨⟨I.integral.comp (cut E 0 1), ?_, ?_, ?_⟩⟩
  · intro f hf
    apply I.nonneg
    intro t
    rw [cut_apply]
    split_ifs with ht
    · exact hf t (by exact_mod_cast ht)
    · rfl
  · change I.integral (cut E 0 1 (const 1)) = 1
    rw [content_Icc I zero_le_one, sub_zero]
  · intro s f B hB
    change |I.integral (cut E 0 1 (precomp (· + s) f)) - I.integral (cut E 0 1 f)| ≤ _
    have hshift : localShift (-s) (cut E 0 1 (precomp (· + s) f)) =
        cut E (s : ℝ) (1 + (s : ℝ)) f := by
      apply local_ext
      intro t
      rw [localShift_apply, cut_apply, cut_apply, precomp_apply, neg_add_cancel_right]
      have h : (↑(t + -s) : ℝ) ∈ Icc (0 : ℝ) 1 ↔ (t : ℝ) ∈ Icc (s : ℝ) (1 + (s : ℝ)) := by
        simp only [Subfield.coe_add, Subfield.coe_neg, mem_Icc]
        constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [if_congr h rfl rfl]
    rw [← I.invariant (-s) (cut E 0 1 (precomp (· + s) f)), hshift, ← map_sub]
    let b := B • (cut E (min 0 (s : ℝ)) (max 0 (s : ℝ)) (const 1) +
      cut E (min 1 (1 + (s : ℝ))) (max 1 (1 + (s : ℝ))) (const 1))
    let g := cut E (s : ℝ) (1 + (s : ℝ)) f - cut E 0 1 f
    have hpt (t : E) : |g.1.1 t| ≤ b.1.1 t := by
      change |(cut E _ _ f).1.1 t - (cut E 0 1 f).1.1 t| ≤
        B * ((cut E _ _ (const 1)).1.1 t + (cut E _ _ (const 1)).1.1 t)
      simp only [cut_apply, const_apply]
      exact boundary_bound 0 1 (s : ℝ) (1 + (s : ℝ)) (t : ℝ) (f.1 t) B (hB t)
    have hIb : I.integral b = 2 * |(s : ℝ)| * B := by
      dsimp [b]
      rw [map_smul, map_add, content_Icc I (min_le_max), content_Icc I (min_le_max),
        max_sub_min_eq_abs, max_sub_min_eq_abs, sub_zero, add_sub_cancel_left, smul_eq_mul]
      ring
    change |I.integral g| ≤ _
    rw [← hIb]
    refine abs_le.mpr ⟨?_, local_mono I (fun t => (le_abs_self _).trans (hpt t))⟩
    rw [← map_neg]
    exact local_mono I fun t => (neg_le_neg (hpt t)).trans (neg_abs_le _)

/-- A choice of interval average available uniformly for every subfield of `ℝ`. -/
def IntervalAverage.ofSubfield (E : Subfield ℝ) : IntervalAverage E :=
  Classical.choice (IntervalAverage.exists_of_subfield E)

end
end HN.Orbit
