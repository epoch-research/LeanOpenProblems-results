import Submission.HN.OpenNormalizeAngular
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transverse pivot opening for a measurable minimum menu

A local a.e. lower count on exact rigid copies is enough. Moving a pivot and turning
both the chart and the prospective exact unit guards gives a two-angle map. Its derivative
at the chosen guards is invertible. Density at the guards then bounds the missing area in
the angle square, uniformly for all small pivot shifts.
-/

namespace HN.OpenNormalize

open Set Filter Metric Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The chart displacement and guard direction are linearly independent over `ℝ`. -/
def Transverse (z u : ℂ) : Prop := z.re * u.im - z.im * u.re ≠ 0

private theorem scalar_of_not_transverse {z u : ℂ} (hz : z ≠ 0) (hn : ¬ Transverse z u) :
    ∃ a : ℝ, u = a • z := by
  have he : z.re * u.im = z.im * u.re := sub_eq_zero.mp (not_not.mp hn)
  by_cases hr : z.re = 0
  · have hi : z.im ≠ 0 := fun hi => hz (Complex.ext (by simpa using hr) (by simpa using hi))
    have hu : u.re = 0 := by
      rw [hr, zero_mul, eq_comm, mul_eq_zero] at he
      exact he.resolve_left hi
    refine ⟨u.im / z.im, Complex.ext ?_ ?_⟩
    · simp [hr, hu]
    · simp [div_mul_cancel₀ _ hi]
  · refine ⟨u.re / z.re, Complex.ext ?_ ?_⟩
    · simp [div_mul_cancel₀ _ hr]
    · simp only [Complex.smul_im, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hr]
      simpa [mul_comm] using he

/-- For a nonzero displacement, parallel unit angles form a null set. -/
theorem ae_transverse {z : ℂ} (hz : z ≠ 0) :
    ∀ᵐ θ ∂(volume : Measure ℝ), Transverse z (turn θ 1) := by
  classical
  let w : ℂ := ‖z‖⁻¹ • z
  have hc : ({w, -w} : Set ℂ).Countable := (countable_singleton (-w)).insert w
  apply ae_iff.mpr
  apply measure_mono_null (t := circleMap 0 1 ⁻¹' ({w, -w} : Set ℂ)) _
    ((hc.preimage_circleMap 0 one_ne_zero).measure_zero _)
  intro θ hθ
  obtain ⟨a, ha⟩ := scalar_of_not_transverse hz hθ
  have hn : |a| * ‖z‖ = 1 := by
    calc
      |a| * ‖z‖ = ‖a • z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖turn θ 1‖ := congrArg norm ha.symm
      _ = 1 := by simp
  have habs : |a| = ‖z‖⁻¹ := by
    rw [← one_div, eq_div_iff (norm_ne_zero_iff.mpr hz)]
    exact hn
  change circleMap 0 1 θ ∈ ({w, -w} : Set ℂ)
  rw [← turn_one_eq_circleMap, ha]
  rcases (abs_eq (inv_nonneg.mpr (norm_nonneg z))).mp habs with h | h
  · rw [h]
    exact mem_insert _ _
  · rw [h, neg_smul]
    exact mem_insert_of_mem _ (mem_singleton _)

theorem Guarded.exists_transverse {D : Set ℂ} {x z : ℂ} (h : Guarded D x) (hz : z ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ Transverse z u ∧ x + u ∈ D := by
  by_contra! hn
  apply h
  filter_upwards [ae_transverse hz] with θ hθ
  exact hn (turn θ 1) (by simp) hθ

/-- Rigid site with displacement `z` from the moving pivot `q+h`. -/
def pivotPoint (q z h : ℂ) (θ : ℝ) : ℂ := q + h + turn θ z

private def anglePair (z u : ℂ) (p : ℝ × ℝ) : ℂ := turn p.1 z + turn p.2 u

/-- The second angle is an exact rotation of the nominal unit step, not a relaxed edge. -/
def guardPoint (q h z u : ℂ) (p : ℝ × ℝ) : ℂ := q + h + anglePair z u p

theorem guardPoint_eq (q h z u : ℂ) (p : ℝ × ℝ) :
    guardPoint q h z u p = pivotPoint q z h p.1 + turn p.2 u := by
  simp [guardPoint, pivotPoint, anglePair, add_assoc]

private def angleDer (z : ℂ) : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (z * Complex.I)

private theorem strict_turn (z : ℂ) : HasStrictFDerivAt (fun a : ℝ => turn a z) (angleDer z) 0 := by
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hL : (⇑L) = fun a : ℝ => (a : ℂ) * Complex.I := by
    funext a
    exact mul_comm _ _
  have hI : HasStrictFDerivAt (fun a : ℝ => (a : ℂ) * Complex.I) L 0 :=
    hL ▸ L.hasStrictFDerivAt
  have hf : (fun a : ℝ => turn a z) = z • (fun a : ℝ => Complex.exp ((a : ℂ) * Complex.I)) := by
    funext a
    exact mul_comm _ _
  have hd : angleDer z = z • Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • L := by
    apply ContinuousLinearMap.ext
    intro a
    change (a : ℂ) * (z * Complex.I) =
      z * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (Complex.I * (a : ℂ)))
    simp [mul_comm, mul_left_comm]
  rw [hf, hd]
  exact hI.cexp.const_smul z

private def guardLinear (z u : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (angleDer z).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  (angleDer u).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem strict_anglePair (z u : ℂ) :
    HasStrictFDerivAt (anglePair z u) (guardLinear z u) (0 : ℝ × ℝ) :=
  ((strict_turn z).comp (0 : ℝ × ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt).add
    ((strict_turn u).comp (0 : ℝ × ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt)

private theorem guardLinear_injective {z u : ℂ} (ht : Transverse z u) :
    Function.Injective (guardLinear z u) := by
  have hker (p : ℝ × ℝ) (hp : guardLinear z u p = 0) : p = 0 := by
    change p.1 • (z * Complex.I) + p.2 • (u * Complex.I) = 0 at hp
    have hR := congrArg Complex.re hp
    have hI := congrArg Complex.im hp
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.mul_I_re, Complex.mul_I_im, Complex.zero_re, Complex.zero_im] at hR hI
    have h₁ : p.1 * (z.re * u.im - z.im * u.re) = 0 := by
      linear_combination u.re * hR + u.im * hI
    have h₂ : p.2 * (z.re * u.im - z.im * u.re) = 0 := by
      linear_combination -z.re * hR - z.im * hI
    exact Prod.ext ((mul_eq_zero.mp h₁).resolve_right ht) ((mul_eq_zero.mp h₂).resolve_right ht)
  intro p p' he
  exact sub_eq_zero.mp (hker (p - p') (by rw [map_sub, he, sub_self]))

private theorem volume_realProd_image (T : Set ℂ) :
    volume (Complex.measurableEquivRealProd '' T) = volume T := by
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding, preimage_image_eq _
    Complex.measurableEquivRealProd.injective]

/-- Uniform lower area expansion of the two-angle map on a fixed neighborhood. -/
theorem guard_area_lower {z u : ℂ} (ht : Transverse z u) :
    ∃ m : ℝ≥0, 0 < m ∧ ∃ s > 0, ∀ q h : ℂ, ∀ T ⊆ ball (0 : ℝ × ℝ) s,
      (m : ℝ≥0∞) * volume T ≤ volume (guardPoint q h z u '' T) := by
  let E := Complex.equivRealProdCLM
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := E.toContinuousLinearMap.comp (guardLinear z u)
  have hinj : Function.Injective A := E.injective.comp (guardLinear_injective ht)
  have hdet : A.det ≠ 0 := fun h =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hinj)
  have hpos : 0 < |A.det| := abs_pos.mpr hdet
  let m : ℝ≥0 := Real.toNNReal (|A.det| / 2)
  have hm : 0 < m := Real.toNNReal_pos.mpr (by positivity)
  have hm' : (m : ℝ≥0∞) < ENNReal.ofReal |A.det| := by
    change ENNReal.ofReal (|A.det| / 2) < ENNReal.ofReal |A.det|
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  have hd := mul_le_addHaar_image_of_lt_det (volume : Measure (ℝ × ℝ)) A hm'
  obtain ⟨δ, hδ, hd0⟩ := (hd.and (self_mem_nhdsWithin (a := (0 : ℝ≥0)) (s := Ioi 0))).exists
  have ha : HasStrictFDerivAt (fun p => E (anglePair z u p)) A (0 : ℝ × ℝ) :=
    E.hasStrictFDerivAt.comp _ (strict_anglePair z u)
  obtain ⟨s, hs, happ⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hasStrictFDerivAt_iff_isLittleO.mp ha).def (show 0 < (δ : ℝ) from hd0))
  refine ⟨m, hm, s, hs, fun q h T hT => ?_⟩
  rw [← volume_realProd_image, image_image]
  apply hδ T _
  intro p hp p' hp'
  have heq (v : ℝ × ℝ) : Complex.measurableEquivRealProd (guardPoint q h z u v) =
      E (q + h) + E (anglePair z u v) := E.map_add _ _
  change ‖Complex.measurableEquivRealProd (guardPoint q h z u p) -
      Complex.measurableEquivRealProd (guardPoint q h z u p') - A (p - p')‖ ≤ _
  rw [heq, heq, add_sub_add_left_eq_sub]
  exact happ (p, p') (by rw [← ball_prod_same]; exact ⟨hT hp, hT hp'⟩)

private theorem guard_near {q z u : ℂ} : ∃ C > 0, ∃ s₀ > 0,
    ∀ s : ℝ, s < s₀ → ∀ h ∈ ball (0 : ℂ) s, ∀ p ∈ ball (0 : ℝ × ℝ) s,
      guardPoint q h z u p ∈ closedBall (q + z + u) (C * s) := by
  obtain ⟨K, V, hV, hlip⟩ := (strict_anglePair z u).exists_lipschitzOnWith
  obtain ⟨s₀, hs₀, hsub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨1 + (K : ℝ), by positivity, s₀, hs₀, ?_⟩
  intro s hs h hh p hp
  change dist (guardPoint q h z u p) (q + z + u) ≤ _
  have he : q + anglePair z u 0 = q + z + u := by simp [anglePair, add_assoc]
  rw [← he]
  have hp' : p ∈ V := hsub (ball_subset_ball hs.le hp)
  have h0 : (0 : ℝ × ℝ) ∈ V := hsub (mem_ball_self hs₀)
  have hdist : dist (anglePair z u p) (anglePair z u 0) ≤ (K : ℝ) * s :=
    (hlip.dist_le_mul p hp' 0 h0).trans (by gcongr; exact le_of_lt hp)
  calc
    _ ≤ dist (guardPoint q h z u p) (q + anglePair z u p) +
        dist (q + anglePair z u p) (q + anglePair z u 0) := dist_triangle _ _ _
    _ ≤ s + (K : ℝ) * s := by
      rw [guardPoint, dist_add_right, dist_add_left]
      have hh' : dist (q + h) q ≤ s := by
        simpa [dist_add_left] using
          (show dist (q + h) (q + 0) ≤ s by rw [dist_add_left]; exact (mem_ball.mp hh).le)
      exact add_le_add hh' hdist
    _ = _ := by ring

/-- The area of the missing guard parameters is `o(s²)`, uniformly in shifts `|h| < s`. -/
theorem transverse_defect {D : Set ℂ} {q z u : ℂ} (ht : Transverse z u)
    (hD : DensityAt D (q + z + u)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ h ∈ ball (0 : ℂ) s,
      volume (ball (0 : ℝ × ℝ) s \ (guardPoint q h z u) ⁻¹' D) ≤ ENNReal.ofReal (ε * s ^ 2) := by
  obtain ⟨m, hm, s₁, hs₁, hexpand⟩ := guard_area_lower ht
  obtain ⟨C, hC, s₂, hs₂, hnear⟩ := guard_near (q := q) (z := z) (u := u)
  let η : ℝ := (m : ℝ) * ε / C ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs₁),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs₂), (tendsto_mul_scale hC).eventually (hD η hη)]
    with s hs hs' hD h hh
  let T := ball (0 : ℝ × ℝ) s \ (guardPoint q h z u) ⁻¹' D
  have hsub : guardPoint q h z u '' T ⊆ closedBall (q + z + u) (C * s) \ D := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hnear s hs' h hh p hp.1, hp.2⟩
  have hlt := ((hexpand q h T (sdiff_subset.trans (ball_subset_ball (le_of_lt hs)))).trans
    (measure_mono hsub)).trans_lt hD
  have he : η * (C * s) ^ 2 = (m : ℝ) * (ε * s ^ 2) := by
    dsimp [η]
    field_simp
  rw [he, ENNReal.ofReal_mul m.coe_nonneg, ENNReal.ofReal_coe_nnreal] at hlt
  exact le_of_lt (lt_of_not_ge fun hbad => (not_le_of_gt hlt) (by gcongr))

/-- The realized menu of a marked finite chart in a moving pivot placement. -/
noncomputable def hitMenu {I : Type*} (A : Finset I) (D : Set ℂ) (q : ℂ) (z : I → ℂ)
    (h : ℂ) (θ : ℝ) : Finset I := by
  classical
  exact A.filter (fun a => pivotPoint q (z a) h θ ∈ D)

@[simp] theorem mem_hitMenu {I : Type*} {A : Finset I} {D : Set ℂ} {q : ℂ} {z : I → ℂ}
    {h : ℂ} {θ : ℝ} {a : I} : a ∈ hitMenu A D q z h θ ↔ a ∈ A ∧ pivotPoint q (z a) h θ ∈ D := by
  classical
  simp [hitMenu]

/-- The angle event in the pivot lemma is Borel whenever the phase is Borel. -/
theorem measurableSet_pivot_menu {I : Type*} [DecidableEq I] {D : Set ℂ} (hD : MeasurableSet D)
    (A J : Finset I) (q : ℂ) (z : I → ℂ) (h : ℂ) (s : ℝ) :
    MeasurableSet {θ : ℝ | θ ∈ ball 0 s ∧ hitMenu A D q z h θ = J} := by
  classical
  let S : Finset I := A ∪ J
  let H (a : I) : Set ℝ := {θ | a ∈ hitMenu A D q z h θ}
  let T (a : I) : Set ℝ := if a ∈ J then H a else (H a)ᶜ
  have hH (a : I) : MeasurableSet (H a) := by
    by_cases ha : a ∈ A
    · have hm : Measurable (pivotPoint q (z a) h) := by fun_prop [pivotPoint, turn]
      simpa [H, ha, preimage] using hD.preimage hm
    · simp [H, ha]
  have hT (a : I) : MeasurableSet (T a) := by
    by_cases ha : a ∈ J <;> simp [T, ha, hH, (hH a).compl]
  have he : {θ : ℝ | hitMenu A D q z h θ = J} = ⋂ a : S, T a.1 := by
    ext θ
    constructor
    · intro hθ
      have hJ : hitMenu A D q z h θ = J := hθ
      refine mem_iInter.mpr fun a => ?_
      by_cases ha : a.1 ∈ J <;> simp only [T, ha, if_true, if_false, mem_compl_iff, H,
        mem_ofPred_eq, hJ, not_false_eq_true]
    · intro hθ
      change hitMenu A D q z h θ = J
      apply Finset.Subset.antisymm
      · intro a ha
        by_contra hJ
        have haS : a ∈ S := Finset.mem_union.mpr (Or.inl (mem_hitMenu.mp ha).1)
        have hθa := mem_iInter.mp hθ ⟨a, haS⟩
        simp only [T, hJ, if_false, mem_compl_iff, H, mem_ofPred_eq, ha, not_true_eq_false] at hθa
      · intro a ha
        have haS : a ∈ S := Finset.mem_union.mpr (Or.inr ha)
        have hθa := mem_iInter.mp hθ ⟨a, haS⟩
        simpa only [T, ha, if_true, H, mem_ofPred_eq] using hθa
  have hM : MeasurableSet {θ : ℝ | hitMenu A D q z h θ = J} := by
    rw [he]
    exact MeasurableSet.iInter fun a => hT a.1
  exact measurableSet_ball.inter hM

private theorem volume_angle_square (s : ℝ) (hs : 0 < s) :
    volume (ball (0 : ℝ × ℝ) s) = ENNReal.ofReal (4 * s ^ 2) := by
  change (volume.prod volume) (ball ((0 : ℝ), (0 : ℝ)) s) = _
  rw [← ball_prod_same, Measure.prod_prod, Real.volume_ball,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * s)]
  congr 1
  ring

/-- On every sufficiently small scale, almost every pivot shift admits a positive measure of
angles with the given menu. The lower count is needed only in the indicated motion window.
All exclusions use exact unit edges to the actual independent set `D`. -/
theorem pivot_menu_eventually {I : Type*} [DecidableEq I] {D : Set ℂ} (hind : UnitIndependent D)
    (A J : Finset I) (q : ℂ) (z u : I → ℂ)
    (hguard : ∀ a ∈ A \ J, ‖u a‖ = 1 ∧ Transverse (z a) (u a) ∧ DensityAt D (q + z a + u a))
    {r : ℝ} (hr : 0 < r)
    (hcount : ∀ᵐ h ∂volume, ∀ᵐ θ ∂(volume : Measure ℝ),
      h ∈ ball (0 : ℂ) r → θ ∈ ball (0 : ℝ) r → J.card ≤ (hitMenu A D q z h θ).card) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ h ∂volume, h ∈ ball (0 : ℂ) s →
      0 < volume {θ : ℝ | θ ∈ ball 0 s ∧ hitMenu A D q z h θ = J} := by
  let O := A \ J
  let ε : ℝ := 4 / ((O.card : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hdef : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ a ∈ O, ∀ h ∈ ball (0 : ℂ) s,
      volume (ball (0 : ℝ × ℝ) s \ (guardPoint q h (z a) (u a)) ⁻¹' D) ≤ ENNReal.ofReal (ε * s ^ 2) :=
    (eventually_all_finset O).2 fun a ha => transverse_defect (hguard a ha).2.1 (hguard a ha).2.2 hε
  filter_upwards [hdef, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s hdef hsr hs
  have hs0 : 0 < s := hs
  filter_upwards [hcount] with h hcount hh
  by_contra hzero
  have hbad : ∀ᵐ θ ∂(volume : Measure ℝ), ¬ (θ ∈ ball 0 s ∧ hitMenu A D q z h θ = J) :=
    ae_iff.mpr (by simpa only [not_not] using (nonpos_iff_eq_zero.mp (le_of_not_gt hzero)))
  have hQ : (O.card : ℝ≥0∞) * ENNReal.ofReal (ε * s ^ 2) < volume (ball (0 : ℝ × ℝ) s) := by
    rw [volume_angle_square s hs0]
    simpa [ε, div_mul_eq_mul_div] using card_mul_small (n := O.card) (show 0 < 4 * s ^ 2 by positivity)
  -- A union bound in the same square lets us even use a common second angle.
  obtain ⟨p, hp, htest, hguards⟩ := exists_good_of_small_defects (volume : Measure (ℝ × ℝ))
    (ball 0 s) O (fun a => (guardPoint q h (z a) (u a)) ⁻¹' D) (ENNReal.ofReal (ε * s ^ 2))
    (Measure.quasiMeasurePreserving_fst.ae (hcount.and hbad)) (fun a ha => hdef a ha h hh) hQ
  have hpθ : p.1 ∈ ball (0 : ℝ) s := by
    change p ∈ ball ((0 : ℝ), (0 : ℝ)) s at hp
    rw [← ball_prod_same] at hp
    exact hp.1
  have hle : J.card ≤ (hitMenu A D q z h p.1).card :=
    htest.1 (ball_subset_ball (le_of_lt hsr) hh) (ball_subset_ball (le_of_lt hsr) hpθ)
  have hJ : hitMenu A D q z h p.1 ⊆ J := by
    intro a ha
    obtain ⟨haA, haD⟩ := mem_hitMenu.mp ha
    by_contra haJ
    have haO : a ∈ O := Finset.mem_sdiff.mpr ⟨haA, haJ⟩
    have hag : guardPoint q h (z a) (u a) p ∈ D := hguards a haO
    apply hind haD hag
    rw [guardPoint_eq]
    simp [dist_eq_norm, show ∀ a b : ℂ, a - (a + b) = -b by intros; abel, (hguard a haO).1]
  exact htest.2 ⟨hpθ, Finset.eq_of_subset_of_card_le hJ hle⟩

/-- Measurable transverse pivot opening: the menu root has a conull ordinary ball in `D`. -/
theorem pivot_open {I : Type*} [DecidableEq I] {D : Set ℂ} (hind : UnitIndependent D)
    (A J : Finset I) (q : ℂ) (z u : I → ℂ) {a₀ : I} (ha₀ : a₀ ∈ J) (hz₀ : z a₀ = 0)
    (hguard : ∀ a ∈ A \ J, ‖u a‖ = 1 ∧ Transverse (z a) (u a) ∧ DensityAt D (q + z a + u a))
    {r : ℝ} (hr : 0 < r)
    (hcount : ∀ᵐ h ∂volume, ∀ᵐ θ ∂(volume : Measure ℝ),
      h ∈ ball (0 : ℂ) r → θ ∈ ball (0 : ℝ) r → J.card ≤ (hitMenu A D q z h θ).card) :
    ∃ s > 0, ∀ᵐ x ∂volume.restrict (ball q s), x ∈ D := by
  obtain ⟨s, hs, hpos⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
    (pivot_menu_eventually hind A J q z u hguard hr hcount)).exists
  refine ⟨s, hs, (ae_restrict_iff' measurableSet_ball).mpr ?_⟩
  have h : ∀ᵐ h ∂volume, h ∈ ball (0 : ℂ) s → q + h ∈ D := by
    filter_upwards [hpos] with h hpos hh
    have hn : {θ : ℝ | θ ∈ ball 0 s ∧ hitMenu A D q z h θ = J}.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty] at hpos
      exact (lt_irrefl _ (hpos hh))
    obtain ⟨θ, _, hθ⟩ := hn
    have hm : a₀ ∈ hitMenu A D q z h θ := hθ.symm ▸ ha₀
    simpa [pivotPoint, hz₀] using (mem_hitMenu.mp hm).2
  filter_upwards [ae_add_const volume h (-q)] with x hx hxq
  have hxq' : x + -q ∈ ball (0 : ℂ) s := by
    simpa [mem_ball, dist_eq_norm, sub_eq_add_neg] using hxq
  have he : q + (x + -q) = x := by abel
  simpa only [he] using hx hxq'

end

end HN.OpenNormalize
