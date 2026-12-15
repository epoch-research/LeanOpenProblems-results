import Submission.HN.OpenNormalizeDensity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Relative angular saturation

We use real angles with Lebesgue measure; all unit-step tests are periodic. Thus positive
measure of guards here is equivalent to positive angular measure on the unit circle.
-/

namespace HN.OpenNormalize

open Set Filter Metric Topology MeasureTheory
open scoped ENNReal

noncomputable section

/-- Rotation about zero through a real angle. -/
def turn (θ : ℝ) (z : ℂ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * z

@[simp] theorem turn_zero_angle (z : ℂ) : turn 0 z = z := by simp [turn]
@[simp] theorem turn_zero_point (θ : ℝ) : turn θ 0 = 0 := by simp [turn]
@[simp] theorem turn_norm (θ : ℝ) (z : ℂ) : ‖turn θ z‖ = ‖z‖ := by
  simp [turn, Complex.norm_exp]

theorem turn_add_angle (a b : ℝ) (z : ℂ) : turn (a + b) z = turn a (turn b z) := by
  simp only [turn, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

theorem turn_add (a : ℝ) (x y : ℂ) : turn a (x + y) = turn a x + turn a y := mul_add ..

theorem turn_sub (a : ℝ) (x y : ℂ) : turn a (x - y) = turn a x - turn a y := mul_sub ..

theorem turn_opposite (θ : ℝ) (z : ℂ) : turn (θ + Real.pi) z = - turn θ z := by
  rw [turn_add_angle]
  simp [turn, Complex.exp_pi_mul_I]

theorem turn_unit_surj {u : ℂ} (hu : ‖u‖ = 1) : ∃ θ : ℝ, turn θ 1 = u := by
  refine ⟨u.arg, ?_⟩
  simpa [turn, hu] using Complex.norm_mul_exp_arg_mul_I u

theorem turn_one_eq_circleMap (θ : ℝ) : turn θ 1 = circleMap 0 1 θ := by simp [turn, circleMap]

/-- Exact oriented rigid motions, parametrized by a translation and a real angle. -/
def move (g : ℂ × ℝ) (x : ℂ) : ℂ := g.1 + turn g.2 x

@[simp] theorem move_zero (x : ℂ) : move 0 x = x := by simp [move]

theorem continuous_move (x : ℂ) : Continuous (fun g => move g x) := by fun_prop [move, turn]

theorem move_unit (g : ℂ × ℝ) (x y : ℂ) (h : unitEdge x y) : unitEdge (move g x) (move g y) := by
  simpa [unitEdge, move, dist_add_left, dist_eq_norm, ← turn_sub] using h

/-- A positive-measure set of exact unit guards (there may also be exceptional guards). -/
def Guarded (B : Set ℂ) (x : ℂ) : Prop := ¬ ∀ᵐ θ ∂(volume : Measure ℝ), x + turn θ 1 ∉ B

theorem measurableSet_guarded {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet {x | Guarded B x} := by
  classical
  let Q : Set (ℂ × ℝ) := {p | p.1 + turn p.2 1 ∈ B}
  have hm : MeasurableSet Q := hB.preimage (by fun_prop [turn])
  have hp : Measurable (fun x : ℂ => volume (Prod.mk x ⁻¹' Q)) :=
    measurable_measure_prodMk_left hm
  convert (measurableSet_eq_fun hp measurable_const).compl using 1
  ext x
  simp only [mem_ofPred_eq, Guarded, ae_iff, not_not, mem_compl_iff]
  rfl

theorem guarded_mono {B D : Set ℂ} (h : B ⊆ D) {x : ℂ} : Guarded B x → Guarded D x :=
  fun hb hn => hb (hn.mono fun _ hne => fun hm => hne (h hm))

theorem ae_guarded_congr {B D : Set ℂ} (hB : MeasurableSet B) (hD : MeasurableSet D)
    (he : B =ᵐ[volume] D) : ∀ᵐ x ∂volume, Guarded B x ↔ Guarded D x := by
  have hQ : MeasurableSet {p : ℂ × ℝ | p.1 + turn p.2 1 ∈ B ↔ p.1 + turn p.2 1 ∈ D} := by
    have h : Measurable (fun p : ℂ × ℝ => p.1 + turn p.2 1) := by fun_prop [turn]
    have hb := hB.preimage h
    have hd := hD.preimage h
    convert (hb.inter hd).union (hb.compl.inter hd.compl) using 1
    ext p
    change (_ ↔ _) ↔ (_ ∧ _) ∨ (¬_ ∧ ¬_)
    tauto
  have h := (Measure.ae_ae_comm (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℝ)) hQ).mpr
    (ae_of_all _ fun θ => (ae_add_const volume he (turn θ 1)).mono fun x hx => Iff.of_eq hx)
  filter_upwards [h] with x hx
  exact not_congr ⟨fun hh => (hx.and hh).mono fun _ ht => fun hd => ht.2 (ht.1.mpr hd),
    fun hh => (hx.and hh).mono fun _ ht => fun hb => ht.2 (ht.1.mp hb)⟩

/-- A zero defect condition for ordered pairs of measurable color classes. -/
def NoAngularContact (B C : Set ℂ) : Prop :=
  ∀ᵐ θ ∂(volume : Measure ℝ), ∀ᵐ x ∂volume, ¬ (x ∈ B ∧ x + turn θ 1 ∈ C)

abbrev NoAngularEdges (B : Set ℂ) := NoAngularContact B B

theorem NoAngularContact.mono {B C B' C' : Set ℂ} (h : NoAngularContact B C)
    (hB : B' ⊆ B) (hC : C' ⊆ C) : NoAngularContact B' C' := by
  filter_upwards [h] with θ hθ
  filter_upwards [hθ] with x hx
  exact fun ⟨hb, hc⟩ => hx ⟨hB hb, hC hc⟩

theorem NoAngularContact.symm {B C : Set ℂ} (h : NoAngularContact B C) : NoAngularContact C B := by
  filter_upwards [ae_add_const (volume : Measure ℝ) h Real.pi] with θ hθ
  filter_upwards [ae_add_const volume hθ (turn θ 1)] with x hx
  simpa [turn_opposite, and_comm] using hx

theorem NoAngularEdges.congr {B D : Set ℂ} (h : NoAngularEdges B) (he : B =ᵐ[volume] D) :
    NoAngularEdges D := by
  filter_upwards [h] with θ hθ
  filter_upwards [hθ, he, ae_add_const volume he (turn θ 1)] with x hx h1 h2 hd
  exact hx ⟨(Iff.of_eq h1).mpr hd.1, (Iff.of_eq h2).mpr hd.2⟩

theorem NoAngularEdges.union {B C : Set ℂ} (hb : NoAngularEdges B) (hc : NoAngularEdges C)
    (hbc : NoAngularContact B C) : NoAngularEdges (B ∪ C) := by
  filter_upwards [hb, hc, hbc, hbc.symm] with θ hb hc hbc hcb
  filter_upwards [hb, hc, hbc, hcb] with x h₁ h₂ h₃ h₄ hx
  exact hx.1.elim (fun hi => hx.2.elim (fun hj => h₁ ⟨hi, hj⟩) (fun hj => h₃ ⟨hi, hj⟩))
    (fun hi => hx.2.elim (fun hj => h₄ ⟨hi, hj⟩) (fun hj => h₂ ⟨hi, hj⟩))

theorem noContact_of_unguarded {B C : Set ℂ} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h : ∀ x ∈ B, ¬ Guarded C x) : NoAngularContact B C := by
  classical
  have hm : MeasurableSet {p : ℂ × ℝ | ¬ (p.1 ∈ B ∧ p.1 + turn p.2 1 ∈ C)} :=
    ((hB.preimage measurable_fst).inter (hC.preimage (by fun_prop [turn]))).compl
  apply (Measure.ae_ae_comm hm).mp
  apply ae_of_all _
  intro x
  by_cases hx : x ∈ B
  · have hh : ∀ᵐ θ ∂(volume : Measure ℝ), x + turn θ 1 ∉ C := not_not.mp (h x hx)
    exact hh.mono fun _ hh hbad => hh hbad.2
  · exact ae_of_all _ fun _ hbad => hx hbad.1

/-- Angular-a.e. independence is exact on the density-one sites. The overlap argument is
uniform in all displacements near the putative unit step; it does not turn a limit of
near-unit segments into an edge. -/
theorem density_independent {B : Set ℂ} (hB : NoAngularEdges B) {D : Set ℂ}
    (hD : ∀ x ∈ D, DensityAt B x) : UnitIndependent D := by
  intro x y hx hy hd
  have hε : 0 < Real.pi / 10 := by positivity
  have hdef := ((hD x hx) _ hε).and ((tendsto_mul_scale (by norm_num : 0 < (2 : ℝ))).eventually
    ((hD y hy) _ hε))
  obtain ⟨r, hr, hxdef, hydef⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) hdef).exists
  have hr0 : 0 < r := hr
  have hu : ‖y - x‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hd
  obtain ⟨α, hα⟩ := turn_unit_surj hu
  have ho : IsOpen {θ : ℝ | turn θ 1 ∈ ball (y - x) r} :=
    isOpen_ball.preimage (by fun_prop [turn])
  obtain ⟨θ, hθ, hno⟩ := exists_in_open_of_ae (volume : Measure ℝ) ho
    ⟨α, by simpa [hα] using hr0⟩ hB
  let u := turn θ 1
  have hdist : dist u (y - x) < r := hθ
  let A (j : Bool) : Set ℂ := if j then (fun t => t + u) ⁻¹' B else B
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.pi / 10 * (2 * r) ^ 2)
  have hsmall (i : Bool) (_hi : i ∈ Finset.univ) : volume (closedBall x r \ A i) ≤ d := by
    cases i
    · simp only [A, Bool.false_eq_true, if_false]
      exact hxdef.le.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg r)]))
    · simp only [A, if_true]
      have hsub : closedBall x r \ (fun t => t + u) ⁻¹' B ⊆
          (fun t => t + u) ⁻¹' (closedBall y (2 * r) \ B) := by
        intro t ht
        refine ⟨?_, ht.2⟩
        have htx : dist (t + u) (x + u) ≤ r := by simpa [dist_add_right] using ht.1
        have hxy : dist (x + u) y < r := by
          have h := dist_add_left x u (y - x)
          rwa [← h, show x + (y - x) = y by abel] at hdist
        exact (dist_triangle _ _ _).trans (by linarith)
      exact (measure_mono hsub).trans (by rw [measure_preimage_add_right]; exact hydef.le)
  have hQ : ((Finset.univ : Finset Bool).card : ℝ≥0∞) * d < volume (closedBall x r) := by
    rw [volume_closedBall_complex x hr0.le]
    have he : (Finset.univ : Finset Bool).card = 2 := by decide
    dsimp only [d]
    rw [he, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg 2)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    nlinarith [mul_pos Real.pi_pos (sq_pos_of_pos hr0)]
  obtain ⟨t, _, ht, hm⟩ := exists_good_of_small_defects volume (closedBall x r)
    (Finset.univ : Finset Bool) A d hno hsmall hQ
  exact ht ⟨by simpa [A] using hm false (Finset.mem_univ _),
    by simpa [u, A] using hm true (Finset.mem_univ _)⟩

/-- Borel hard labels with the list condition almost everywhere and zero angular defect. -/
structure AngularPalette (F : Label → Set ℂ) (c : ℂ → Label) : Prop where
  measurable : Measurable c
  subordinate : ∀ᵐ x ∂volume, x ∈ F (c x)
  independent : ∀ i, NoAngularEdges (colorClass c i)

theorem angular_of_exact {F : Label → Set ℂ} {d : ℂ → Label} (hd : d ∈ Palettes F)
    (hm : AEMeasurable d volume) : ∃ c, AngularPalette F c ∧ d =ᵐ[volume] c := by
  let c := hm.mk d
  have he : d =ᵐ[volume] c := hm.ae_eq_mk
  refine ⟨c, ⟨hm.measurable_mk, he.mono fun x hx => hx ▸ hd.1 x, fun i => ?_⟩, he⟩
  have h : NoAngularEdges (colorClass d i) := ae_of_all _ fun θ => ae_of_all _ fun x hx => by
    have hu : unitEdge x (x + turn θ 1) := by
      simp [unitEdge, dist_eq_norm, show x - (x + turn θ 1) = -turn θ 1 by abel]
    exact hd.2 _ _ hu (hx.1.trans hx.2.symm)
  exact h.congr (he.mono fun x hx => propext (show d x = i ↔ c x = i by rw [hx]))

/-- One sweep moves a single source class's allowed, unguarded sites into `b`. -/
theorem sweep_one {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i)) {c : ℂ → Label}
    (hc : AngularPalette F c) (b i : Label) :
    ∃ d, AngularPalette F d ∧ colorClass c b ⊆ colorClass d b ∧
      (∀ x, d x = c x ∨ d x = b) ∧
      ∀ x, x ∈ F b → c x = i → d x ≠ b → Guarded (colorClass d b) x := by
  classical
  let B := colorClass c b
  let T : Set ℂ := (F b ∩ colorClass c i) \ {x | Guarded B x}
  have hmB : MeasurableSet B := measurableSet_colorClass hc.measurable b
  have hmT : MeasurableSet T := ((hF b).measurableSet.inter (measurableSet_colorClass hc.measurable i)).diff
    (measurableSet_guarded hmB)
  let d (x : ℂ) := if x ∈ T then b else c x
  have hb : colorClass d b = B ∪ T := by
    ext x
    by_cases hx : x ∈ T <;> simp [d, colorClass, B, hx]
  have hkeep (x : ℂ) : d x = c x ∨ d x = b := by
    by_cases hx : x ∈ T <;> simp [d, hx]
  have hsub : colorClass c b ⊆ colorClass d b := by rw [hb]; exact subset_union_left
  refine ⟨d, ⟨Measurable.ite hmT measurable_const hc.measurable, ?_, ?_⟩, hsub, hkeep, ?_⟩
  · filter_upwards [hc.subordinate] with x hx
    by_cases ht : x ∈ T
    · simpa [d, ht] using ht.1.1
    · simpa [d, ht] using hx
  · intro j
    by_cases hj : j = b
    · subst j
      rw [hb]
      exact (hc.independent b).union ((hc.independent i).mono (fun _ hx => hx.1.2) (fun _ hx => hx.1.2))
        ((noContact_of_unguarded hmT hmB (fun _ hx => hx.2)).symm)
    · have hs : colorClass d j ⊆ colorClass c j := fun x hx =>
        ((hkeep x).resolve_right (fun h => hj (hx.symm.trans h))).symm.trans hx
      exact (hc.independent j).mono hs hs
  · intro x hxF hxI hxne
    apply guarded_mono hsub
    by_contra hn
    have ht : x ∈ T := ⟨⟨hxF, hxI⟩, hn⟩
    exact hxne (if_pos ht)

/-- Saturate relative to the allowed closed list for `b`. In a sweep, the `b` class can only
increase, so guards acquired at an earlier step are never lost. -/
theorem exists_relatively_saturated {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i)) {c : ℂ → Label}
    (hc : AngularPalette F c) (b : Label) :
    ∃ d, AngularPalette F d ∧ ∀ x, x ∈ F b → d x ≠ b → Guarded (colorClass d b) x := by
  classical
  have h (S : Finset Label) : ∃ d, AngularPalette F d ∧
      ∀ x, x ∈ F b → d x ∈ S → d x ≠ b → Guarded (colorClass d b) x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨c, hc, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨d, hd, hS⟩ := ih
      obtain ⟨e, he, hsub, hkeep, hi⟩ := sweep_one hF hd b i
      refine ⟨e, he, fun x hxF hxS hxne => ?_⟩
      have heq := (hkeep x).resolve_right hxne
      rcases Finset.mem_insert.mp hxS with hx | hx
      · exact hi x hxF (heq.symm.trans hx) hxne
      · exact guarded_mono hsub (hS x hxF (heq ▸ hx) (heq ▸ hxne))
  obtain ⟨d, hd, hs⟩ := h Finset.univ
  exact ⟨d, hd, fun x hx hne => hs x hx (Finset.mem_univ _) hne⟩

end

end HN.OpenNormalize
