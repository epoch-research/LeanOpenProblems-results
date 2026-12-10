import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

/-!
# No open saturation of the unit-circle half bound

We use normalized turns on `UnitAddCircle` internally, so that rotating a direction is
measure-preserving. The public definitions use Lebesgue measure on `[0,1)`.
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

noncomputable section
namespace Measure24

/-- Uniform angular parameter on `[0,1)`. -/
def σ : Measure ℝ := volume.restrict (Ico 0 1)

/-- The unit vector at `t` turns. -/
def α (t : ℝ) : ℂ := Circle.exp (2 * Real.pi * t)

/-- Proportion of the unit circle about `x` that belongs to `M`. -/
def g (M : Set ℂ) (x : ℂ) : ℝ := σ.real {t | x + α t ∈ M}

/-- Independence only for almost every site and almost every direction. -/
def AEIndependent (M : Set ℂ) : Prop :=
  ∀ᵐ x : ℂ ∂volume, ∀ᵐ t : ℝ ∂σ, x ∈ M → x + α t ∉ M

instance : IsProbabilityMeasure σ where
  measure_univ := by simp [σ, Real.volume_Ico]

@[fun_prop] theorem continuous_α : Continuous α :=
  continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

@[simp] theorem norm_α (t : ℝ) : ‖α t‖ = 1 := Circle.norm_coe _

/-- An everywhere-independent set satisfies the averaged independence hypothesis. -/
theorem aeIndependent_of_independent {M : Set ℂ}
    (h : ∀ x ∈ M, ∀ y ∈ M, dist x y ≠ 1) : AEIndependent M := by
  refine .of_forall fun x ↦ .of_forall fun t hx hxt ↦ h x hx _ hxt ?_
  simp [dist_eq_norm]

/-- The hypotheses may instead be supplied with the a.e. quantifiers reversed. -/
theorem aeIndependent_iff_ae_direction {M : Set ℂ} (hM : MeasurableSet M) :
    AEIndependent M ↔ (∀ᵐ t : ℝ ∂σ, ∀ᵐ x : ℂ ∂volume, x ∈ M → x + α t ∉ M) :=
  Measure.ae_ae_comm ((hM.preimage measurable_fst).imp
    (hM.preimage (measurable_fst.add (continuous_α.measurable.comp measurable_snd))).compl)

/-- Equivalent zero-mask formulation: the angular mass vanishes almost everywhere on `M`. -/
theorem aeIndependent_iff_g_zero (M : Set ℂ) :
    AEIndependent M ↔ (∀ᵐ x : ℂ ∂volume, x ∈ M → g M x = 0) := by
  apply eventually_congr (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ M
  · simp only [hx, true_implies, g]
    rw [measureReal_eq_zero_iff (measure_ne_top _ _), measure_eq_zero_iff_ae_notMem]
    rfl
  · simp [hx]

/-- Translation-a.e. independence for every unit displacement suffices. -/
theorem aeIndependent_of_forall_unit {M : Set ℂ} (hM : MeasurableSet M)
    (h : ∀ u : ℂ, ‖u‖ = 1 → ∀ᵐ x : ℂ ∂volume, x ∈ M → x + u ∉ M) :
    AEIndependent M := by
  exact (aeIndependent_iff_ae_direction hM).2 (.of_forall fun t ↦ h _ (norm_α t))

/-- The angular mass is Borel. -/
@[fun_prop] theorem measurable_g {M : Set ℂ} (hM : MeasurableSet M) : Measurable (g M) :=
  (measurable_measure_prodMk_left (ν := σ) (s := {p : ℂ × ℝ | p.1 + α p.2 ∈ M})
    (hM.preimage (measurable_fst.add (continuous_α.measurable.comp measurable_snd)))).ennreal_toReal

private abbrev T := UnitAddCircle

/-- Periodic angular parametrization on the quotient. -/
def dir (a : UnitAddCircle) : ℂ := AddCircle.toCircle a

@[fun_prop] theorem continuous_dir : Continuous dir :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

@[simp] theorem dir_coe (t : ℝ) : dir (t : UnitAddCircle) = α t := by
  simp [dir, α, AddCircle.toCircle_apply_mk]

@[simp] theorem dir_zero : dir 0 = 1 := by simp [dir]
@[simp] theorem norm_dir (a : UnitAddCircle) : ‖dir a‖ = 1 := Circle.norm_coe _
theorem dir_add (a b : UnitAddCircle) : dir (a + b) = dir a * dir b := by
  simp [dir, AddCircle.toCircle_add]

/-- One sixth of a turn. -/
def sixth : UnitAddCircle := ((1 / 6 : ℝ) : UnitAddCircle)

/-- The rotation `exp(iπ/3)`. -/
def ζ : ℂ := dir sixth

theorem ζ_eq : ζ = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  simp only [ζ, sixth, dir_coe, α, Circle.coe_exp]
  congr 2
  norm_cast
  ring

theorem ζ_sq : ζ ^ 2 = ζ - 1 := by
  have hre : ζ.re = 1 / 2 := by rw [ζ_eq, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  have hnorm : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq]; simp [ζ]
  rw [Complex.normSq_apply] at hnorm
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, hre] <;> nlinarith [hnorm]

private theorem mp_mk : MeasurePreserving ((↑) : ℝ → UnitAddCircle) σ volume := by
  simpa [σ, restrict_Ico_eq_restrict_Ioc] using UnitAddCircle.measurePreserving_mk 0

private instance : IsProbabilityMeasure (volume : Measure T) where
  measure_univ := by simp [AddCircle.measure_univ]

theorem g_eq_turns {M : Set ℂ} (hM : MeasurableSet M) (x : ℂ) :
    g M x = volume.real {a : UnitAddCircle | x + dir a ∈ M} := by
  have h := mp_mk.measure_preimage (s := {a : T | x + dir a ∈ M})
    (hM.preimage (measurable_const.add continuous_dir.measurable)).nullMeasurableSet
  simpa [g, Measure.real, Set.preimage, dir_coe] using congrArg ENNReal.toReal h

private theorem independent_turns {M : Set ℂ} (hM : MeasurableSet M) (h : AEIndependent M) :
    ∀ᵐ a : T ∂volume, ∀ᵐ x : ℂ ∂volume, x ∈ M → x + dir a ∉ M := by
  apply (Measure.ae_ae_comm (p := fun (x : ℂ) (a : T) ↦ x ∈ M → x + dir a ∉ M) ?_).1
  · filter_upwards [h] with x hx
    rw [← mp_mk.map_eq, ae_map_iff mp_mk.aemeasurable]
    · simpa only [dir_coe] using hx
    · exact (MeasurableSet.const (x ∈ M)).imp (hM.preimage (measurable_const.add continuous_dir.measurable)).compl
  · exact (hM.preimage measurable_fst).imp
      (hM.preimage (measurable_fst.add (continuous_dir.measurable.comp measurable_snd))).compl

private theorem pair_disjoint {M : Set ℂ} (hM : MeasurableSet M) (h : AEIndependent M) :
    ∀ᵐ x : ℂ ∂volume, ∀ᵐ a : T ∂volume, x + dir a ∈ M → x + dir (a + sixth) ∉ M := by
  apply (Measure.ae_ae_comm (p := fun (x : ℂ) (a : T) ↦
    x + dir a ∈ M → x + dir (a + sixth) ∉ M) ?_).2
  · have ha := (measurePreserving_add_right (volume : Measure T) (sixth + sixth)).quasiMeasurePreserving.ae
        (independent_turns hM h)
    filter_upwards [ha] with a ha
    have hx := (measurePreserving_add_right (volume : Measure ℂ) (dir a)).quasiMeasurePreserving.ae ha
    have he : dir a + dir (a + (sixth + sixth)) = dir (a + sixth) := by
      simp only [dir_add]
      change dir a + dir a * (ζ * ζ) = dir a * ζ
      linear_combination (dir a) * ζ_sq
    simpa only [add_assoc, he] using hx
  · exact (hM.preimage (measurable_fst.add (continuous_dir.measurable.comp measurable_snd))).imp
      (hM.preimage (measurable_fst.add
        (continuous_dir.measurable.comp (measurable_snd.add_const sixth)))).compl

/-- A.e. angular half bound, together with its a.e. equality condition. -/
theorem half_and_pair {M : Set ℂ} (hM : MeasurableSet M) (h : AEIndependent M) :
    ∀ᵐ x : ℂ ∂volume, g M x ≤ 1 / 2 ∧ (g M x = 1 / 2 →
      ∀ᵐ a : UnitAddCircle ∂volume, x + dir a ∈ M ↔ x + dir (a + sixth) ∉ M) := by
  filter_upwards [pair_disjoint hM h] with x hx
  let A := {a : T | x + dir a ∈ M}
  let B := (fun a : T ↦ a + sixth) ⁻¹' A
  have hA : MeasurableSet A := hM.preimage (measurable_const.add continuous_dir.measurable)
  have hB : MeasurableSet B := hA.preimage (measurable_id.add_const _)
  have hgA : volume.real A = g M x := (g_eq_turns hM x).symm
  have hgB : volume.real B = g M x := by
    rw [← hgA]
    exact congrArg ENNReal.toReal ((measurePreserving_add_right volume sixth).measure_preimage hA.nullMeasurableSet)
  have hBc : volume.real Bᶜ = 1 - g M x := by rw [probReal_compl_eq_one_sub hB, hgB]
  have hAB : A ≤ᵐ[volume] Bᶜ := hx
  have hle (S U : Set T) : volume.real S ≤ volume.real U ↔ volume S ≤ volume U :=
    ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)
  constructor
  · have := (hle A Bᶜ).2 (measure_mono_ae hAB)
    rw [hgA, hBc] at this
    linarith
  · intro heq
    have hrev : volume Bᶜ ≤ volume A := (hle _ _).1 (by rw [hgA, hBc, heq]; norm_num)
    have hEq := ae_eq_of_ae_subset_of_measure_ge hAB hrev hA.nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [hEq] with a ha using iff_of_eq ha

/-- The unit-circle proportion of an a.e. edge-independent set is at most one half a.e. -/
theorem g_le_half {M : Set ℂ} (hM : MeasurableSet M) (h : AEIndependent M) :
    ∀ᵐ x : ℂ ∂volume, g M x ≤ 1 / 2 := (half_and_pair hM h).mono fun _ hx ↦ hx.1

/-! ## A finite rotation chain

At saturation, membership is complemented across every good sixth-turn pair. For
`s = dir a` and `v = dir b`, there are two steps from `x+s` to `x+ζ²v` passing through
`x+s+ζ²v`. Their respective centers are `x+s-v` and `x+ζ²(v-s)`. Both centers stay
close to `x` when `s` and `v` are close. Two more sixth-turn steps at `x` recover
`x+v`. Thus nearby directions have the *same* bit. Finitely many small rotations
make a sixth-turn, which must instead complement the bit.
-/

private def PairAt (M : Set ℂ) (x : ℂ) (a : T) : Prop :=
  x + dir a ∈ M ↔ x + dir (a + sixth) ∉ M

private theorem dir_sixth (a : T) : dir (a + sixth) = ζ * dir a := by
  rw [dir_add, mul_comm]; rfl

/-- The equality condition in the original real angular coordinate. -/
theorem ae_pair_of_half {M : Set ℂ} (hM : MeasurableSet M) (h : AEIndependent M) :
    ∀ᵐ x : ℂ ∂volume, g M x = 1 / 2 →
      ∀ᵐ t : ℝ ∂σ, x + α t ∈ M ↔ x + ζ * α t ∉ M := by
  filter_upwards [half_and_pair hM h] with x hx he
  have ht := mp_mk.quasiMeasurePreserving.ae (hx.2 he)
  simpa only [dir_sixth, dir_coe] using ht

private theorem dir_twice (a : T) : dir (a + sixth + sixth) = (ζ - 1) * dir a := by
  rw [dir_sixth, dir_sixth, ← mul_assoc, ← sq, ζ_sq]

private theorem rhombus {M : Set ℂ} (x : ℂ) (a b : T)
    (h₁ : PairAt M (x + (dir a - dir b)) b)
    (h₂ : PairAt M (x + (ζ - 1) * (dir b - dir a)) (a + sixth))
    (h₃ : PairAt M x b) (h₄ : PairAt M x (b + sixth)) :
    x + dir a ∈ M ↔ x + dir b ∈ M := by
  rw [PairAt, dir_sixth] at h₁ h₃
  rw [PairAt, dir_twice, dir_sixth] at h₂ h₄
  rw [show x + (dir a - dir b) + dir b = x + dir a by ring] at h₁
  rw [show x + (ζ - 1) * (dir b - dir a) + ζ * dir a =
        x + (dir a - dir b) + ζ * dir b by ring,
      show x + (ζ - 1) * (dir b - dir a) + (ζ - 1) * dir a =
        x + (ζ - 1) * dir b by ring] at h₂
  tauto

private theorem small_root {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (d : T), n • d = sixth ∧ ‖1 - dir d‖ < ε := by
  let f : ℝ → ℝ := fun t ↦ ‖1 - α t‖
  have hf : Continuous f := (continuous_const.sub continuous_α).norm
  have ht : Tendsto (fun n : ℕ ↦ f ((1 / 6 : ℝ) / n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, f, α] using
      (hf.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (1 / 6 : ℝ))
  obtain ⟨n, hnear, hn⟩ := ((ht.eventually_lt_const hε).and (eventually_gt_atTop 0)).exists
  refine ⟨n, (((1 / 6 : ℝ) / (n : ℝ) : ℝ) : T), ?_, ?_⟩
  · rw [← AddCircle.coe_nsmul, nsmul_eq_mul, sixth]
    congr 1
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  · simpa only [dir_coe] using hnear

private theorem dir_chord (a d : T) : ‖dir a - dir (a + d)‖ = ‖1 - dir d‖ := by
  rw [dir_add, show dir a - dir a * dir d = dir a * (1 - dir d) by ring]
  simp only [norm_mul, norm_dir, one_mul]

private theorem norm_shift (s v : ℂ) : ‖(ζ - 1) * (v - s)‖ = ‖s - v‖ := by
  rw [← ζ_sq, norm_mul, norm_pow, norm_sub_rev v s]
  simp [ζ]

private theorem add_mem_outer {c x u : ℂ} {r : ℝ} (hx : x ∈ ball c (r/2))
    (hu : ‖u‖ < r/2) : x + u ∈ ball c r := by
  rw [mem_ball, dist_eq_norm] at hx ⊢
  rw [show x + u - c = x - c + u by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem nearby_step {M : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) {d : T}
    (hd : ‖1 - dir d‖ < r/2)
    (h : ∀ᵐ a : T ∂volume, ∀ᵐ x : ℂ ∂volume, x ∈ ball c r → PairAt M x a) :
    ∀ᵐ a : T ∂volume, ∀ᵐ x : ℂ ∂volume, x ∈ ball c (r/2) →
      (x + dir a ∈ M ↔ x + dir (a + d) ∈ M) := by
  have rot (k : T) : ∀ᵐ a : T ∂volume, ∀ᵐ x : ℂ ∂volume,
      x ∈ ball c r → PairAt M x (a + k) := by
    have hk := (measurePreserving_add_right (volume : Measure T) k).quasiMeasurePreserving.ae h
    exact hk
  filter_upwards [rot d, rot sixth, rot (d + sixth)] with a hv hz hzv
  let b := a + d
  have h₁ := (measurePreserving_add_right (volume : Measure ℂ) (dir a - dir b)).quasiMeasurePreserving.ae hv
  have h₂ := (measurePreserving_add_right (volume : Measure ℂ)
    ((ζ - 1) * (dir b - dir a))).quasiMeasurePreserving.ae hz
  filter_upwards [h₁, h₂, hv, hzv] with x h₁ h₂ h₃ h₄
  intro hx
  have huv : ‖dir a - dir b‖ < r/2 := (dir_chord a d).trans_lt hd
  have hw : ‖(ζ - 1) * (dir b - dir a)‖ < r/2 := (norm_shift _ _).trans_lt huv
  have hx' : x ∈ ball c r := ball_subset_ball (by linarith) hx
  exact rhombus x a b (h₁ (add_mem_outer hx huv)) (h₂ (add_mem_outer hx hw))
    (h₃ hx') (by simpa only [b, add_assoc] using h₄ hx')

private theorem iterate_step {d : T} {P : ℂ → T → Prop} {U : Set ℂ}
    (h : ∀ᵐ a : T ∂volume, ∀ᵐ x : ℂ ∂volume, x ∈ U → (P x a ↔ P x (a + d))) (n : ℕ) :
    ∀ᵐ a : T ∂volume, ∀ᵐ x : ℂ ∂volume, x ∈ U → (P x a ↔ P x (a + n • d)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := (measurePreserving_add_right (volume : Measure T) (n • d)).quasiMeasurePreserving.ae h
    filter_upwards [ih, hn] with a hi hn
    filter_upwards [hi, hn] with x hi hn
    intro hx
    simpa only [succ_nsmul, add_assoc] using (hi hx).trans (hn hx)

private theorem not_pair_on_ball {M : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) :
    ¬ (∀ᵐ a : T ∂volume, ∀ᵐ x : ℂ ∂volume, x ∈ ball c r → PairAt M x a) := by
  intro h
  obtain ⟨n, d, hn, hd⟩ := small_root (half_pos hr)
  have he := iterate_step (P := fun x a ↦ x + dir a ∈ M) (nearby_step hr hd h) n
  rw [hn] at he
  obtain ⟨a, ha, he⟩ := (h.and he).exists
  apply (measure_ball_pos (volume : Measure ℂ) c (half_pos hr)).ne'
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [ha, he] with x hp he hx
  specialize hp (ball_subset_ball (by linarith) hx)
  specialize he hx
  unfold PairAt at hp
  tauto

/-- There is no open ball of positive radius throughout which the half bound is
saturated almost everywhere. Both independence and saturation are a.e. hypotheses. -/
theorem noOpenSat {M : Set ℂ} (hM : MeasurableSet M) (h : AEIndependent M)
    {c : ℂ} {r : ℝ} (hr : 0 < r) :
    ¬ (∀ᵐ x : ℂ ∂volume, x ∈ ball c r → g M x = 1/2) := by
  intro hs
  apply not_pair_on_ball (M := M) (c := c) hr
  apply (Measure.ae_ae_comm (p := fun (x : ℂ) (a : T) ↦ x ∈ ball c r → PairAt M x a) ?_).1
  · filter_upwards [half_and_pair hM h, hs] with x hpair hs
    by_cases hx : x ∈ ball c r
    · exact (hpair.2 (hs hx)).mono fun _ ha _ ↦ ha
    · exact .of_forall fun _ hc ↦ (hx hc).elim
  · apply (measurableSet_ball.preimage measurable_fst).imp
    exact (hM.preimage (measurable_fst.add (continuous_dir.measurable.comp measurable_snd))).iff
      (hM.preimage (measurable_fst.add
        (continuous_dir.measurable.comp (measurable_snd.add_const sixth)))).compl

/-- Equivalent restricted-measure statement, for any nonempty open set (not only balls). -/
theorem noOpenSat_of_isOpen {M : Set ℂ} (hM : MeasurableSet M) (h : AEIndependent M)
    {W : Set ℂ} (hW : IsOpen W) (hne : W.Nonempty) :
    ¬ (∀ᵐ x : ℂ ∂volume.restrict W, g M x = 1/2) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hW x hx
  intro hs
  apply noOpenSat hM h (c := x) hr
  exact ((ae_restrict_iff' hW.measurableSet).1 hs).mono fun y hy hxy ↦ hy (hsub hxy)

/-- In every nonempty ball, strict deficit from one half occurs on positive area. -/
theorem measure_lt_half_pos {M : Set ℂ} (hM : MeasurableSet M) (h : AEIndependent M)
    (c : ℂ) {r : ℝ} (hr : 0 < r) : 0 < volume {x : ℂ | x ∈ ball c r ∧ g M x < 1/2} := by
  refine pos_iff_ne_zero.2 fun hz ↦ noOpenSat hM h (c := c) hr ?_
  filter_upwards [g_le_half hM h, measure_eq_zero_iff_ae_notMem.1 hz] with x hle hn hx
  exact le_antisymm hle (le_of_not_gt fun hlt ↦ hn ⟨hx, hlt⟩)

end Measure24
