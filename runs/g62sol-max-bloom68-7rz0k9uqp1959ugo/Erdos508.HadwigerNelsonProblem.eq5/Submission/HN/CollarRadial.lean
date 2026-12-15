import Submission.HN.CollarTransport

/-! # A thin radial collar and the sixfold phase obstruction -/

open Set Metric Filter Function Topology
open scoped Topology ComplexConjugate

namespace HN.Collar

noncomputable section

/-- The open radial intervals of a thin collar about the unit circle.
The endpoints may agree at a direction (a pinch). -/
structure Radial where
  lo : Circle → ℝ
  hi : Circle → ℝ
  continuous_lo : Continuous lo
  continuous_hi : Continuous hi
  lo_bound : ∀ a, 9 / 10 ≤ lo a
  hi_bound : ∀ a, hi a ≤ 11 / 10
  ordered : ∀ a, lo a ≤ hi a

namespace Radial

variable (R : Radial)

def window : Set ℂ := {z | R.lo (direction z) < ‖z‖ ∧ ‖z‖ < R.hi (direction z)}

def pinches : Set Circle := {a | R.lo a = R.hi a}

def mid (a : Circle) : ℝ := (R.lo a + R.hi a) / 2

def sectionPoint (a : Circle) : ℂ := polar (R.mid a) a

@[fun_prop] theorem continuous_mid : Continuous R.mid :=
  (R.continuous_lo.add R.continuous_hi).div_const _

@[fun_prop] theorem continuous_sectionPoint : Continuous R.sectionPoint :=
  continuous_polar R.continuous_mid continuous_id

theorem mid_bounds (a : Circle) : 9 / 10 ≤ R.mid a ∧ R.mid a ≤ 11 / 10 := by
  have h₁ := R.lo_bound a; have h₂ := R.hi_bound a; have h₃ := R.ordered a
  unfold mid
  constructor <;> linarith

theorem mid_pos (a : Circle) : 0 < R.mid a := (by norm_num : (0 : ℝ) < 9 / 10).trans_le (R.mid_bounds a).1

theorem mem_window_polar {r : ℝ} (hr : 0 < r) (a : Circle) :
    polar r a ∈ R.window ↔ R.lo a < r ∧ r < R.hi a := by
  simp only [window, mem_ofPred_eq, direction_polar hr, norm_polar, abs_of_pos hr]

theorem sectionPoint_mem_window {a : Circle} : R.sectionPoint a ∈ R.window ↔ a ∉ R.pinches := by
  rw [sectionPoint, R.mem_window_polar (R.mid_pos a)]
  have h := R.ordered a
  change _ ↔ R.lo a ≠ R.hi a
  unfold mid
  constructor <;> intro h'
  · intro he; linarith [h'.1]
  · have hh := lt_of_le_of_ne h h'
    constructor <;> linarith

theorem isOpen_good : IsOpen R.pinchesᶜ := isOpen_ne_fun R.continuous_lo R.continuous_hi

theorem norm_bounds_of_mem {z : ℂ} (hz : z ∈ R.window) : 9 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 11 / 10 :=
  ⟨(R.lo_bound _).trans hz.1.le, hz.2.le.trans (R.hi_bound _)⟩

theorem isOpen_window : IsOpen R.window := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hnorm := (R.norm_bounds_of_mem hz).1
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hdir := continuousAt_direction hz₀
  have h₁ := (R.continuous_lo.continuousAt.comp hdir).eventually_lt continuous_norm.continuousAt hz.1
  have h₂ := continuous_norm.continuousAt.eventually_lt
    (R.continuous_hi.continuousAt.comp hdir) hz.2
  exact h₁.and h₂

theorem direction_sectionPoint (a : Circle) : direction (R.sectionPoint a) = a :=
  direction_polar (R.mid_pos a) a

theorem injective_sectionPoint : Injective R.sectionPoint := fun a b h => by
  simpa [R.direction_sectionPoint] using congrArg direction h

private theorem dist_polar_same (r s : ℝ) (a : Circle) : dist (polar r a) (polar s a) = |r - s| := by
  rw [dist_eq_norm]
  change ‖(r : ℂ) * (a : ℂ) - (s : ℂ) * (a : ℂ)‖ = |r - s|
  rw [← sub_mul, norm_mul, a.norm_coe, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

private theorem dist_polar_opposite {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (a : Circle) :
    dist (polar r a) (polar s (-a)) = r + s := by
  rw [show polar s (-a) = polar (-s) a by simp [polar], dist_polar_same]
  rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg hr hs)]

private theorem exists_on_path (z : ℂ) {a b : Circle}
    (ha : dist z (R.sectionPoint a) ≤ 1) (hb : 1 ≤ dist z (R.sectionPoint b)) :
    ∃ c ∈ range (Circle.path a b), dist z (R.sectionPoint c) = 1 := by
  let f : Circle → ℝ := fun c => dist z (R.sectionPoint c)
  have hf : Continuous f := continuous_const.dist R.continuous_sectionPoint
  have hconn : IsPreconnected (f '' range (Circle.path a b)) :=
    (isPreconnected_range (Circle.path a b).continuous).image _ hf.continuousOn
  have h₁ : a ∈ range (Circle.path a b) := ⟨0, (Circle.path a b).source⟩
  have h₂ : b ∈ range (Circle.path a b) := ⟨1, (Circle.path a b).target⟩
  exact hconn.ordConnected.out (mem_image_of_mem f h₁) (mem_image_of_mem f h₂) ⟨ha, hb⟩

/-- Two distinct exact neighbours on the midpoint section of the collar.
They are obtained on opposite semicircles, not by approximating the edge. -/
theorem two_section_neighbors {z : ℂ} (hz₁ : 9 / 10 ≤ ‖z‖) (hz₂ : ‖z‖ ≤ 11 / 10) :
    ∃ a b : Circle, a ≠ b ∧ dist z (R.sectionPoint a) = 1 ∧ dist z (R.sectionPoint b) = 1 := by
  let a := direction z
  have hza : polar ‖z‖ a = z := polar_direction z
  have ha : dist z (R.sectionPoint a) < 1 := by
    rw [← hza, sectionPoint, dist_polar_same, abs_lt]
    have hb := R.mid_bounds a
    constructor <;> linarith [hb.1, hb.2]
  have hb : 1 < dist z (R.sectionPoint (-a)) := by
    rw [← hza, sectionPoint, dist_polar_opposite (norm_nonneg _) (R.mid_pos _).le]
    linarith [(R.mid_bounds (-a)).1]
  obtain ⟨c, hc, hcd⟩ := R.exists_on_path z ha.le hb.le
  let f : Circle → ℝ := fun c => dist z (R.sectionPoint c)
  have hf : Continuous f := continuous_const.dist R.continuous_sectionPoint
  have hconn : IsPreconnected (f '' range (Circle.path (-a) a)) :=
    (isPreconnected_range (Circle.path (-a) a).continuous).image _ hf.continuousOn
  have h₁ : a ∈ range (Circle.path (-a) a) := ⟨1, (Circle.path (-a) a).target⟩
  have h₂ : -a ∈ range (Circle.path (-a) a) := ⟨0, (Circle.path (-a) a).source⟩
  obtain ⟨d, hd, hdd⟩ := hconn.ordConnected.out
    (mem_image_of_mem f h₁) (mem_image_of_mem f h₂) (show 1 ∈ Icc (f a) (f (-a)) from ⟨ha.le, hb.le⟩)
  refine ⟨c, d, ?_, hcd, hdd⟩
  rintro rfl
  have he : c ∈ range (Circle.path a (-a)) ∩ range (Circle.path (-a) a) := ⟨hc, hd⟩
  rw [Circle.range_path_inter_range_path (Circle.neg_ne_self a).symm] at he
  rcases Set.mem_insert_iff.mp he with rfl | he
  · exact ha.ne hcd
  · have : c = -a := mem_singleton_iff.mp he
    exact hb.ne (this ▸ hcd).symm

theorem finite_inactive (hE : R.pinches.Finite) : (R.window \ active R.window).Finite := by
  classical
  let E := R.pinches
  let S := fun a b : Circle => if a = b then ∅ else
    {z : ℂ | dist z (R.sectionPoint a) = 1 ∧ dist z (R.sectionPoint b) = 1}
  have hS : ∀ a b, (S a b).Finite := by
    intro a b
    by_cases h : a = b
    · simp [S, h]
    · simpa [S, h] using finite_two_centers (R.injective_sectionPoint.ne h)
  refine ((hE.biUnion fun a _ => hE.biUnion (fun b _ => hS a b))).subset ?_
  intro z hz
  obtain ⟨a, b, hab, ha, hb⟩ := R.two_section_neighbors
    (R.norm_bounds_of_mem hz.1).1 (R.norm_bounds_of_mem hz.1).2
  have hpin {c : Circle} (hc : dist z (R.sectionPoint c) = 1) : c ∈ E := by
    by_contra hn
    exact hz.2 ⟨hz.1, R.sectionPoint c, R.sectionPoint_mem_window.mpr hn, hc⟩
  exact mem_biUnion (hpin ha) (mem_biUnion (hpin hb) (by simpa [S, hab] using And.intro ha hb))

/-- A continuous binary colour is constant along every nonempty radial interval. -/
theorem color_polar {c : ℂ → Bool} (hc : ContinuousOn c R.window) {a : Circle} {r : ℝ}
    (hr : 0 < r) (hw : polar r a ∈ R.window) : c (polar r a) = c (R.sectionPoint a) := by
  let I := Ioo (R.lo a) (R.hi a)
  have hcont : Continuous (fun t => polar t a) := continuous_polar continuous_id continuous_const
  have hm : MapsTo (fun t => polar t a) I R.window := by
    intro t ht
    exact (R.mem_window_polar ((by norm_num : (0 : ℝ) < 9 / 10).trans_le
      ((R.lo_bound a).trans ht.1.le)) a).mpr ht
  have h : r ∈ I := (R.mem_window_polar hr a).mp hw
  have hm' : R.mid a ∈ I := ⟨by unfold mid; linarith [h.1,h.2], by unfold mid; linarith [h.1,h.2]⟩
  exact eq_of_preconnected_of_continuousOn isPreconnected_Ioo (hc.comp hcont.continuousOn hm) h hm'

theorem color_direction {c : ℂ → Bool} (hc : ContinuousOn c R.window) {x : ℂ}
    (hx : x ∈ R.window) : c x = c (R.sectionPoint (direction x)) := by
  have h := (R.norm_bounds_of_mem hx).1
  have hp : 0 < ‖x‖ := by linarith
  rw [← R.color_polar hc hp (show polar ‖x‖ (direction x) ∈ R.window by simpa only [polar_direction])]
  rw [polar_direction]

def Centered : Prop := ∀ a, R.lo a ≤ 1 ∧ 1 ≤ R.hi a

private theorem eventually_radial_approach (hR : R.Centered) {a : Circle} (ha : a ∉ R.pinches)
    {b : ℝ → Circle} (hb : ContinuousAt b 0) (hb₀ : b 0 = a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → polar (1 + t * (R.mid a - 1)) (b t) ∈ R.window := by
  let r := fun t => 1 + t * (R.mid a - 1)
  have hr : Continuous r := by unfold r; fun_prop
  have hel : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → R.lo (b t) < r t := by
    rcases lt_or_eq_of_le (hR a).1 with h | h
    · have h₀ : R.lo (b 0) < r 0 := by simpa [r, hb₀] using h
      exact ((R.continuous_lo.continuousAt.comp hb).eventually_lt hr.continuousAt h₀).mono
        (fun _ ht _ => ht)
    · apply Filter.Eventually.of_forall
      intro t ht
      have hh : R.lo a < R.hi a := lt_of_le_of_ne (R.ordered a) ha
      have hmid : 0 < R.mid a - 1 := by unfold mid; linarith
      exact ((hR (b t)).1).trans_lt (lt_add_of_pos_right _ (mul_pos ht hmid))
  have heh : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → r t < R.hi (b t) := by
    rcases lt_or_eq_of_le (hR a).2 with h | h
    · have h₀ : r 0 < R.hi (b 0) := by simpa [r, hb₀] using h
      exact (hr.continuousAt.eventually_lt (R.continuous_hi.continuousAt.comp hb) h₀).mono
        (fun _ ht _ => ht)
    · apply Filter.Eventually.of_forall
      intro t ht
      have hh : R.lo a < R.hi a := lt_of_le_of_ne (R.ordered a) ha
      have hmid : R.mid a - 1 < 0 := by unfold mid; linarith
      exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hmid)).trans_le (hR (b t)).2
  filter_upwards [hel, heh] with t hl hh ht
  exact (R.mem_window_polar ((R.lo_bound _).trans_lt (hl ht) |>.trans_le' (by norm_num)) _).mpr
    ⟨hl ht, hh ht⟩

/-- The exact cosine imposed by a unit chord of two specified radii. -/
private def chordCos (r s : ℝ) : ℝ := (r ^ 2 + s ^ 2 - 1) / (2 * r * s)

private theorem dist_radial_chord {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : chordCos r s ^ 2 ≤ 1) (a : Circle) :
    dist (polar r a) ((s : ℂ) * upperUnit (chordCos r s) * (a : ℂ)) = 1 := by
  let q := chordCos r s
  have hq' : 2 * r * s * q = r ^ 2 + s ^ 2 - 1 := by
    dsimp [q, chordCos]
    field_simp
  have hsq : Complex.normSq ((r : ℂ) - (s : ℂ) * upperUnit q) = 1 := by
    rw [Complex.normSq_sub, Complex.normSq_mul, normSq_upperUnit hq]
    simp [Complex.normSq_ofReal, upperUnit, Complex.mul_re, Complex.mul_im]
    nlinarith [hq']
  rw [dist_eq_norm, polar, ← sub_mul, norm_mul, a.norm_coe, mul_one]
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg ((r : ℂ) - (s : ℂ) * upperUnit q)]

/-- Close to two adjacent unit slots, independently move the two radii
into their fibres and adjust the angle to preserve the edge exactly. -/
theorem phase_step (hR : R.Centered) {c : ℂ → Bool} (hcc : ContinuousOn c R.window)
    (hc : ProperOn R.window c) {a : Circle} (ha : a ∉ R.pinches)
    (hb : hex * a ∉ R.pinches) :
    c (R.sectionPoint (hex * a)) = !c (R.sectionPoint a) := by
  let b := hex * a
  let r := fun t : ℝ => 1 + t * (R.mid a - 1)
  let s := fun t : ℝ => 1 + t * (R.mid b - 1)
  have hr : Continuous r := by unfold r; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  have hr₀ : r 0 = 1 := by simp [r]
  have hs₀ : s 0 = 1 := by simp [s]
  let q := fun t => chordCos (r t) (s t)
  have hq₀ : q 0 = 1 / 2 := by norm_num [q, chordCos, hr₀, hs₀]
  have hq : ContinuousAt q 0 := by
    unfold q chordCos
    apply ((hr.pow 2).add (hs.pow 2) |>.sub continuous_const).continuousAt.div
      ((continuous_const.mul hr).mul hs).continuousAt
    norm_num [hr₀, hs₀]
  let y := fun t => (s t : ℂ) * upperUnit (q t) * (a : ℂ)
  have hy : ContinuousAt y 0 :=
    ((Complex.continuous_ofReal.comp hs).continuousAt.mul
      (continuous_upperUnit.continuousAt.comp hq)).mul continuousAt_const
  have hy₀ : y 0 = (b : ℂ) := by simp [y, hs₀, hq₀, b, coe_hex]
  let d := fun t => direction (y t)
  have hd : ContinuousAt d 0 := (continuousAt_direction (hy₀ ▸ b.coe_ne_zero)).comp hy
  have hd₀ : d 0 = b := by simp [d, hy₀]
  let f := fun a => c (R.sectionPoint a)
  have hf : ContinuousOn f R.pinchesᶜ :=
    hcc.comp R.continuous_sectionPoint.continuousOn (fun _ h => R.sectionPoint_mem_window.mpr h)
  have hfe : ∀ᶠ t in 𝓝 (0 : ℝ), f (d t) = f b := by
    have hfb : ContinuousAt f b := hf.continuousAt (R.isOpen_good.mem_nhds hb)
    have hfd : ContinuousAt f (d 0) := by rw [hd₀]; exact hfb
    have he := eventually_eq_of_continuousAt (hfd.comp hd)
    simpa only [Function.comp_apply, hd₀] using he
  have her : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < r t :=
    continuousAt_const.eventually_lt hr.continuousAt (by simp [hr₀])
  have hes : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < s t :=
    continuousAt_const.eventually_lt hs.continuousAt (by simp [hs₀])
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ), q t ^ 2 < 1 :=
    (hq.pow 2).eventually_lt continuousAt_const (by norm_num [hq₀])
  have hexW := R.eventually_radial_approach hR ha (b := fun _ => a) continuousAt_const rfl
  have heyW := R.eventually_radial_approach hR hb hd hd₀
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → ∃ x ∈ R.window, ∃ z ∈ R.window,
      dist x z = 1 ∧ c x = f a ∧ c z = f b := by
    filter_upwards [hfe, her, hes, heq, hexW, heyW] with t hft hrt hst hqt hxt hyt ht
    have hnorm : ‖y t‖ = s t := by
      rw [norm_mul, norm_mul, norm_upperUnit hqt.le, a.norm_coe, mul_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hst]
    have hry : polar (s t) (d t) = y t := by rw [← hnorm]; exact polar_direction _
    have hxW : polar (r t) a ∈ R.window := hxt ht
    have hyW : y t ∈ R.window := by rw [← hry]; exact hyt ht
    exact ⟨_, hxW, _, hyW, dist_radial_chord hrt hst hqt.le a,
      R.color_polar hcc hrt hxW, (R.color_direction hcc hyW).trans hft⟩
  obtain ⟨t, ht, ht'⟩ := exists_pos_near_zero he
  obtain ⟨x, hx, z, hz, hxz, hxa, hzb⟩ := ht' ht.1
  have h := hc hx hz hxz
  rw [hxa, hzb] at h
  change f b = !f a
  cases ha' : f a <;> cases hb' : f b <;> simp_all

/-- If every phase has at least one regular slot, the alternating six-slot
transport extends the binary trace continuously across all pinches. -/
theorem no_binary_of_no_full_orbit (hR : R.Centered) (hE : R.pinches.Finite)
    (hslot : ∀ a, ∃ j : Fin 6, slot j a ∉ R.pinches) :
    ¬ ∃ c : ℂ → Bool, ProperOn R.window c := by
  rintro ⟨c, hc⟩
  obtain ⟨g, hg, hgp⟩ := continuous_proper_of_finite_inactive R.isOpen_window (R.finite_inactive hE) hc
  let f := fun a => g (R.sectionPoint a)
  have hf : ContinuousOn f R.pinchesᶜ :=
    hg.comp R.continuous_sectionPoint.continuousOn (fun _ h => R.sectionPoint_mem_window.mpr h)
  let E : Set Circle := ⋃ j : Fin 7, slot j ⁻¹' R.pinches
  let D := Eᶜ
  have hEf : E.Finite := finite_iUnion (fun j => hE.preimage (injective_slot j).injOn)
  have hD : Dense D := circle_finite_compl_dense hEf
  have hd (a : Circle) (ha : a ∈ D) (j : ℕ) (hj : j < 7) : slot j a ∉ R.pinches :=
    fun h => ha (mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩)
  have hfstep (a : Circle) (ha : a ∈ D) {j : ℕ} (hj : j + 1 < 7) :
      f (slot (j + 1) a) = !f (slot j a) := by
    rw [slot_succ]
    exact R.phase_step hR hg hgp (hd a ha j (by omega)) (slot_succ j a ▸ hd a ha (j + 1) hj)
  have hiter (a : Circle) (ha : a ∈ D) (j : ℕ) (hj : j < 7) :
      (Bool.not^[j]) (f (slot j a)) = f a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply, hfstep a ha hj]
      simp only [Bool.not_not]
      exact ih (by omega)
  have hloc (a : Circle) (_ : a ∈ (univ : Set Circle)) : ∃ B, ∀ᶠ b in 𝓝[D] a, f b = B := by
    obtain ⟨j, hj⟩ := hslot a
    have hfc := (hf.continuousAt (R.isOpen_good.mem_nhds hj)).comp (continuous_slot j).continuousAt
    have he := eventually_eq_of_continuousAt hfc
    refine ⟨(Bool.not^[j.val]) (f (slot j a)), eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [he] with b hb hbD
    change f (slot j b) = f (slot j a) at hb
    rw [← hb, hiter b hbD j (by omega)]
  obtain ⟨F, hFc, hFe⟩ := extend_trace (show (univ : Set Circle) ⊆ closure D from fun a _ => hD a) hloc
  obtain ⟨a, ha⟩ := hD.nonempty
  have ha' : hex * a ∈ D := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    change slot j (hex * a) ∈ R.pinches at hj
    have he (k : ℕ) : slot k (hex * a) = slot (k+1) a := by simp [slot, pow_succ, mul_assoc]
    rw [he] at hj
    by_cases h6 : j.val + 1 < 7
    · exact hd a ha _ h6 hj
    · have h7 : j.val + 1 = 7 := by omega
      have hhex : hex ^ 6 = 1 := by rw [show (6 : ℕ) = 3+3 by decide, pow_add, hex_cube]; simp
      have hh : slot 7 a = slot 1 a := by simp [slot, show (7 : ℕ) = 6+1 by decide, pow_succ, hhex]
      rw [h7, hh] at hj
      exact hd a ha 1 (by decide) hj
  have heq := eq_of_preconnected_of_continuousOn isPreconnected_univ hFc (mem_univ a) (mem_univ (hex * a))
  rw [hFe ⟨mem_univ _, ha⟩, hFe ⟨mem_univ _, ha'⟩] at heq
  have hstep := hfstep a ha (j := 0) (by decide)
  rw [slot_succ, slot_zero] at hstep
  rw [hstep] at heq
  cases f a <;> simp_all

/-- Pinches with at least two distinct unit neighbours that are also pinches. -/
def branchingPinches : Set Circle :=
  {a | a ∈ R.pinches ∧ ∃ b ∈ R.pinches, ∃ d ∈ R.pinches, b ≠ d ∧
    dist (R.sectionPoint a) (R.sectionPoint b) = 1 ∧
    dist (R.sectionPoint a) (R.sectionPoint d) = 1}

/-- The colour of a midpoint trace has a single local value across each
nonbranching pinch. A regular midpoint neighbour supplies a translated
unit edge on both sides of the pinch. -/
theorem trace_locally_constant_off_branching {c : ℂ → Bool} (hcc : ContinuousOn c R.window)
    (hc : ProperOn R.window c) {a : Circle} (ha : a ∉ R.branchingPinches) :
    ∃ b, ∀ᶠ t in 𝓝[R.pinchesᶜ] a, c (R.sectionPoint t) = b := by
  let f := fun b => c (R.sectionPoint b)
  have hf : ContinuousOn f R.pinchesᶜ :=
    hcc.comp R.continuous_sectionPoint.continuousOn (fun _ h => R.sectionPoint_mem_window.mpr h)
  by_cases hap : a ∈ R.pinches
  · have hr := R.mid_bounds a
    have hn : ‖R.sectionPoint a‖ = R.mid a := by rw [sectionPoint, norm_polar, abs_of_pos (R.mid_pos a)]
    obtain ⟨b, d, hbd, hb, hd⟩ := R.two_section_neighbors (by rw [hn]; exact hr.1) (by rw [hn]; exact hr.2)
    have hgood : ∃ b ∉ R.pinches, dist (R.sectionPoint a) (R.sectionPoint b) = 1 := by
      by_cases hbp : b ∈ R.pinches
      · by_cases hdp : d ∈ R.pinches
        · exact (ha ⟨hap, b, hbp, d, hdp, hbd, hb, hd⟩).elim
        · exact ⟨d, hdp, hd⟩
      · exact ⟨b, hbp, hb⟩
    obtain ⟨b, hbp, hb⟩ := hgood
    let T := fun t => R.sectionPoint b + (R.sectionPoint t - R.sectionPoint a)
    have hT : Continuous T := continuous_const.add (R.continuous_sectionPoint.sub continuous_const)
    have hTa : T a = R.sectionPoint b := by simp [T]
    have hbW : R.sectionPoint b ∈ R.window := R.sectionPoint_mem_window.mpr hbp
    have hTW : T a ∈ R.window := by rw [hTa]; exact hbW
    have h₁ : ∀ᶠ t in 𝓝 a, T t ∈ R.window :=
      hT.continuousAt.eventually_mem (R.isOpen_window.mem_nhds hTW)
    have h₂ : ∀ᶠ t in 𝓝 a, c (T t) = c (R.sectionPoint b) := by
      have ht : ContinuousAt (c ∘ T) a :=
        (hcc.continuousAt (R.isOpen_window.mem_nhds hTW)).comp hT.continuousAt
      simpa only [Function.comp_apply, hTa] using eventually_eq_of_continuousAt ht
    refine ⟨!c (R.sectionPoint b), eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [h₁, h₂] with t htW htC htp
    have hdist : dist (R.sectionPoint t) (T t) = 1 := by
      have he : R.sectionPoint a + (R.sectionPoint t - R.sectionPoint a) = R.sectionPoint t := by abel
      have h : dist (R.sectionPoint a + (R.sectionPoint t - R.sectionPoint a)) (T t) = 1 := by
        unfold T
        rw [dist_add_right, hb]
      rwa [he] at h
    have he := hc (R.sectionPoint_mem_window.mpr htp) htW hdist
    rw [htC] at he
    cases h₃ : c (R.sectionPoint t) <;> cases h₄ : c (R.sectionPoint b) <;> simp_all
  · have he := eventually_eq_of_continuousAt (hf.continuousAt (R.isOpen_good.mem_nhds hap))
    exact ⟨f a, nhdsWithin_le_nhds he⟩

/-- The degree criterion for a general thin radial collar. When at most
one pinch has degree at least two in the pinch-point unit graph, the
collar has no proper binary colouring. -/
theorem no_binary_of_subsingleton_branchingPinches (hE : R.pinches.Finite)
    (hB : R.branchingPinches.Subsingleton) : ¬ ∃ c : ℂ → Bool, ProperOn R.window c := by
  rintro ⟨c, hc⟩
  have hinactive := R.finite_inactive hE
  obtain ⟨g, hg, hp⟩ := continuous_proper_of_finite_inactive R.isOpen_window hinactive hc
  let f := fun a => g (R.sectionPoint a)
  have hD : Dense R.pinchesᶜ := circle_finite_compl_dense hE
  obtain ⟨G, hG, hGf⟩ := extend_trace (show R.branchingPinchesᶜ ⊆ closure R.pinchesᶜ from
    fun a _ => hD a) (fun a ha => R.trace_locally_constant_off_branching hg hp ha)
  have hconn : IsPreconnected R.branchingPinchesᶜ := by
    rcases R.branchingPinches.eq_empty_or_nonempty with he | ⟨a, ha⟩
    · rw [he, compl_empty]
      exact isPreconnected_univ
    · have he : R.branchingPinches = {a} := by
        ext b
        exact ⟨fun hb => mem_singleton_iff.mpr (hB hb ha),
          fun hb => (mem_singleton_iff.mp hb).symm ▸ ha⟩
      rw [he]
      exact (Circle.isPathConnected_compl_singleton a).isConnected.isPreconnected
  have hmono (a b : Circle) (ha : a ∉ R.pinches) (hb : b ∉ R.pinches) : f a = f b := by
    have ha' : a ∉ R.branchingPinches := fun h => ha h.1
    have hb' : b ∉ R.branchingPinches := fun h => hb h.1
    have he := eq_of_preconnected_of_continuousOn hconn hG ha' hb'
    exact (hGf ⟨ha', ha⟩).symm.trans (he.trans (hGf ⟨hb', hb⟩))
  obtain ⟨a, ha⟩ := hD.nonempty
  have hW : R.window.Nonempty := ⟨R.sectionPoint a, R.sectionPoint_mem_window.mpr ha⟩
  obtain ⟨u, hu, huW⟩ := (hinactive.countable.dense_compl ℝ).exists_mem_open R.isOpen_window hW
  have hactive : u ∈ active R.window := by by_contra h; exact hu ⟨huW, h⟩
  obtain ⟨_, v, hvW, huv⟩ := hactive
  have hgood {x : ℂ} (hx : x ∈ R.window) : direction x ∉ R.pinches := by
    intro h
    change R.lo (direction x) = R.hi (direction x) at h
    exact (hx.1.trans hx.2).ne h
  exact hp huW hvW huv ((R.color_direction hg huW).trans
    ((hmono _ _ (hgood huW) (hgood hvW)).trans (R.color_direction hg hvW).symm))

end Radial
end
end HN.Collar
