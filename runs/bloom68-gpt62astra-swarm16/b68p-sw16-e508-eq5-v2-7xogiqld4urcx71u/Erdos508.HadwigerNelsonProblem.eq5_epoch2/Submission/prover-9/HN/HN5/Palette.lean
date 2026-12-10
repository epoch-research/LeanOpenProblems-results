import Submission.HN.HN5.Rim

/-! A periodic Borel palette for the positive radial phases of an annular profile. -/
noncomputable section
open MeasureTheory Measure Set Filter Topology Real HNProfile
open scoped ENNReal
namespace HN5.Palette
open HN5.Slices HN5.Reinsert HN5.PolarNull HN5.Rim

/-- A Borel version of the positive radial marginal. -/
def val {L : ℝ} {h : ℝ×ℝ → ℝ} (H : UnitMass (cylinder L) h) (t : ℝ) : ℝ :=
  (H.meas.integral_prod_right').mk (average L h) t
lemma measurable_val {L : ℝ} {h : ℝ×ℝ → ℝ} (H : UnitMass (cylinder L) h) : Measurable (val H) :=
  (H.meas.integral_prod_right').measurable_mk
lemma average_ae_val {L : ℝ} {h : ℝ×ℝ → ℝ} (H : UnitMass (cylinder L) h) : average L h =ᵐ[angles] val H :=
  (H.meas.integral_prod_right').ae_eq_mk

def on {L : ℝ} {h : ℝ×ℝ → ℝ} (H : UnitMass (cylinder L) h) := {t | 0 < val H t}
lemma measurable_on {L : ℝ} {h : ℝ×ℝ → ℝ} (H : UnitMass (cylinder L) h) : MeasurableSet (on H) :=
  measurableSet_lt measurable_const (measurable_val H)

def bit {A : Type*} (S : Set A) : A → ℝ := S.indicator (fun _ ↦ (1:ℝ))
lemma bit_range {A : Type*} (S : Set A) (z:A) : bit S z ∈ Icc (0:ℝ) 1 := by by_cases hz : z∈S <;> simp [bit,hz]
lemma measurable_bit {A : Type*} [MeasurableSpace A] {S : Set A} (hS:MeasurableSet S) : Measurable (bit S) := measurable_const.indicator hS

def make {k : ℕ} {L : ℝ} {h : Fin k → ℝ×ℝ → ℝ} (H : ∀ i, UnitMass (cylinder L) (h i)) (t : ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ 0 < val (H i) (wrap (-π) t)
lemma mem_make {k : ℕ} {L : ℝ} {h : Fin k → ℝ×ℝ → ℝ} {H : ∀ i, UnitMass (cylinder L) (h i)} {i : Fin k} {t : ℝ} :
    i ∈ make H t ↔ 0 < val (H i) (wrap (-π) t) := by simp [make]
theorem periodic_make {k : ℕ} {L : ℝ} {h : Fin k → ℝ×ℝ → ℝ} (H : ∀ i, UnitMass (cylinder L) (h i)) :
    Function.Periodic (make H) (2*π) := fun t ↦ by
  ext i; rw [mem_make,mem_make,show wrap (-π) (t+2*π) = wrap (-π) t from toIocMod_periodic two_pi_pos (-π) t]
theorem measurable_make {k : ℕ} {L : ℝ} {h : Fin k → ℝ×ℝ → ℝ} (H : ∀ i, UnitMass (cylinder L) (h i)) :
    Measurable (make H) := by
  apply measurable_finset_iff.mpr; intro i
  simpa only [mem_make,Function.comp_def] using (measurable_const.lt ((measurable_val (H i)).comp (measurable_wrap (-π))))
lemma ae_wrap_id : wrap (-π) =ᵐ[angles] id := by
  filter_upwards [(ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioc : ∀ᵐ t ∂angles, t∈Ioc (-π) π)] with t ht
  exact (toIocMod_eq_self _).mpr (by simpa only [show -π + 2*π = π by ring] using ht)

theorem make_agrees {k : ℕ} {L : ℝ} {h : Fin k → ℝ×ℝ → ℝ} (H : ∀ i, UnitMass (cylinder L) (h i)) :
    ∀ᵐ t ∂angles, ∀ i, i ∈ make H t ↔ 0 < average L (h i) t := by
  filter_upwards [ae_wrap_id, ae_all_iff.mpr (fun i ↦ average_ae_val (H i))] with t ht hH i
  rw [mem_make, ht, id_eq, hH i]

/-- The data at one physical sequence, all hues simultaneously. Different sequences at
one limiting center can be combined with `cross` below. -/
structure Panel {k : ℕ} (w : Fin k → ℂ → ℝ) (x : ℂ) where
  L : ℝ
  centers : ℕ → ℂ
  center_tendsto : Tendsto centers atTop (𝓝 x)
  scale : ℕ → ℝ
  scale_tendsto : Tendsto scale atTop (𝓝 0)
  scale_ne : ∀ n, scale n ≠ 0
  h : Fin k → ℝ×ℝ → ℝ
  mass : ∀ i, UnitMass (cylinder L) (h i)
  tests : ∀ i, Tests (cylinder L) (fun n p ↦ w i (sample (centers n) (scale n) p)) (h i)

section PanelApi
variable {k : ℕ} {w : Fin k → ℂ → ℝ} {x : ℂ}
    (hm : ∀ i, Measurable (w i)) (hr : ∀ i z, w i z ∈ Icc 0 1)
    (hind : ∀ i z u, ‖u‖=1 → w i z * w i (z+u)=0)

include hm hr hind

/-- Physical color weights of two-sums avoid the palette. -/
theorem Panel.area (A : Panel w x) :
    ∀ᵐ p ∂angles.prod angles, ∀ i ∈ make A.mass p.1, w i (x + cis p.1 + cis p.2) = 0 := by
  have h := ae_all_iff.mpr (fun i ↦ area_exclusion A.L A.center_tendsto A.scale_tendsto (hm i) (hr i) (hind i) (A.mass i) (A.tests i))
  filter_upwards [h, quasiMeasurePreserving_fst.tendsto_ae (make_agrees A.mass)] with z hz hz' i hi
  exact (mul_eq_zero.mp (hz i)).resolve_left ((hz' i).mp hi).ne'

/-- Physical palette excludes every total coloring `c` agreeing with the Borel hue sub-indicators
at almost every plane point; `c` itself need not be Borel. -/
theorem Panel.avoids (A : Panel w x) (c : ℂ → Fin k) (hc : ∀ᵐ z, w (c z) z ≠ 0) :
    ∀ᵐ p ∂angles.prod angles, c (x + cis p.1 + cis p.2) ∉ make A.mass p.1 := by
  have hμ : angles.prod angles ≪ volume := by unfold angles; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact Measure.absolutelyContinuous_restrict
  have haveC : ∀ᵐ p ∂angles.prod angles, w (c (pairSample (x,1) p)) (pairSample (x,1) p) ≠ 0 := (qmp_pairSample x hμ).tendsto_ae hc
  simp only [pairSample, Complex.ofReal_one, one_mul] at haveC
  filter_upwards [haveC, A.area hm hr hind] with z hz hz' hmem using hz (hz' _ hmem)

/-- Cross-disjointness for a pair of sequences; taking `A = B` gives one-sequence disjointness. -/
theorem Panel.cross (A B : Panel w x) :
    ∀ᵐ t ∂angles, Disjoint (make A.mass t) (make B.mass (t+π/3)) := by
  have ha (i) : ∀ᵐ p ∂angles.prod angles, bit (on (B.mass i)) p.1 * w i (x+cis p.1+cis p.2)=0 := by
    filter_upwards [B.area hm hr hind, quasiMeasurePreserving_fst.tendsto_ae ae_wrap_id] with p hp hwrap
    change wrap (-π) p.1 = p.1 at hwrap
    by_cases h : p.1 ∈ on (B.mass i)
    · have hi : i ∈ make B.mass p.1 := mem_make.mpr (by rw [hwrap]; exact h)
      simp [hp i hi]
    · simp [bit,h]
  have cross := ae_all_iff.mpr (fun i ↦ adjacent_exclusion A.L A.center_tendsto A.scale_tendsto A.scale_ne
    (hm i) (hr i) (A.mass i) (A.tests i) (measurable_bit (measurable_on (B.mass i))) (bit_range _) (ha i))
  filter_upwards [cross, make_agrees A.mass] with t ht hag
  apply Finset.disjoint_left.mpr; intro i hi hi'
  have ha' := (mul_eq_zero.mp (ht i)).resolve_left ((hag i).mp hi).ne'
  have hon : wrap (-π) (t+π/3) ∈ on (B.mass i) := mem_make.mp hi'
  simp [bit,hon] at ha'

end PanelApi
end HN5.Palette
