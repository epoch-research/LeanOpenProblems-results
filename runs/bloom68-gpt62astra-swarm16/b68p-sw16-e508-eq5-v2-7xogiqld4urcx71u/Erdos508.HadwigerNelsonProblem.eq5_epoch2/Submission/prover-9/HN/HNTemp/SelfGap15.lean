import Submission.HN.HNTemp.ChordBranch15
import Submission.HN.HNTemp.ChartCoinc15

/-! # A forced-color circle sum separates its essential supports

For almost every center in a measured family, the translate of a positive-length
set of directions lies a.e. in one unit-distance-independent set. Then the
closed support of the family contains no pair of centers at unit distance.
The null sets thrown away from the two circles need not be the same. -/

open Filter Set MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace HNSelf15
open HNChart15 HNChord15

lemma ae_transverse {d : ℂ} (hd : ‖d‖ = 1) :
    ∀ᵐ t : ℝ, (d * conj (u t)).im ≠ 0 := by
  have he : u d.arg = d := by simpa [u, hd] using Complex.norm_mul_exp_arg_mul_I d
  have hs (t : ℝ) : (d * conj (u t)).im = Real.sin (d.arg - t) := by
    calc _ = (u d.arg * conj (u t)).im := by rw [he]
         _ = _ := by simp [Complex.mul_im, Real.sin_sub]; ring
  filter_upwards [(countable_range (fun n : ℤ ↦ d.arg - n * Real.pi)).ae_notMem volume] with t ht
  intro h
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp ((hs t).symm.trans h)
  exact ht ⟨n,by linarith⟩

/-- A uniform neighborhood of any unit displacement. On it, a unit chord joining copies
of `B` survives removal of an *arbitrary null set* in each copy, even if those sets are
chosen after the displacement is known. -/
theorem eventually_exists_chord {d₀ : ℂ} (hd : ‖d₀‖ = 1) {B : Set ℝ}
    (hm : NullMeasurableSet B volume) (hb : 0 < volume B) :
    ∀ᶠ d in 𝓝 d₀, ∀ (P Q : ℝ → Prop),
      (∀ᵐ t ∂volume.restrict B, P t) → (∀ᵐ t ∂volume.restrict B, Q t) →
      ∃ t ∈ B, ∃ s ∈ B, P t ∧ Q s ∧ ‖d + u t - u s‖ = 1 := by
  obtain ⟨b, _hb, hden, htr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hb.ne'
    ((ae_densityOneAt B).and (ae_restrict_of_ae (ae_transverse hd)))
  obtain ⟨F, hc, hs, hch⟩ := exists_chordBranch hd htr
  obtain ⟨D,hD,V,hV,hDV⟩ := mem_nhds_prod_iff.mp hch
  have hsc := eventually_slice_control (s := 0) hc (by simpa using hs)
  obtain ⟨r, hrV, hrC, hrS⟩ := (((eventually_closedBall_subset hV).filter_mono nhdsWithin_le_nhds).and
    ((eventually_volume_self_coinc_pos hc hs hden hm).and hsc)).exists
  filter_upwards [hD, hrC, hrS] with d hdD hcD hsd
  intro P Q hp hq
  have hbadQ : volume {s | ¬(s ∈ B → Q s)} = 0 := ae_iff.mp ((ae_restrict_iff'₀ hm).mp hq)
  have hnull := (volume_preimage_inter_le (I := closedBall b r) (f := fun s ↦ F (d,s)) hsd.1 {s | ¬(s ∈ B → Q s)})
  rw [hbadQ, mul_zero, nonpos_iff_eq_zero] at hnull
  have hf := (frequently_ae_mem_iff.mpr hcD.ne').and_eventually
    (((ae_restrict_iff'₀ hm).mp hp).and (measure_eq_zero_iff_ae_notMem.mp hnull))
  obtain ⟨t,⟨⟨ht,hs'⟩,hI⟩,hP,hQ⟩ := hf.exists
  have hh : Q (F (d,t)) := by
    by_contra hn
    exact hQ ⟨fun h ↦ hn (h hs'), hI⟩
  exact ⟨t,ht,F (d,t),hs', hP ht, hh, hDV (a := (d,t)) ⟨hdD,hrV hI⟩⟩

/-- The basic support exclusion. `g` can be any continuous family of centers and
`μ` need not be absolutely continuous. No measurability of the hue set is needed.
The second parameter is the real radian angle with Lebesgue measure. -/
theorem separated_support_rows {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {g : X → ℂ} (hg : Continuous g)
    {B : Set ℝ} (hm : NullMeasurableSet B volume) (hb : 0 < volume B)
    {H : Set ℂ} (hind : ∀ z ∈ H, ∀ w ∈ H, ‖z - w‖ ≠ 1)
    (hsum : ∀ᵐ a ∂μ, ∀ᵐ t ∂volume.restrict B, g a + u t ∈ H)
    {a a' : X} (ha : a ∈ μ.support) (ha' : a' ∈ μ.support) : ‖g a - g a'‖ ≠ 1 := by
  intro hd
  let G := {a : X | ∀ᵐ t ∂volume.restrict B, g a + u t ∈ H}
  have hae : G ∈ ae μ := hsum
  have hsub : μ.support ⊆ closure G := Measure.support_subset_of_isClosed isClosed_closure
    (Filter.mem_of_superset hae subset_closure)
  have hcl : (a,a') ∈ closure (G ×ˢ G) := by rw [closure_prod_eq]; exact ⟨hsub ha,hsub ha'⟩
  have ht : Continuous (fun p : X × X ↦ g p.1 - g p.2) := (hg.comp continuous_fst).sub (hg.comp continuous_snd)
  obtain ⟨⟨b,b'⟩,⟨hb,hb'⟩,hc⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
    ((ht.tendsto (a,a')).eventually (eventually_exists_chord hd hm hb))).exists
  obtain ⟨t,_,s,_,h₁,h₂,h₃⟩ := hc (fun t ↦ g b + u t ∈ H) (fun t ↦ g b' + u t ∈ H) hb hb'
  exact hind _ h₁ _ h₂ (by convert h₃ using 2; abel)


/-- Product-measure form. -/
theorem separated_support {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {g : X → ℂ} (hg : Continuous g)
    {B : Set ℝ} (hm : NullMeasurableSet B volume) (hb : 0 < volume B)
    {H : Set ℂ} (hind : ∀ z ∈ H, ∀ w ∈ H, ‖z - w‖ ≠ 1)
    (hsum : ∀ᵐ p ∂μ.prod (volume.restrict B), g p.1 + u p.2 ∈ H)
    {a a' : X} (ha : a ∈ μ.support) (ha' : a' ∈ μ.support) : ‖g a - g a'‖ ≠ 1 :=
  separated_support_rows hg hm hb hind (Measure.ae_ae_of_ae_prod hsum) ha ha'

/-- The independent hue at a moving sum is recorded relative to a fixed translate `x`. -/
def Forced {κ : Type*} (c : ℂ → κ) (x : ℂ) (i : κ) := {z | c (x+z) = i}

private lemma forced_independent {κ : Type*} {c : ℂ → κ} {x : ℂ} {i : κ}
    (hp : ∀ z w, ‖z - w‖ = 1 → c z ≠ c w) : ∀ z ∈ Forced c x i, ∀ w ∈ Forced c x i, ‖z-w‖ ≠ 1 := by
  intro z hz w hw hdist
  exact hp (x + z) (x + w) (by simpa using hdist) (hz.trans hw.symm)

/-- Principal angular window (in particular `W = Ioc (-π) π`). No pointwise
product constraint at dependent angles and no continuity of the coloring is assumed. -/
theorem window_separation {W : Set ℝ} (hW : MeasurableSet W) {A B : Set ℝ}
    (hA : NullMeasurableSet A (volume.restrict W)) (hB : NullMeasurableSet B (volume.restrict W)) (hb : 0 < (volume.restrict W) B)
    {κ : Type*} {c : ℂ → κ} {x : ℂ} {i : κ} (hp : ∀ z w, ‖z-w‖ = 1 → c z ≠ c w)
    (hs : ∀ᵐ p ∂(volume.restrict W).prod (volume.restrict W),
      p.1 ∈ A → p.2 ∈ B → c (x + (u p.1 + u p.2)) = i)
    {a a' : ℝ} (ha : a ∈ ((volume.restrict W).restrict A).support)
    (ha' : a' ∈ ((volume.restrict W).restrict A).support) : ‖u a - u a'‖ ≠ 1 := by
  let m : Measure ℝ := volume.restrict W
  have hbe : m.restrict B = volume.restrict (B ∩ W) := Measure.restrict_restrict₀' hW.nullMeasurableSet
  have hbm := (nullMeasurableSet_restrict hW.nullMeasurableSet).mp hB
  have hpos : 0 < volume (B ∩ W) := by simpa only [Measure.restrict_apply' hW] using hb
  refine separated_support_rows (contDiff_u (n := 1)).continuous hbm hpos
    (forced_independent (x := x) (i := i) hp) ?_ ha ha'
  rw [← hbe]
  have hrow := Measure.ae_ae_of_ae_prod hs
  apply (ae_restrict_iff'₀ hA).mpr
  filter_upwards [hrow] with a haa haA
  exact (ae_restrict_iff'₀ hB).mpr (haa.mono (fun t ht htB ↦ ht haA htB))

/-- The normalized-Haar circle version. For the principal turn take `hmp := R16Mask.exp_mp μ`
with `K = ENNReal.ofReal (2*π)`. The only role of normalization is to transfer positivity
and a.e. facts from the angular window. -/
theorem circle_separation [MeasurableSpace Circle] {μ : Measure Circle} [SFinite μ]
    {K : ℝ≥0∞} (hK : K ≠ 0) {W : Set ℝ} (hW : MeasurableSet W)
    (hmp : MeasurePreserving Circle.exp (volume.restrict W) (K • μ))
    {A B : Set Circle} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) (hb : 0 < μ B)
    {κ : Type*} {c : ℂ → κ} {x : ℂ} {i : κ} (hp : ∀ z w, ‖z-w‖ = 1 → c z ≠ c w)
    (hs : ∀ᵐ p ∂μ.prod μ, p.1 ∈ A → p.2 ∈ B → c (x + ((p.1:ℂ) + (p.2:ℂ))) = i)
    {a a' : Circle} (ha : a ∈ (μ.restrict A).support) (ha' : a' ∈ (μ.restrict A).support) :
    ‖(a:ℂ) - (a':ℂ)‖ ≠ 1 := by
  let V := Circle.exp ⁻¹' B
  have hV : NullMeasurableSet V (volume.restrict W) := (hB.smul_measure K).preimage hmp.quasiMeasurePreserving
  have hm := (nullMeasurableSet_restrict hW.nullMeasurableSet).mp hV
  have hVe : (volume.restrict W) V = K * μ B := hmp.measure_preimage (hB.smul_measure K)
  rw [Measure.restrict_apply' hW] at hVe
  have hv : 0 < volume (V ∩ W) := hVe ▸ pos_iff_ne_zero.mpr (mul_ne_zero hK hb.ne')
  refine separated_support_rows (g := ((↑) : Circle → ℂ)) (μ := μ.restrict A) continuous_subtype_val hm hv (forced_independent (x := x) (i := i) hp) ?_ ha ha'
  have hbe : (volume.restrict W).restrict V = volume.restrict (V ∩ W) :=
    Measure.restrict_restrict₀' hW.nullMeasurableSet
  rw [← hbe, ae_restrict_iff'₀ hA]
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with a hrow haA
  refine (ae_restrict_iff'₀ hV).mpr ?_
  filter_upwards [hmp.quasiMeasurePreserving.tendsto_ae (Measure.ae_smul_measure hrow K)] with t ht htB
  exact ht haA htB

theorem norm_self_sub_rot (a : Circle) :
    ‖(a:ℂ) - ((Circle.exp (Real.pi/3) * a : Circle) : ℂ)‖ = 1 := by
  let b := u (Real.pi/3)
  have hc : Complex.normSq (1-b) = 1 := by
    rw [Complex.normSq_sub]
    simp [b, Complex.normSq_eq_norm_sq, Real.cos_pi_div_three]
  have hd : ‖1-b‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hc
    nlinarith [norm_nonneg (1-b)]
  change ‖(a:ℂ) - b*a‖=1
  rw [← one_sub_mul, norm_mul, hd, Circle.norm_coe, mul_one]

theorem angle_norm_self_sub_rot (a : ℝ) : ‖u a - u (a+Real.pi/3)‖ = 1 := by
  change ‖((Circle.exp a : Circle) : ℂ) - ((Circle.exp (a + Real.pi/3) : Circle) : ℂ)‖ = 1
  rw [Circle.exp_add, mul_comm]
  exact norm_self_sub_rot _

end HNSelf15
