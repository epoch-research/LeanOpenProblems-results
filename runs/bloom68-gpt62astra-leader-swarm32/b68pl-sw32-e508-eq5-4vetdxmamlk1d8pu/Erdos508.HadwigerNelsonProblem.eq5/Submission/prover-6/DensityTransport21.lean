import Mathlib

/-! # Density-point collisions under uniformly locally bi-Lipschitz maps -/

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal

namespace HN.DensityTransport

/-- On a real interval (or any subset), a double-Lipschitz inverse costs a factor of two in
Lebesgue outer measure. No measurability assumptions on the subsets or global extension needed. -/
theorem measure_le_twice_image {S A : Set ℝ} (f : ℝ → ℝ)
    (hint : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ 2 * |f x - f y|) (hAS : A ⊆ S) :
    volume A ≤ 2 * volume (f '' A) := by
  classical
  have hin : InjOn f S := by
    intro x hx y hy hf
    have h := hint x hx y hy
    rw [hf,sub_self,abs_zero,mul_zero,abs_nonpos_iff] at h
    exact sub_eq_zero.mp h
  let g := Function.invFunOn f S
  have hL : LipschitzOnWith 2 g (f '' A) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa only [g,Real.dist_eq,hin.leftInvOn_invFunOn (hAS hx), hin.leftInvOn_invFunOn (hAS hy), NNReal.coe_ofNat] using hint x (hAS hx) y (hAS hy)
  have h := hL.hausdorffMeasure_image_le (d:=1) (by norm_num)
  simpa [hausdorffMeasure_real, g, hin.invFunOn_image hAS] using h

/-- The usual Lebesgue density of A at a real point, measured in symmetric intervals. -/
def HasDensity (A : Set ℝ) (x D : ℝ) :=
  Tendsto (fun r : ℝ => (volume (A ∩ closedBall x r)).toReal / (2*r)) (𝓝[>] 0) (𝓝 D)

/-- At almost every real point the density of every given Borel set is its indicator. -/
theorem ae_density (A : Set ℝ) (hA : MeasurableSet A) :
    ∀ᵐ x : ℝ, HasDensity A x (A.indicator 1 x) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hA] with x hx
  have hI : A.indicator (1 : ℝ → ℝ≥0∞) x ≠ ⊤ := by by_cases h : x∈A <;> simp [h]
  have h := (ENNReal.continuousAt_toReal hI).tendsto.comp hx
  unfold HasDensity
  have hI' : (A.indicator (1 : ℝ → ℝ≥0∞) x).toReal = A.indicator 1 x := by
    by_cases hc : x ∈ A <;> simp [hc]
  rw [hI'] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp [ENNReal.toReal_div, Real.volume_closedBall, hr.le]

/-- A family of local maps reaching y arbitrarily closely from x, with uniform forward and
inverse Lipschitz constants 2, and carrying A into B almost everywhere, cannot join a density-one
point of A to a density-zero point of B. -/
theorem no_dense_hit {A B S : Set ℝ} {x y : ℝ} (hA : HasDensity A x 1)
    (hB : HasDensity B y 0) (hS : S ∈ 𝓝 x)
    (hreach : ∀ r : ℝ, 0<r → ∃ f : ℝ → ℝ, dist (f x) y ≤ r ∧
      (∀ u∈S, ∀ v∈S, |u-v| ≤ 2*|f u - f v| ∧ |f u - f v| ≤ 2*|u-v|) ∧
      (∀ᵐ z : ℝ, z ∈ A ∩ S → f z ∈ B)) : False := by
  obtain ⟨ε,hε,hεS⟩ := Metric.mem_nhds_iff.mp hS
  have h3 : Tendsto (fun r : ℝ => 3*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (by simpa [Pi.mul_def] using (continuous_const (y := (3:ℝ)) |>.mul continuous_id).tendsto (0:ℝ) : Tendsto (fun r : ℝ => 3*r) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r); exact mul_pos (by norm_num) hr
  have ha : ∀ᶠ r in 𝓝[>] (0:ℝ), (1/2:ℝ) < (volume (A ∩ closedBall x r)).toReal/(2*r) := hA.eventually (lt_mem_nhds (by norm_num))
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), (volume (B ∩ closedBall y (3*r))).toReal/(2*(3*r)) < (1/16:ℝ) := (hB.comp h3).eventually (gt_mem_nhds (by norm_num))
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hsm : ∀ᶠ r in 𝓝[>] (0:ℝ), r < ε := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)
  obtain ⟨r,hrA,hrB,hr,hrε⟩ := (ha.and (hb.and (hpos.and hsm))).exists
  obtain ⟨f,hfy,hlip,hfAB⟩ := hreach r hr
  have hI : closedBall x r ⊆ S := (Metric.closedBall_subset_ball hrε).trans hεS
  have hxs := hI (mem_closedBall_self hr.le)
  let L := A ∩ closedBall x r
  let D := L ∩ f ⁻¹' B
  have hEL : D =ᵐ[volume] L := by
    filter_upwards [hfAB] with z hz
    apply propext
    exact ⟨fun h => h.1, fun (h : z∈L) => ⟨h, hz ⟨h.1,hI h.2⟩⟩⟩
  have hfD : f '' D ⊆ B ∩ closedBall y (3*r) := by
    rintro _ ⟨z,hz,rfl⟩
    have hdx : dist z x ≤ r := hz.1.2
    have hdf : dist (f z) (f x) ≤ 2*dist z x := (hlip z (hI hz.1.2) x hxs).2
    refine ⟨hz.2, (dist_triangle _ (f x) _).trans ?_⟩
    linarith
  have hMD := (measure_le_twice_image f (fun u hu v hv => (hlip u hu v hv).1) (fun u hu => hI (show u∈D from hu).1.2)).trans (mul_le_mul_of_nonneg_left (measure_mono hfD) (by positivity : (0:ℝ≥0∞) ≤ 2))
  rw [measure_congr hEL] at hMD
  have hfin : volume (B ∩ closedBall y (3*r)) < ⊤ := (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top
  have hre := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin.ne) hMD
  rw [ENNReal.toReal_mul] at hre
  norm_num at hre
  have hAl := (lt_div_iff₀ (by positivity)).mp hrA
  have hBu := (div_lt_iff₀ (by positivity)).mp hrB
  change (volume (A ∩ closedBall x r)).toReal ≤ _ at hre
  linarith

/-- Pull back an almost-everywhere condition by the same locally inverse-Lipschitz branch. -/
theorem ae_on_comp {S : Set ℝ} {f : ℝ → ℝ}
    (hint : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ 2 * |f x - f y|)
    {P : ℝ → Prop} (hP : ∀ᵐ v, P v) : ∀ᵐ u, u∈S → P (f u) := by
  rw [ae_iff] at hP ⊢
  let D := {x : ℝ | ¬ (x ∈ S → P (f x))}
  have hS : D ⊆ S := by intro x hx; by_contra hn; exact hx (by simp [hn])
  have H := measure_le_twice_image f hint hS
  have hI : f '' D ⊆ {x | ¬ P x} := by rintro _ ⟨x,hx,rfl⟩ h; exact hx (fun _ => h)
  have h0 := measure_mono_null hI hP
  change volume D = 0
  simpa [h0] using H

/-- A countably-valued real-line profile preserved by local uniformly bi-Lipschitz approximate
transports between any two nearby points is constant almost everywhere.  In the shell argument
one obtains the transports from overlapping unit circles centered at dense good sites. -/
theorem ae_const_of_local_transports {ι : Type*} [Countable ι] (g : ℝ → ι)
    (hm : ∀i, MeasurableSet {u | g u = i})
    (htrans : ∀ w : ℝ, ∃ S ∈ 𝓝 w, IsOpen S ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀r : ℝ, 0 < r → ∃ f : ℝ → ℝ, dist (f x) y ≤ r ∧
        (∀ u∈S, ∀ v∈S, |u-v| ≤ 2*|f u - f v| ∧ |f u - f v| ≤ 2*|u-v|) ∧
        (∀ᵐ z : ℝ, z ∈ S → g z = g (f z))) :
    ∃ i, ∀ᵐ z : ℝ, g z = i := by
  classical
  let D := {z : ℝ | ∀ i, HasDensity {t | g t = i} z (({t | g t = i}:Set ℝ).indicator 1 z)}
  have hD : ∀ᵐ z : ℝ, z ∈ D := ae_all_iff.mpr (fun i => ae_density _ (hm i))
  have hd : Dense D := volume.dense_of_ae hD
  let V := fun i : ι => {x : ℝ | ∀ᶠ t in 𝓝 x, t∈D → g t = i}
  have hO : ∀ i, IsOpen (V i) := fun _ => isOpen_setOfPred_eventually_nhds
  have hsep {x i j} (hi : x∈V i) (hj : x∈V j) : i = j := by
    have h : ∀ᶠ t in 𝓝 x, (t∈D → g t = i) ∧ (t∈D → g t = j) := Filter.Eventually.and hi hj
    obtain ⟨t,ht,H⟩ := hd.inter_nhds_nonempty h
    exact (H.1 ht).symm.trans (H.2 ht)
  have hc (w : ℝ) : ∃ i, w ∈ V i := by
    obtain ⟨S,hwS,hoS,ht⟩ := htrans w
    obtain ⟨x,hxD,hxS⟩ := hd.inter_nhds_nonempty hwS
    refine ⟨g x, Filter.mem_of_superset hwS ?_⟩
    intro y hyS hyD
    by_contra hdiff
    apply no_dense_hit (A:={z|g z=g x}) (B:={z|g z=g x}) (x:=x) (y:=y) (S:=S)
    · simpa using hxD (g x)
    · simpa [hdiff] using hyD (g x)
    · exact hoS.mem_nhds hxS
    · intro r hr
      obtain ⟨f,hf,L,he⟩ := ht x hxS y hyS r hr
      refine ⟨f,hf,L,?_⟩
      filter_upwards [he] with z hz h
      exact (hz h.2).symm.trans h.1
  obtain ⟨i,hi⟩ := hc 0
  have hcl : IsClosed (V i) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨j,hj⟩ := hc x
    filter_upwards [(hO j).mem_nhds hj] with t ht hi'
    exact hx (hsep ht hi' ▸ hj)
  have hfull : V i = univ := IsClopen.eq_univ ⟨hcl,hO _⟩ ⟨0,hi⟩
  refine ⟨i, hD.mono fun z hz => ?_⟩
  have hzi : z∈V i := by rw [hfull]; trivial
  exact Filter.Eventually.self_of_nhds hzi hz

end HN.DensityTransport
#print axioms HN.DensityTransport.ae_const_of_local_transports
