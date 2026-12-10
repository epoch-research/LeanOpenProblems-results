import Mathlib
import Submission.HN8.Sections

/-! A small-scale diameter bound for connected heavy components of a measurable
unit-distance-independent color in the plane.  Measurability here is Lebesgue
(null) measurability, not necessarily Borel measurability. -/

namespace HNWidth
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

/-- Normalized mass of a hue on a closed ball. -/
noncomputable def mass (S : Set ℂ) (x : ℂ) (r : ℝ) : ℝ :=
  volume.real (S ∩ closedBall x r) / volume.real (closedBall x r)

def UnitIndependent (S : Set ℂ) : Prop := ∀ ⦃x y : ℂ⦄, x ∈ S → y ∈ S → dist x y ≠ 1

private theorem cB_fin (x : ℂ) (r : ℝ) : volume (closedBall x r) ≠ ∞ :=
  measure_closedBall_lt_top.ne

/-- The translated masses at a unit displacement are disjoint. -/
theorem mass_add_le_one {S : Set ℂ} (hS : NullMeasurableSet S volume)
    (hi : UnitIndependent S) {x y : ℂ} (h : dist x y = 1) {r : ℝ} (hr : 0 < r) :
    mass S x r + mass S y r ≤ 1 := by
  let D := S ∩ closedBall x r
  let T := (fun u : ℂ ↦ (y-x) + u) ⁻¹' (S ∩ closedBall y r)
  have Tsub : T ⊆ closedBall x r := by
    simp [T, preimage_add_closedBall]
  have Dsub : D ⊆ closedBall x r := inter_subset_right
  have dis : Disjoint T D := by
    rw [Set.disjoint_left]
    intro u hT hD
    have hne := hi hD.1 hT.1
    exact hne (by simpa [dist_eq_norm, norm_sub_rev] using h)
  have hT : volume.real T = volume.real (S ∩ closedBall y r) := by
    simp only [T, measureReal_def, measure_preimage_add]
  have hu : volume.real T + volume.real D ≤ volume.real (closedBall x r) := by
    rw [← measureReal_union₀ (hS.inter (isClosed_closedBall.measurableSet.nullMeasurableSet))
      dis.aedisjoint (measure_ne_top_of_subset Tsub (cB_fin x r))
      (measure_ne_top_of_subset Dsub (cB_fin x r))]
    exact measureReal_mono (union_subset Tsub Dsub) (cB_fin x r)
  have hvol : volume.real (closedBall y r) = volume.real (closedBall x r) := by
    rw [Measure.addHaar_real_closedBall_center volume y, Measure.addHaar_real_closedBall_center volume x]
  have hpos : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' (cB_fin x r)
  rw [mass, mass, hvol, ← add_div, div_le_one hpos, ← hT]
  simpa [add_comm, D] using hu

/-- A.e. point of a color is a density-one point for its normalized masses. -/
theorem ae_density (S : Set ℂ) : ∀ᵐ x ∂volume.restrict S, Tendsto (mass S x) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume S] with x hx
  change Tendsto (fun r : ℝ ↦ volume.real (S ∩ closedBall x r) / volume.real (closedBall x r)) _ _
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, measureReal_def] using
    (ENNReal.tendsto_toReal (a := 1) (by simp)).comp hx

/-- For shrinking radii, preconnected sets made of heavy points cannot extend
uniformly farther than one unit from a converging sequence of their own points. -/
theorem no_long_sequence {S : Set ℂ} (hS : NullMeasurableSet S volume) (hi : UnitIndependent S)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {η L : ℝ} (hη : 0 < η) (hL : 1 < L)
    (K : ℕ → Set ℂ) (hK : ∀ n, IsPreconnected (K n))
    (hm : ∀ n, ∀ z ∈ K n, η ≤ mass S z (r n)) {a b : ℕ → ℂ} (ha : ∀ n, a n ∈ K n)
    (hb : ∀ n, b n ∈ K n) {x : ℂ} (hx : Tendsto a atTop (𝓝 x))
    (hd : ∀ n, L ≤ dist (a n) (b n)) : False := by
  let R := min 1 (L-1) / 4
  have hR : 0 < R := div_pos (lt_min zero_lt_one (sub_pos.mpr hL)) (by norm_num)
  have hR₁ : 2*R < 1 := by have := min_le_left 1 (L-1); dsimp [R]; linarith
  have hR₂ : 2*R < L - 1 := by have := min_le_right 1 (L-1); dsimp [R]; linarith
  have limm (y : ℂ) (hy : y ∈ ball x R) : ∀ᶠ n in atTop, mass S y (r n) ≤ 1-η := by
    filter_upwards [Metric.tendsto_nhds.mp hx R hR, tendsto_nhdsWithin_iff.mp hr |>.2] with n hn hrn
    have hnear : dist (a n) y < 2*R := by
      linarith [dist_triangle_right (a n) y x, mem_ball.mp hy]
    have hfar : 1 ≤ dist (b n) y := by
      linarith [dist_triangle_right (a n) (b n) y, hd n]
    obtain ⟨z, hz, hzy⟩ := (hK n).intermediate_value (ha n) (hb n)
      (f := fun p ↦ dist p y) (continuous_id.dist continuous_const).continuousOn
      (show (1 : ℝ) ∈ Icc (dist (a n) y) (dist (b n) y) from ⟨by linarith, hfar⟩)
    have := mass_add_le_one hS hi hzy (show 0 < r n from hrn)
    linarith [hm n z hz]
  have hnull : volume (S ∩ ball x R) = 0 := by
    by_contra hpos
    have hA := (ae_density S).filter_mono (ae_mono (volume.restrict_mono_set
      (inter_subset_left (s := S) (t := ball x R))))
    obtain ⟨y, hy, hlim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hA
    have := le_of_tendsto (hlim.comp hr) (limm y hy.2)
    linarith
  obtain ⟨n, hn, hrn⟩ := ((Metric.tendsto_nhds.mp hx (R/2) (half_pos hR)).and
    ((tendsto_nhdsWithin_iff.mp hr).1.eventually_lt_const (half_pos hR))).exists
  have hsub : closedBall (a n) (r n) ⊆ ball x R := closedBall_subset_ball' (by linarith)
  have hnull' := measure_mono_null (Set.inter_subset_inter_right S hsub) hnull
  have hh := hm n _ (ha n)
  simp [mass, measureReal_def, hnull'] at hh
  linarith

/-- Uniform small-scale diameter bound. Here only the starting endpoint has to
lie in a fixed compact set: the connected sets themselves may roam the plane. -/
theorem eventually_width {S : Set ℂ} (hS : NullMeasurableSet S volume) (hi : UnitIndependent S)
    {Q : Set ℂ} (hQ : IsCompact Q) {η L : ℝ} (hη : 0 < η) (hL : 1 < L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ K : Set ℂ, IsPreconnected K → (∀ z ∈ K, η ≤ mass S z r) →
      ∀ a ∈ K, a ∈ Q → ∀ b ∈ K, dist a b < L := by
  by_contra hn
  rw [Filter.not_eventually] at hn
  obtain ⟨r,hr,hbad⟩ := exists_seq_forall_of_frequently hn
  push Not at hbad
  choose K hK hm a ha haQ b hb hdist using hbad
  obtain ⟨x,_,φ,hφ,hx⟩ := hQ.tendsto_subseq haQ
  exact no_long_sequence hS hi (hr.comp hφ.tendsto_atTop) hη hL (K ∘ φ)
    (fun n ↦ hK (φ n)) (fun n ↦ hm (φ n)) (fun n ↦ ha (φ n)) (fun n ↦ hb (φ n))
    hx (fun n ↦ hdist (φ n))

end HNWidth
