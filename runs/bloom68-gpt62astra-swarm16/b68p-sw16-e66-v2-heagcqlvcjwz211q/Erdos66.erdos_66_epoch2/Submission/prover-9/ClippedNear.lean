import Submission.NearClipMass
import Submission.E66Concentration

/-! # Concentration after clipping classes of independent raw contexts -/
namespace Erdos66.ClippedNear
open Erdos66.Clip Erdos66.NearMass Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {U L : Type*} [DecidableEq L] {K : U → Type*}
  [∀ u, MeasurableSpace (K u)] [∀ u, MeasurableSingletonClass (K u)] [∀ u, Finite (K u)]
  (p : (u : U) → Measure (K u)) [∀ u, IsProbabilityMeasure (p u)]
  (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
  (τ : L → L) (hτ : Function.Involutive τ) (E : (u v : U) → K u → K v → ℝ)

local notation "P" => Measure.infinitePi p

noncomputable abbrev block (g : ↥(orbits τ s cl)) (ω : (u : U) → K u) :=
  edges E (grouped C s cl born g.val ω) ω

lemma measurable_block (g : ↥(orbits τ s cl)) : Measurable (block C s cl born τ E g) := by
  classical
  apply measurable_of_support (s := s.filter (fun u ↦ cl u ∈ g.val))
  simpa only [coe_filter] using group_dependsOn C s cl born g.val E

lemma range_block {W : ℝ} (hW : 0 ≤ W) (h0 : ∀ u v x y, 0 ≤ E u v x y)
    (hE : ∀ u v x y, E u v x y ≤ W) (g : ↥(orbits τ s cl)) (ω : (u : U) → K u) :
    block C s cl born τ E g ω ∈ Set.Icc 0 (4*(C:ℝ)^2*W) := by
  obtain ⟨u,hu,he⟩ := mem_image.mp g.property
  apply And.intro (edges_nonneg h0 _ _)
  apply edges_cap_le _ hW hE ω
  rw [←he]; exact pair_card ..

lemma count_eq_sum_blocks (ω : (u : U) → K u) :
    NearMass.count C s cl born τ E ω = ∑ g, block C s cl born τ E g ω := by
  classical
  unfold NearMass.count
  rw [←sum_attach (orbits τ s cl) (fun g ↦ edges E (grouped C s cl born g ω) ω)]
  rfl

lemma integral_eq_sum_blocks {W : ℝ} (hW : 0 ≤ W) (h0 : ∀ u v x y, 0 ≤ E u v x y)
    (hE : ∀ u v x y, E u v x y ≤ W) :
    ∫ ω, NearMass.count C s cl born τ E ω ∂P = ∑ g, ∫ ω, block C s cl born τ E g ω ∂P := by
  classical
  simp_rw [count_eq_sum_blocks]
  apply integral_finsetSum
  intro g _
  apply Integrable.of_bound (measurable_block _ _ _ _ _ _ g).aestronglyMeasurable (4*(C:ℝ)^2*W)
  exact ae_of_all _ fun ω ↦ by
    obtain ⟨h,b⟩ := range_block C s cl born τ E hW h0 hE g ω
    rwa [Real.norm_of_nonneg h]

include hτ in
lemma integral_count_le (hc : ∀ u v x y, E u v x y ≠ 0 → cl v = τ (cl u))
    {W : ℝ} (hW : 0 ≤ W) (h0 : ∀ u v x y, 0 ≤ E u v x y)
    (hE : ∀ u v x y, E u v x y ≤ W) :
    (∫ ω, NearMass.count C s cl born τ E ω ∂P) ≤ ∫ ω, raw s born E ω ∂P := by
  have hb := raw_bound s born E hW hE
  have hc' := count_le_raw C s cl born τ hτ E h0 hc
  apply integral_mono _ _ hc'
  · apply Integrable.of_bound (measurable_count ..).aestronglyMeasurable ((s.card:ℝ)^2*W)
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (count_nonneg C s cl born τ E h0 ω)]; exact (hc' ω).trans (hb ω)
  · apply Integrable.of_bound (measurable_raw s cl born τ hτ E hc).aestronglyMeasurable ((s.card:ℝ)^2*W)
    exact ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (show 0 ≤ raw s born E ω from edges_nonneg h0 _ _)]; exact hb ω

include hτ in
/-- Uniform, quantitative, two-sided concentration of the raw light-edge count on the
global non-overflow event, centered at the mean of the *unclipped* count. -/
theorem light_tail (hC : 0 < C) {W : ℝ} (hW : 0 < W) (h0 : ∀ u v x y, 0 ≤ E u v x y)
    (hE : ∀ u v x y, E u v x y ≤ W) (hc : ∀ u v x y, E u v x y ≠ 0 → cl v = τ (cl u))
    {D η : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hm : (∫ ω, raw s born E ω ∂P) ≤ D) :
    (Measure.infinitePi p).real {ω | ω ∉ bad C s cl born ∧
      η*D + (s.card:ℝ)^2*W*(Measure.infinitePi p).real (bad C s cl born) ≤ |raw s born E ω - ∫ a, raw s born E a ∂P|} ≤
        2 * Real.exp (-(η^2*D) / (4*(4*(C:ℝ)^2*W))) := by
  classical
  let X := block C s cl born τ E
  let m := ∫ ω, NearMass.count C s cl born τ E ω ∂P
  let I := ∫ ω, raw s born E ω ∂P
  let loss := (s.card:ℝ)^2 * W * (Measure.infinitePi p).real (bad C s cl born)
  let k := 4*(C:ℝ)^2*W
  have hI : m ≤ D := (integral_count_le p C s cl born τ hτ E hc hW.le h0 hE).trans hm
  have hrs := mean_loss C s cl born τ hτ E p hW.le h0 hE hc
  have hkm : 0 < k := by dsimp [k]; positivity
  have range : ∀ i ∈ univ, ∀ ω, X i ω ∈ Set.Icc 0 k := fun i _ ↦ range_block C s cl born τ E hW.le h0 hE i
  have hmean : (∑ i, ∫ ω, X i ω ∂P) = m := (integral_eq_sum_blocks p C s cl born τ E hW.le h0 hE).symm
  have hi : iIndepFun X P := indep_orbit_sums p C s cl born τ hτ E
  have hm' : ∀ i, Measurable (X i) := measurable_block C s cl born τ E
  have Up := Concentration.upper hi hm' univ hkm range hD hη hη1 hI hmean
  have Lo := Concentration.lower hi hm' univ hkm range hD hη hη1 hI hmean
  let high := {ω | m+η*D ≤ ∑ i, X i ω}
  let low := {ω | (∑ i, X i ω) ≤ m-η*D}
  apply (measureReal_mono (s₂ := high ∪ low) ?_).trans
  · exact (measureReal_union_le ..).trans ((add_le_add Up Lo).trans_eq (two_mul _).symm)
  · rintro ω ⟨hw,hd⟩
    change η*D+loss ≤ |raw s born E ω - I| at hd
    change |m - I| ≤ loss at hrs
    rw [←count_eq_of_good C s cl born τ hτ E hc hw,count_eq_sum_blocks] at hd
    have hZ : η*D ≤ |(∑ i, X i ω)-m| := by
      have := abs_sub_le (∑ i, X i ω) m I
      linarith
    rcases le_abs.mp hZ with h|h
    · exact Or.inl (by change _ ≤ ∑ i, X i ω; linarith)
    · exact Or.inr (by change (∑ i, X i ω) ≤ _; linarith)

include hτ in
/-- Heavy-edge upper tail on the non-overflow event. -/
theorem heavy_tail (hC : 0 < C) {W : ℝ} (hW : 0 < W) (h0 : ∀ u v x y, 0 ≤ E u v x y)
    (hE : ∀ u v x y, E u v x y ≤ W) (hc : ∀ u v x y, E u v x y ≠ 0 → cl v = τ (cl u))
    {m V : ℝ} (hm₀ : 0 < m) (hmV : m ≤ V) (hm : (∫ ω, raw s born E ω ∂P) ≤ m) :
    (Measure.infinitePi p).real {ω | ω ∉ bad C s cl born ∧ V ≤ raw s born E ω} ≤
        Real.exp (-(V/(4*(C:ℝ)^2*W)) * (Real.log (V/m)-1)) := by
  classical
  let X := block C s cl born τ E
  have kpos : 0 < 4*(C:ℝ)^2*W := by positivity
  have hi : iIndepFun X P := indep_orbit_sums p C s cl born τ hτ E
  have hh : (∑ i, ∫ ω, X i ω ∂P) ≤ m := by
    rw [←integral_eq_sum_blocks p C s cl born τ E hW.le h0 hE]
    exact (integral_count_le p C s cl born τ hτ E hc hW.le h0 hE).trans hm
  apply (measureReal_mono (s₂ := {ω | V ≤ ∑ i, X i ω}) ?_).trans
    (Concentration.rareUpper hi (measurable_block C s cl born τ E) univ kpos
      (fun i _ ↦ range_block C s cl born τ E hW.le h0 hE i) hm₀ hmV hh)
  rintro ω ⟨hw,h⟩
  rw [←count_eq_of_good C s cl born τ hτ E hc hw, count_eq_sum_blocks] at h
  exact h

end Erdos66.ClippedNear
