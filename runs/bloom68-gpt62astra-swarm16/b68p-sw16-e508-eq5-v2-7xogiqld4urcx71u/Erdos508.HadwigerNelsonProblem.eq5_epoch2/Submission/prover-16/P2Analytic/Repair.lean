import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Filter.Ultrafilter.Basic
import Submission.HNTemp.LocalIntegral

/-!
# Repairing an almost-everywhere proper plane coloring

A countable dense family of unit shifts suffices. Steinhaus's theorem extends the
almost-everywhere exclusion to each unit shift. We can then make the coloring proper
everywhere by taking the limit of small translations along a single ultrafilter containing
the sets of density one at zero. Lebesgue differentiation gives agreement almost everywhere.
On any open subdomain, the same `densityColor` respects every a.e. palette restriction
at *every* point; `exists_relabel_proper_on_open` relabels into that palette.
-/

open Set Filter MeasureTheory Metric
open scoped Topology Pointwise ENNReal

noncomputable section
namespace P2Analytic

/-- If each shift in a countable dense set of unit directions is a.e. properly colored,
then the same is true of *each* unit direction, with a possibly direction-dependent null set. -/
theorem ae_ne_of_dense_directions {k : ℕ} (f : ℂ → Fin k) (hf : Measurable f)
    (g : ℕ → Circle) (hgood : DenseRange g)
    (hg : ∀ n, ∀ᵐ x ∂(volume : Measure ℂ), f x ≠ f (x + (g n : ℂ))) :
    ∀ u : Circle, ∀ᵐ x ∂(volume : Measure ℂ), f x ≠ f (x + (u : ℂ)) := by
  intro u
  let G := ⋂ n, {x : ℂ | f x ≠ f (x + (g n : ℂ))}
  have hG : MeasurableSet G := MeasurableSet.iInter fun n ↦
    (measurableSet_eq_fun hf (hf.comp (measurable_add_const (g n : ℂ)))).compl
  have hGae : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ G := by
    simpa only [G, mem_iInter, mem_ofPred_eq] using ae_all_iff.mpr hg
  -- If the overlap at `u` for color `i` has positive measure even inside `G`,
  -- its difference set contains a whole neighborhood of zero.
  let A (i : Fin k) := G ∩ ({x : ℂ | f x = i} ∩ {x : ℂ | f (x + (u : ℂ)) = i})
  have hA (i : Fin k) : volume (A i) = 0 := by
    by_contra hpos
    have hm : MeasurableSet (A i) := hG.inter <| (measurableSet_eq_fun hf measurable_const).inter
      (measurableSet_eq_fun (hf.comp (measurable_add_const (u : ℂ))) measurable_const)
    have hsub := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (A i) hm (pos_iff_ne_zero.mpr hpos)
    have ht : Tendsto (fun v : Circle ↦ (v : ℂ) - (u : ℂ)) (𝓝 u) (𝓝 0) := by
      have hc : Continuous (fun v : Circle ↦ (v : ℂ) - (u : ℂ)) :=
        continuous_subtype_val.sub continuous_const
      exact hc.tendsto' _ _ (sub_self _)
    obtain ⟨n, hn⟩ := hgood.mem_nhds (ht hsub)
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp hn
    have hbG := mem_iInter.mp hb.1 n
    have heq : a + (u : ℂ) = b + (g n : ℂ) := by
      simpa only [add_comm b] using sub_eq_sub_iff_add_eq_add.mp hab
    exact hbG ((hb.2.1.trans ha.2.2.symm).trans (congrArg f heq))
  have hae : ∀ᵐ x ∂(volume : Measure ℂ), ∀ i, x ∉ A i :=
    ae_all_iff.mpr fun i ↦ measure_eq_zero_iff_ae_notMem.mp (hA i)
  filter_upwards [hGae, hae] with x hx hxi
  exact fun h ↦ hxi (f x) ⟨hx, rfl, h.symm⟩


/-- Relative volume in a closed ball (outer volume if `s` is not measurable). -/
private def ballFraction (s : Set ℂ) (x : ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume (s ∩ closedBall x r) / volume (closedBall x r)

/-- A set of translations is large if the complement has density zero at the origin. -/
private def densityFilter : Filter ℂ where
  sets := {s | Tendsto (ballFraction sᶜ 0) (𝓝[>] 0) (𝓝 0)}
  univ_sets := by
    change Tendsto (ballFraction (univ : Set ℂ)ᶜ 0) (𝓝[>] 0) (𝓝 0)
    exact tendsto_const_nhds.congr fun r ↦ by simp [ballFraction]
  sets_of_superset := by
    intro s t hs hst
    apply tendsto_nhds_bot_mono' hs
    exact fun r ↦ ENNReal.div_le_div_right
      (measure_mono (inter_subset_inter_left _ (compl_subset_compl.mpr hst))) _
  inter_sets := by
    intro s t hs ht
    have hadd := (show Tendsto (ballFraction sᶜ 0) (𝓝[>] 0) (𝓝 0) from hs).add ht
    rw [add_zero] at hadd
    refine tendsto_nhds_bot_mono' hadd fun r ↦ ?_
    simp only [ballFraction, compl_inter, union_inter_distrib_right, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right (measure_union_le _ _) _

private instance : densityFilter.NeBot := by
  refine ⟨fun h ↦ ?_⟩
  have hempty := empty_mem_iff_bot.mpr h
  change Tendsto (ballFraction (∅ : Set ℂ)ᶜ 0) (𝓝[>] 0) (𝓝 0) at hempty
  have hfull : ballFraction (∅ : Set ℂ)ᶜ 0 =ᶠ[𝓝[>] 0] fun _ ↦ 1 := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [ballFraction, compl_empty, univ_inter]
    exact ENNReal.div_self (measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  exact zero_ne_one (tendsto_nhds_unique_of_eventuallyEq hempty tendsto_const_nhds hfull)

/-- In particular, conull events are large for the density filter, even without measurability. -/
private theorem densityFilter_le_ae : densityFilter ≤ ae (volume : Measure ℂ) := by
  intro s hs
  change Tendsto (ballFraction sᶜ 0) (𝓝[>] 0) (𝓝 0)
  apply tendsto_const_nhds.congr
  intro r
  simp [ballFraction, measure_mono_null inter_subset_left (mem_ae_iff.mp hs)]

private theorem ballFraction_translate (s : Set ℂ) (x : ℂ) (r : ℝ) :
    ballFraction ((x + ·) ⁻¹' s) 0 r = ballFraction s x r := by
  have hball : (x + ·) ⁻¹' closedBall x r = closedBall 0 r := by
    simpa only [add_zero] using (isometry_add_left x).preimage_closedBall 0 r
  simp only [ballFraction, ← hball, ← preimage_inter, measure_preimage_add]

/-- At a.e. base point `x` the color at `x + t` is the color at `x` for a
large set of `t`. This is Lebesgue differentiation applied to complements of color classes. -/
private theorem ae_eventually_color {k : ℕ} (f : ℂ → Fin k) (hf : Measurable f) :
    ∀ᵐ x ∂(volume : Measure ℂ), ∀ᶠ t in densityFilter, f (x + t) = f x := by
  let S (i : Fin k) := {x : ℂ | f x ≠ i}
  have hD (i : Fin k) : ∀ᵐ x ∂(volume : Measure ℂ),
      Tendsto (ballFraction (S i) x) (𝓝[>] 0) (𝓝 ((S i).indicator 1 x)) :=
    Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume
      (measurableSet_eq_fun hf measurable_const).compl
  filter_upwards [ae_all_iff.mpr hD] with x hx
  have hx' := hx (f x)
  rw [indicator_of_notMem (show x ∉ S (f x) from fun h ↦ h rfl)] at hx'
  change Tendsto (ballFraction ((x + ·) ⁻¹' S (f x)) 0) (𝓝[>] 0) (𝓝 0)
  exact hx'.congr fun r ↦ (ballFraction_translate _ _ r).symm

/-! ### One common density-ultrafilter representative -/

private def densityU : Ultrafilter ℂ := Ultrafilter.of densityFilter

private theorem eventually_add_of_ae {p : ℂ → Prop} (h : ∀ᵐ z ∂(volume : Measure ℂ), p z)
    (x : ℂ) : ∀ᶠ t in densityU, p (x + t) :=
  ((measurePreserving_add_left volume x).quasiMeasurePreserving.tendsto_ae.eventually h).filter_mono
    ((Ultrafilter.of_le _).trans densityFilter_le_ae)

private theorem exists_densityHue {k : ℕ} (f : ℂ → Fin k) (x : ℂ) :
    ∃ i, ∀ᶠ t in densityU, f (x + t) = i :=
  Ultrafilter.eventually_exists_iff.mp (.of_forall fun t ↦ ⟨f (x + t), rfl⟩)

/-- Color selected by small translations along a single ultrafilter extending the filter
of sets of density one at zero. The ultrafilter is the same for all sites and colorings. -/
def densityColor {k : ℕ} (f : ℂ → Fin k) (x : ℂ) : Fin k := (exists_densityHue f x).choose

private theorem eventually_densityColor {k : ℕ} (f : ℂ → Fin k) (x : ℂ) :
    ∀ᶠ t in densityU, f (x + t) = densityColor f x := (exists_densityHue f x).choose_spec

/-- The density coloring agrees a.e. even with an a.e.-measurable input. -/
theorem densityColor_ae_eq {k : ℕ} (f : ℂ → Fin k) (hf : AEMeasurable f volume) :
    densityColor f =ᵐ[volume] f := by
  filter_upwards [ae_eventually_color _ hf.measurable_mk, hf.ae_eq_mk] with x hx heq
  have h₁ := eventually_densityColor f x
  have h₂ := eventually_add_of_ae hf.ae_eq_mk x
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht₃⟩ :=
    ((h₁.and h₂).and (hx.filter_mono (Ultrafilter.of_le _))).exists
  exact ht₁.symm.trans (ht₂.trans (ht₃.trans heq.symm))

private theorem densityColor_ne_of_eventually {k : ℕ} {f : ℂ → Fin k} {x y : ℂ}
    (h : ∀ᶠ t in densityU, f (x + t) ≠ f (y + t)) : densityColor f x ≠ densityColor f y := by
  obtain ⟨t, ⟨hx, hy⟩, hne⟩ :=
    (((eventually_densityColor f x).and (eventually_densityColor f y)).and h).exists
  simpa only [hx, hy] using hne

/-- The *same* density coloring separates every unit edge given per-direction a.e. exclusion. -/
theorem densityColor_proper_of_ae_directions {k : ℕ} (f : ℂ → Fin k)
    (hall : ∀ u : Circle, ∀ᵐ x ∂(volume : Measure ℂ), f x ≠ f (x + (u : ℂ))) :
    ∀ x y : ℂ, ‖x - y‖ = 1 → densityColor f x ≠ densityColor f y := by
  intro x y he
  let u : Circle := ⟨y - x, mem_sphere_zero_iff_norm.mpr ((norm_sub_rev _ _).trans he)⟩
  have hxy : x + (u : ℂ) = y := add_sub_cancel _ _
  apply densityColor_ne_of_eventually
  simpa only [add_right_comm x _ (u : ℂ), hxy] using eventually_add_of_ae (hall u) x

/-- Repair a measurable finite coloring from per-direction a.e. exclusions for all unit shifts.
There is no assumption of a common conull set for those (uncountably many) shifts. -/
theorem repair_of_ae_directions {k : ℕ} (f : ℂ → Fin k) (hf : Measurable f)
    (hall : ∀ u : Circle, ∀ᵐ x ∂(volume : Measure ℂ), f x ≠ f (x + (u : ℂ))) :
    ∃ f' : ℂ → Fin k, (∀ x y : ℂ, ‖x - y‖ = 1 → f' x ≠ f' y) ∧
      f' =ᵐ[volume] f ∧ AEMeasurable f' volume := by
  have hagree := densityColor_ae_eq f hf.aemeasurable
  exact ⟨densityColor f, densityColor_proper_of_ae_directions f hall, hagree,
    hf.aemeasurable.congr hagree.symm⟩

/-- A measurable finite coloring a.e. proper for each shift in a countable dense family of
unit directions agrees almost everywhere with a total coloring proper on every unit edge. -/
theorem repair_of_dense_directions {k : ℕ} (f : ℂ → Fin k) (hf : Measurable f)
    (g : ℕ → Circle) (hgood : DenseRange g)
    (hg : ∀ n, ∀ᵐ x ∂(volume : Measure ℂ), f x ≠ f (x + (g n : ℂ))) :
    ∃ f' : ℂ → Fin k, (∀ x y : ℂ, ‖x - y‖ = 1 → f' x ≠ f' y) ∧
      f' =ᵐ[volume] f ∧ AEMeasurable f' volume :=
  repair_of_ae_directions f hf (ae_ne_of_dense_directions f hf g hgood hg)

/-! ### Restricting the palette everywhere on an open subdomain -/

private theorem densityFilter_le_nhds_zero : densityFilter ≤ 𝓝 (0 : ℂ) := by
  intro s hs
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hs
  change Tendsto (ballFraction sᶜ 0) (𝓝[>] 0) (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with r (hr : r < ε)
  have hd : Disjoint sᶜ (closedBall (0 : ℂ) r) :=
    disjoint_compl_left_iff_subset.mpr ((closedBall_subset_closedBall hr.le).trans hsub)
  simp [ballFraction, hd.inter_eq]

private theorem eventually_add_mem_open {E : Set ℂ} (hE : IsOpen E) {x : ℂ} (hx : x ∈ E) :
    ∀ᶠ t in densityU, x + t ∈ E := by
  have h : ∀ᶠ t in 𝓝 (0 : ℂ), x + t ∈ E :=
    (continuous_const_add x).tendsto' 0 x (add_zero x) (hE.mem_nhds hx)
  exact h.filter_mono ((Ultrafilter.of_le _).trans densityFilter_le_nhds_zero)

/-- An a.e. palette restriction on an open set holds *everywhere* there for `densityColor`.
This holds simultaneously for all such open sets and palettes. -/
theorem densityColor_mem_on_open {k : ℕ} (f : ℂ → Fin k) {E : Set ℂ} (hE : IsOpen E)
    {P : Set (Fin k)} (h : ∀ᵐ z ∂volume.restrict E, f z ∈ P) {x : ℂ} (hx : x ∈ E) :
    densityColor f x ∈ P := by
  have hmem := eventually_add_of_ae ((ae_restrict_iff' hE.measurableSet).mp h) x
  obtain ⟨t, ⟨ht, hin⟩, hp⟩ :=
    (((eventually_densityColor f x).and (eventually_add_mem_open hE hx)).and hmem).exists
  exact ht ▸ hp hin

/-- Relabel into `m` hues on the whole open set `E`, not just on a conull subset. In
particular take `k = 5`, `m = 3` and let `palette` enumerate the chosen three hues.
The result is a total a.e.-measurable function, proper on all unit edges **inside** `E`;
its colors read back through `palette` agree a.e. on `E` with the original ones. -/
theorem exists_relabel_proper_on_open {k m : ℕ} [NeZero m] (f : ℂ → Fin k)
    (hf : AEMeasurable f volume) {E : Set ℂ} (hE : IsOpen E)
    (hproper : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ = 1 → f x ≠ f y) (palette : Fin m → Fin k)
    (hp : ∀ᵐ x ∂volume.restrict E, f x ∈ range palette) :
    ∃ d : ℂ → Fin m, AEMeasurable d volume ∧
      (∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ = 1 → d x ≠ d y) ∧
      ∀ᵐ x ∂volume.restrict E, palette (d x) = f x := by
  let d := Function.invFun palette ∘ densityColor f
  have hagree := densityColor_ae_eq f hf
  have hd : AEMeasurable d volume :=
    (measurable_of_finite _).comp_aemeasurable (hf.congr hagree.symm)
  have hinv {x : ℂ} (hx : x ∈ E) : palette (d x) = densityColor f x :=
    Function.invFun_eq (densityColor_mem_on_open f hE hp hx)
  refine ⟨d, hd, ?_, ?_⟩
  · intro x hx y hy hxy hsame
    have hne : densityColor f x ≠ densityColor f y := by
      apply densityColor_ne_of_eventually
      filter_upwards [eventually_add_mem_open hE hx, eventually_add_mem_open hE hy] with t htx hty
      exact hproper _ htx _ hty (by simpa only [add_sub_add_right_eq_sub] using hxy)
    exact hne ((hinv hx).symm.trans ((congrArg palette hsame).trans (hinv hy)))
  · filter_upwards [ae_restrict_mem hE.measurableSet, ae_restrict_of_ae hagree] with x hx h
    exact (hinv hx).trans h

end P2Analytic
