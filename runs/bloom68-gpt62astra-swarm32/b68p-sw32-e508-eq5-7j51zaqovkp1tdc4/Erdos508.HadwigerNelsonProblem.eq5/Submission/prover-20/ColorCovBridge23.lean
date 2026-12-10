import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph

noncomputable section

section
/-! Weak regularization of the Gram kernel of an arbitrary bounded Hilbert field.
No measurability, separability of the Hilbert space, or vector-valued averaging is assumed. -/
open Filter Set Topology Metric
open scoped RealInnerProductSpace
namespace ColorCov23
variable {D H : Type*} [TopologicalSpace D] [T1Space D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded Hilbert field has a weak limit along *any* ultrafilter, by Riesz and Alaoglu. -/
theorem exists_weak_ultralimit {α : Type*} (v : α → H) {C : ℝ} (hb : ∀ z, ‖v z‖ ≤ C)
    (U : Ultrafilter α) : ∃ w : H, ∀ h : H,
      Tendsto (fun z => ⟪v z, h⟫) U (𝓝 ⟪w, h⟫) := by
  let T : α → WeakDual ℝ H := fun z => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (v z))
  have hmem : WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) C ∈ U.map T := by
    apply Ultrafilter.mem_map.2
    apply Filter.Eventually.of_forall
    intro z
    simpa [T, Metric.mem_closedBall] using hb z
  obtain ⟨l, -, hl⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C).ultrafilter_le_nhds'
    (U.map T) hmem
  refine ⟨(InnerProductSpace.toDual ℝ H).symm l.toStrongDual, fun h => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous h).tendsto l).comp (show Tendsto T U (𝓝 l) from hl)

/-- If the off-diagonal Gram entries have a jointly continuous extension `G`, there is a
norm-continuous field with Gram entries `G` ON the diagonal as well. The new field remains
inside any prescribed closed convex set containing all the original values. -/
theorem continuous_gram_of_punctured (hn : ∀ x : D, (𝓝[≠] x).NeBot)
    (v : D → H) {C : ℝ} (hb : ∀ x, ‖v x‖ ≤ C) {K : Set H}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hv : ∀ x, v x ∈ K)
    (G : D → D → ℝ) (hG : Continuous (Function.uncurry G))
    (hoff : ∀ x y, x ≠ y → ⟪v x, v y⟫ = G x y) :
    ∃ w : D → H, Continuous w ∧ (∀ x, w x ∈ K) ∧ ∀ x y, ⟪w x, w y⟫ = G x y := by
  let _ : ∀ x : D, (𝓝[≠] x).NeBot := hn
  let U (x : D) := Ultrafilter.of (𝓝[≠] x)
  have hU (x : D) : (U x : Filter D) ≤ 𝓝 x := (Ultrafilter.of_le _).trans nhdsWithin_le_nhds
  have hne (x y : D) : ∀ᶠ z in (U x : Filter D), z ≠ y := by
    by_cases h : x = y
    · subst y
      exact Ultrafilter.of_le _ eventually_mem_nhdsWithin
    · exact hU x (eventually_ne_nhds h)
  choose w hw using fun x => exists_weak_ultralimit v hb (U x)
  have hmix (x y : D) : ⟪w x, v y⟫ = G x y := by
    apply tendsto_nhds_unique (hw x (v y))
    have hg : Continuous fun z => G z y := hG.comp (continuous_id.prodMk continuous_const)
    exact (hg.continuousAt.mono_left (hU x)).congr' ((hne x y).mono fun z hz => (hoff z y hz).symm)
  have hww (x y : D) : ⟪w x, w y⟫ = G x y := by
    rw [real_inner_comm]
    apply tendsto_nhds_unique (hw y (w x))
    have hg : Continuous fun z => G x z := hG.comp (continuous_const.prodMk continuous_id)
    exact (hg.continuousAt.mono_left (hU y)).congr fun z =>
      (hmix x z).symm.trans (real_inner_comm _ _)
  refine ⟨w, ?_, ?_, hww⟩
  · rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hc : Continuous (fun z => G z z - 2 * G z x + G x x) :=
      ((hG.comp (continuous_id.prodMk continuous_id)).sub
        (continuous_const.mul (hG.comp (continuous_id.prodMk continuous_const)))).add continuous_const
    have eqs (z : D) : √(G z z - 2 * G z x + G x x) = ‖w z - w x‖ := by
      simp only [← hww, real_inner_self_eq_norm_sq, ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]
    have hz := (Real.continuous_sqrt.comp hc).tendsto x
    change Tendsto (fun z => √(G z z - 2 * G z x + G x x)) (𝓝 x) (𝓝 _) at hz
    simpa only [Function.comp_apply, eqs, sub_self, norm_zero] using hz
  · intro x
    by_contra hx
    obtain ⟨f, a, hf, hfa⟩ := geometric_hahn_banach_closed_point hconv hK hx
    have ht := hw x ((InnerProductSpace.toDual ℝ H).symm f)
    simp_rw [real_inner_comm ((InnerProductSpace.toDual ℝ H).symm f) _,
      InnerProductSpace.toDual_symm_apply] at ht
    exact hfa.not_ge (le_of_tendsto ht (Eventually.of_forall fun z => (hf _ (hv z)).le))
end ColorCov23
#print axioms ColorCov23.continuous_gram_of_punctured
end

section
/-! Jointly measurable coordinatewise versions of a continuous L² field.
The probability space need not be separable or standard Borel. -/
open Filter Set Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal
namespace ColorCov23

/-- A continuous map into `Lp ℝ 2 μ` from a separable space has a joint version which
agrees almost everywhere in the sample for EACH parameter (not just a.e. parameter). -/
theorem continuous_L2_version {Ω D : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] [SeparableSpace D]
    [Nonempty D] (Q : D → Lp ℝ 2 μ) (hQ : Continuous Q) :
    ∃ g : D × Ω → ℝ, Measurable g ∧ ∀ x, (fun ω => g (x, ω)) =ᵐ[μ] ⇑(Q x) := by
  classical
  let τ (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  let d := denseSeq D
  have hp (n : ℕ) (x : D) : ∃ j, dist (Q (d j)) (Q x) < τ n := by
    have hopen : {y : D | dist (Q y) (Q x) < τ n} ∈ 𝓝 x := by
      apply IsOpen.mem_nhds (isOpen_lt (hQ.dist continuous_const) continuous_const)
      simp [τ]
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (denseRange_denseSeq D).inter_nhds_nonempty hopen
    exact ⟨j, hj⟩
  let j (n : ℕ) (x : D) := Nat.find (hp n x)
  have hj n : Measurable (j n) := by
    apply measurable_find
    intro k
    exact (isOpen_lt (continuous_const.dist hQ) continuous_const).measurableSet
  let f (n : ℕ) (z : D × Ω) : ℝ := Q (d (j n z.1)) z.2
  have hf (n : ℕ) : Measurable (f n) := by
    have h : Measurable (fun z : Ω × ℕ => Q (d z.2) z.1) :=
      measurable_from_prod_countable_left fun m => (Lp.stronglyMeasurable (Q (d m))).measurable
    exact h.comp (measurable_snd.prodMk ((hj n).comp measurable_fst))
  refine ⟨fun z => limUnder atTop (fun n => f n z),
    (StronglyMeasurable.limUnder (fun n => (hf n).stronglyMeasurable)).measurable, ?_⟩
  intro x
  let a (n : ℕ) := Q (d (j n x))
  have ha : Summable (fun n => ‖a n - Q x‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (f := τ)
    · exact fun n => by simpa only [← dist_eq_norm] using (Nat.find_spec (hp n x)).le
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : ∑' n, eLpNorm (⇑(a n) - ⇑(Q x)) 2 μ ≠ ∞ := by
    simp_rw [← Lp.edist_def, edist_eq_enorm_sub]
    exact tsum_enorm_ne_top_iff_summable_norm.2 ha
  have hs := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (fun n => (Lp.aestronglyMeasurable (a n)).sub (Lp.aestronglyMeasurable (Q x))) hsum
  filter_upwards [hs] with ω hω
  apply Tendsto.limUnder_eq
  exact tendsto_iff_norm_sub_tendsto_zero.2 hω.tendsto_atTop_zero
end ColorCov23
#print axioms ColorCov23.continuous_L2_version
end

section
/-! Lebesgue density and Steinhaus upgrade a countable dense set of translation tests
on one realization to pointwise independence for all forbidden shifts on a conull core. -/
open Filter Set Topology MeasureTheory MeasureTheory.Measure Metric TopologicalSpace
open scoped ENNReal Pointwise
namespace ColorCov23

abbrev DensityOne (S : Set ℂ) (x : ℂ) : Prop :=
  Tendsto (fun r => volume (S ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 1)

private theorem trans_ball (x : ℂ) (r : ℝ) :
    (fun z : ℂ => z + x) ⁻¹' closedBall x r = closedBall (0 : ℂ) r := by
  ext z
  simp [Metric.mem_closedBall, dist_eq_norm]

/-- Align two density-one balls by translation. Their common translates into `S` have
positive area. -/
theorem aligned_overlap_pos {S : Set ℂ} (hS : MeasurableSet S) {x y : ℂ}
    (hx : DensityOne S x) (hy : DensityOne S y) :
    0 < volume (((fun z => z + x) ⁻¹' S) ∩ ((fun z => z + y) ⁻¹' S)) := by
  by_contra! h
  have hnull := nonpos_iff_eq_zero.mp h
  let A (x : ℂ) (r : ℝ) := ((fun z => z + x) ⁻¹' S) ∩ closedBall (0 : ℂ) r
  have hA (x : ℂ) (r : ℝ) : volume (A x r) = volume (S ∩ closedBall x r) := by
    rw [← (measurePreserving_add_right volume x).measure_preimage
      ((hS.inter measurableSet_closedBall).nullMeasurableSet), preimage_inter, trans_ball]
  have hB (x : ℂ) (r : ℝ) : volume (closedBall x r) = volume (closedBall (0 : ℂ) r) := by
    rw [← (measurePreserving_add_right volume x).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, trans_ball]
  have hu (r : ℝ) : volume (A x r) + volume (A y r) ≤ volume (closedBall (0 : ℂ) r) := by
    have hm : MeasurableSet (A y r) :=
      (hS.preimage (measurable_id.add_const y)).inter measurableSet_closedBall
    have hd : AEDisjoint volume (A x r) (A y r) :=
      measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left) hnull
    rw [← measure_union₀ hm.nullMeasurableSet hd]
    exact measure_mono (union_subset inter_subset_right inter_subset_right)
  have hle : (1 : ℝ≥0∞) + 1 ≤ 1 := by
    apply le_of_tendsto (hx.add hy)
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    rw [← hA x r, ← hA y r, hB x, hB y, ← ENNReal.add_div]
    exact (ENNReal.div_le_div_right (hu r) _).trans_eq
      (ENNReal.div_self (measure_closedBall_pos volume 0 hr).ne' measure_closedBall_lt_top.ne)
  norm_num at hle

/-- Differences of density-one points lie in the *interior* of the difference set. -/
theorem densityOne_sub_mem_interior {S : Set ℂ} (hS : MeasurableSet S) {x y : ℂ}
    (hx : DensityOne S x) (hy : DensityOne S y) : y - x ∈ interior (S - S) := by
  let T := ((fun z => z + x) ⁻¹' S) ∩ ((fun z => z + y) ⁻¹' S)
  have hT : MeasurableSet T := (hS.preimage (measurable_id.add_const x)).inter
    (hS.preimage (measurable_id.add_const y))
  have hnh : T - T ∈ 𝓝 (0 : ℂ) := sub_mem_nhds_zero_of_addHaar_pos volume T hT
    (aligned_overlap_pos hS hx hy)
  rw [mem_interior_iff_mem_nhds]
  have ht : Tendsto (fun u : ℂ => u - (y - x)) (𝓝 (y - x)) (𝓝 0) := by
    have hc : Continuous (fun u : ℂ => u - (y - x)) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto (y - x)
  filter_upwards [ht hnh] with u hu
  obtain ⟨a, ha, b, hb, hab⟩ := hu
  refine ⟨a + y, ha.2, b + x, hb.1, ?_⟩
  linear_combination hab

/-- A Borel mask a.e. independent under countably many translations has a Borel core of
the same size which is pointwise independent under the *closure* of those translations. -/
theorem clean_dense_shifts {S : Set ℂ} (hS : MeasurableSet S) (d : ℕ → ℂ)
    (hd : ∀ n, ∀ᵐ x ∂volume, x ∈ S → x + d n ∉ S) :
    ∃ A : Set ℂ, MeasurableSet A ∧ A ⊆ S ∧ (∀ᵐ x ∂volume, x ∈ S → x ∈ A) ∧
      ∀ x ∈ A, ∀ y ∈ A, y - x ∉ closure (range d) := by
  classical
  let T := S ∩ ⋂ n, ((fun x => x + d n) ⁻¹' S)ᶜ
  have hT : MeasurableSet T := hS.inter (MeasurableSet.iInter fun n =>
    (hS.preimage (measurable_id.add_const _)).compl)
  have heq : ∀ᵐ x ∂volume, x ∈ S → x ∈ T := by
    filter_upwards [ae_all_iff.2 hd] with x hx hxs
    exact ⟨hxs, mem_iInter.2 (fun n => hx n hxs)⟩
  have htest (n : ℕ) : d n ∉ T - T := by
    rintro ⟨y, hy, x, hx, he⟩
    exact (mem_iInter.1 hx.2 n) (show x + d n ∈ S by simpa [← he] using hy.1)
  have hgood : ∀ᵐ x ∂volume, x ∈ T → DensityOne T x := by
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hT]
      with x hx hxt
    simpa [DensityOne, indicator_of_mem hxt] using hx
  obtain ⟨N, hNbad, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  refine ⟨T \ N, hT.diff hNm, fun x hx => hx.1.1, ?_, ?_⟩
  · filter_upwards [heq, ((ae_iff (p := fun x => x ∉ N) (μ := volume)).2 (by simpa using hN))] with x hx hn hxs
    exact ⟨hx hxs, hn⟩
  · intro x hx y hy hclose
    have gd {z : ℂ} (hz : z ∈ T \ N) : DensityOne T z := by
      by_contra h
      exact hz.2 (hNbad (show ¬ (z ∈ T → DensityOne T z) from fun a => h (a hz.1)))
    have hint := densityOne_sub_mem_interior hT (gd hx) (gd hy)
    obtain ⟨_, hv, n, rfl⟩ := mem_closure_iff.1 hclose (interior (T-T)) isOpen_interior hint
    exact htest n (interior_subset hv)
end ColorCov23
#print axioms ColorCov23.clean_dense_shifts
end

section
/-! Turn a regularized coincidence kernel into continuous L² fields taking values in a simplex.
Unlike the original random field, the regularized one may have several positive hues at a site. -/
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ENNReal
namespace ColorCov23

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι]

private abbrev Palette := PiLp 2 (fun _ : ι => Lp ℝ 2 μ)
private abbrev PaletteSet : Set (Palette (ι := ι) μ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = Lp.const 2 μ (1 : ℝ)}

private theorem isClosed_palette : IsClosed (PaletteSet (ι := ι) μ) := by
  have h (i : ι) : Continuous (fun w : Palette (ι := ι) μ => w i) := PiLp.continuous_apply _ _ _
  have h1 : IsClosed {w : Palette (ι := ι) μ | ∀ i, 0 ≤ w i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (h i)
  exact h1.inter (isClosed_eq (continuous_finsetSum _ (fun i _ => h i)) continuous_const)

private theorem convex_palette : Convex ℝ (PaletteSet (ι := ι) μ) := by
  intro v hv w hw a b ha hb hab
  have nonnegsmul (a : ℝ) (f : Lp ℝ 2 μ) (ha : 0 ≤ a) (hf : 0 ≤ f) : 0 ≤ a • f := by
    apply (Lp.coeFn_nonneg _).1
    filter_upwards [Lp.coeFn_smul a f, (Lp.coeFn_nonneg f).2 hf] with ω h1 h2
    rw [h1]; exact mul_nonneg ha h2
  constructor
  · exact fun i => add_nonneg (nonnegsmul a (v i) ha (hv.1 i)) (nonnegsmul b (w i) hb (hw.1 i))
  · change ∑ i, (a • v i + b • w i) = _
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hv.2, hw.2, ← add_smul, hab,
      one_smul]

/-- A random coloring with individually measurable coordinates and an off-diagonally correct,
jointly continuous coincidence kernel has continuous nonnegative simplex-valued L² marginals
realizing exactly that Gram kernel. No condition at zero distance on the original process. -/
theorem continuous_palette (X : ℂ → Ω → ι) (hX : ∀ x i, MeasurableSet {ω | X x ω = i})
    (G : ℂ → ℂ → ℝ) (hG : Continuous (Function.uncurry G))
    (hoff : ∀ x y, x ≠ y → μ.real {ω | X x ω = X y ω} = G x y) :
    ∃ Q : ι → ℂ → Lp ℝ 2 μ, (∀ i, Continuous (Q i)) ∧ (∀ i x, 0 ≤ Q i x) ∧
      (∀ x, ∑ i, Q i x = Lp.const 2 μ (1 : ℝ)) ∧ ∀ x y, ∑ i, ⟪Q i x, Q i y⟫ = G x y := by
  classical
  let S (x : ℂ) (i : ι) : Set Ω := {ω | X x ω = i}
  let v (x : ℂ) : Palette (ι := ι) μ := WithLp.toLp 2
    (fun i => indicatorConstLp 2 (hX x i) (measure_ne_top μ _) (1 : ℝ))
  have hinner (x y : ℂ) : ⟪v x, v y⟫ = μ.real {ω | X x ω = X y ω} := by
    rw [PiLp.inner_apply]
    have hdis : Pairwise (Function.onFun Disjoint fun i => S x i ∩ S y i) := by
      intro i j hij
      apply disjoint_left.2
      intro ω hi hj
      exact hij (hi.1.symm.trans hj.1)
    have hun : (⋃ i, S x i ∩ S y i) = {ω | X x ω = X y ω} := by
      ext ω
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, S]
      exact ⟨fun ⟨_, hx, hy⟩ => hx.trans hy.symm, fun h => ⟨_, h, rfl⟩⟩
    rw [← hun, measureReal_iUnion_fintype hdis (fun i => (hX x i).inter (hX y i))]
    exact Finset.sum_congr rfl fun i _ => L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (hX x i) (hX y i)
  have hb (x : ℂ) : ‖v x‖ ≤ 1 := by
    have he : ‖v x‖^2 = 1 := by simpa [real_inner_self_eq_norm_sq] using hinner x x
    nlinarith [norm_nonneg (v x)]
  have hco (x : ℂ) : ∀ᵐ ω ∂μ, ∀ i, v x i ω = if X x ω = i then (1 : ℝ) else 0 := by
    apply ae_all_iff.2
    intro i
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hX x i) (hμs := measure_ne_top μ _)
      (c := (1:ℝ))] with ω hω
    simpa only [v, PiLp.toLp_apply, indicator_apply, mem_ofPred_eq] using hω
  have hv (x : ℂ) : v x ∈ PaletteSet μ := by
    constructor
    · intro i
      apply (Lp.coeFn_nonneg _).1
      filter_upwards [hco x] with ω hω
      rw [hω]; split <;> norm_num
    · apply Lp.ext
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => v x i), Lp.coeFn_const 2 μ (1:ℝ),
        hco x] with ω hsum hone hω
      rw [hsum, hone]; simp [hω]
  obtain ⟨w, hw, hmem, hww⟩ := continuous_gram_of_punctured (fun x : ℂ => inferInstance)
    v hb (isClosed_palette μ) (convex_palette μ) hv G hG (fun x y h => (hinner x y).trans (hoff x y h))
  exact ⟨fun i x => w x i, fun i => (PiLp.continuous_apply 2 _ i).comp hw,
    fun i x => (hmem x).1 i, fun x => (hmem x).2, fun x y => (PiLp.inner_apply _ _).symm.trans (hww x y)⟩
end ColorCov23
#print axioms ColorCov23.continuous_palette
end

section
/-! Realization of continuous L² simplex marginals as a proper measurable cover of the
conull plane. Countable unit shifts avoid intersecting uncountably many probability-one events. -/
open MeasureTheory MeasureTheory.Measure Filter Set Topology TopologicalSpace
open scoped RealInnerProductSpace ENNReal
namespace ColorCov23

/-- Borel, pointwise unit-independent masks with conull union. They need not be disjoint. -/
def HasConullMasks (ι : Type*) : Prop := ∃ A : ι → Set ℂ,
  (∀ i, MeasurableSet (A i)) ∧ (∀ᵐ x ∂volume, ∃ i, x ∈ A i) ∧
    ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1

private theorem inner_nonneg_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Lp ℝ 2 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ ⟪f, g⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg f).2 hf, (Lp.coeFn_nonneg g).2 hg] with ω h₁ h₂
  simpa [Real.inner_apply] using mul_nonneg h₂ h₁

private theorem disjoint_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Lp ℝ 2 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) (ho : ⟪f, g⟫ = 0) :
    ∀ᵐ ω ∂μ, 0 < f ω → ¬ 0 < g ω := by
  have hnn : 0 ≤ᵐ[μ] (fun ω => ⟪f ω, g ω⟫) := by
    filter_upwards [(Lp.coeFn_nonneg f).2 hf, (Lp.coeFn_nonneg g).2 hg] with ω h₁ h₂
    simpa [Real.inner_apply] using mul_nonneg h₂ h₁
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn (L2.integrable_inner f g)).1
    ((L2.inner_def f g).symm.trans ho)
  filter_upwards [hzero] with ω hz h₁ h₂
  exact (mul_pos h₂ h₁).ne' (by simpa [Real.inner_apply] using hz)

/-- Probability-one coordinate properties of jointly measurable masks hold on one spatial
realization simultaneously for all members of a countable shift family. -/
theorem realize_masks {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Countable ι] (S : ι → Set (ℂ × Ω)) (hm : ∀ i, MeasurableSet (S i))
    (hc : ∀ x : ℂ, ∀ᵐ ω ∂μ, ∃ i, (x, ω) ∈ S i) (d : ℕ → ℂ)
    (hd : ∀ i n (x : ℂ), ∀ᵐ ω ∂μ, (x, ω) ∈ S i → (x + d n, ω) ∉ S i) :
    ∃ ω, (∀ᵐ x ∂volume, ∃ i, (x, ω) ∈ S i) ∧
      ∀ i n, ∀ᵐ x ∂volume, (x, ω) ∈ S i → (x + d n, ω) ∉ S i := by
  have hc' : ∀ᵐ ω ∂μ, ∀ᵐ x ∂volume, ∃ i, (x, ω) ∈ S i := by
    apply (ae_ae_comm _).1 (Eventually.of_forall hc)
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i => hm i
  have hd' (i : ι) (n : ℕ) : ∀ᵐ ω ∂μ, ∀ᵐ x ∂volume, (x, ω) ∈ S i → (x + d n, ω) ∉ S i := by
    apply (ae_ae_comm _).1 (Eventually.of_forall (hd i n))
    exact (hm i).imp ((hm i).preimage ((measurable_fst.add_const (d n)).prodMk measurable_snd)).compl
  exact (hc'.and (ae_all_iff.2 (fun i => ae_all_iff.2 (hd' i)))).exists

/-- A continuous nonnegative `L²` field summing to one, with zero Gram at unit pairs,
yields a Borel cover of a conull set by pointwise unit-independent masks. -/
theorem masks_of_continuous_L2 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype ι] (Q : ι → ℂ → Lp ℝ 2 μ) (hq : ∀ i, Continuous (Q i))
    (hnn : ∀ i x, 0 ≤ Q i x) (hsum : ∀ x, ∑ i, Q i x = Lp.const 2 μ (1 : ℝ))
    (hunit : ∀ x y, dist x y = 1 → ∑ i, ⟪Q i x, Q i y⟫ = 0) : HasConullMasks ι := by
  classical
  choose g hm heq using fun i => continuous_L2_version μ (Q i) (hq i)
  let S (i : ι) : Set (ℂ × Ω) := {z | 0 < g i z}
  have hS (i : ι) : MeasurableSet (S i) := measurableSet_lt measurable_const (hm i)
  have hc (x : ℂ) : ∀ᵐ ω ∂μ, ∃ i, (x, ω) ∈ S i := by
    have he := Lp.coeFn_fun_finsetSum Finset.univ (fun i => Q i x)
    rw [hsum] at he
    filter_upwards [he, Lp.coeFn_const 2 μ (1 : ℝ), ae_all_iff.2 (fun i => heq i x)]
      with ω hω h1 hg
    change ∃ i, 0 < g i (x, ω)
    by_contra! h
    have hle : ∑ i, Q i x ω ≤ 0 := Finset.sum_nonpos fun i _ => hg i ▸ h i
    rw [← hω, h1] at hle
    norm_num at hle
  let d (n : ℕ) : ℂ := (denseSeq Circle n : ℂ)
  have hcd {u : ℂ} (hu : ‖u‖ = 1) : u ∈ closure (range d) := by
    let a : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
    have ha := (continuous_subtype_val : Continuous ((↑) : Circle → ℂ)).range_subset_closure_image_dense
      (denseRange_denseSeq Circle) (show u ∈ range ((↑) : Circle → ℂ) from ⟨a, rfl⟩)
    apply closure_mono (t := range d) _ ha
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
  have hd (i : ι) (n : ℕ) (x : ℂ) : ∀ᵐ ω ∂μ, (x, ω) ∈ S i → (x + d n, ω) ∉ S i := by
    have hu : dist x (x + d n) = 1 := by simp [dist_eq_norm, d, Circle.norm_coe]
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun j _ => inner_nonneg_L2 (hnn j x) (hnn j (x + d n)))).1
        (hunit x _ hu) i (Finset.mem_univ i)
    filter_upwards [disjoint_L2 (hnn i x) (hnn i (x+d n)) hinner, heq i x, heq i (x+d n)]
      with ω hω hl hr
    simpa only [S, mem_ofPred_eq, hl, hr] using hω
  obtain ⟨ω, hcω, hdω⟩ := realize_masks μ S hS hc d hd
  choose A hmA hsub hcore hno using fun i => clean_dense_shifts
    ((hS i).preimage (measurable_id.prodMk (measurable_const (a := ω)))) d (hdω i)
  refine ⟨A, hmA, ?_, ?_⟩
  · filter_upwards [hcω, ae_all_iff.2 hcore] with x ⟨i, hi⟩ hall
    exact ⟨i, hall i hi⟩
  · intro i x hx y hy hxy
    exact hno i x hx y hy (hcd (by rwa [← dist_eq_norm, dist_comm]))
end ColorCov23
#print axioms ColorCov23.masks_of_continuous_L2
end

section
/-! Conditional bridge from an arbitrary random coloring (only its individual coordinates
are measurable) to a Borel coloring proper on a Borel conull plane. The coincidence
kernel is required to agree *off the diagonal* with a jointly continuous real kernel.
In particular a nonzero diagonal nugget in the original probability is allowed. -/
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace ColorCov23

/-- There is a Borel hue at every site, and it is pointwise proper for all unit pairs on
one Borel conull subset of the complex plane. -/
def HasConullColoring (ι : Type*) [MeasurableSpace ι] : Prop :=
  ∃ (B : Set ℂ) (c : ℂ → ι), MeasurableSet B ∧ Measurable c ∧ (∀ᵐ x ∂volume, x ∈ B) ∧
    ∀ x ∈ B, ∀ y ∈ B, dist x y = 1 → c x ≠ c y

/-- Turn finite possibly overlapping Borel masks into a single Borel coloring on their
union. All edges are checked pointwise, including those in an arbitrary unit direction. -/
theorem HasConullMasks.coloring {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    (h : HasConullMasks ι) : HasConullColoring ι := by
  classical
  obtain ⟨A, hm, hc, hi⟩ := h
  let bits (x : ℂ) (i : ι) : Bool := if x ∈ A i then true else false
  have hb : Measurable bits := measurable_pi_lambda _ fun i => Measurable.ite (hm i)
    measurable_const measurable_const
  let sel (v : ι → Bool) : ι := if hh : ∃ i, v i = true then hh.choose else Classical.ofNonempty
  have hsel {x : ℂ} (hx : ∃ i, x ∈ A i) : x ∈ A (sel (bits x)) := by
    have hex : ∃ i, bits x i = true := hx.imp fun i hi => by simp [bits, hi]
    simpa only [sel, dif_pos hex, bits, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
      using hex.choose_spec
  refine ⟨⋃ i, A i, sel ∘ bits, MeasurableSet.iUnion hm, (measurable_of_finite sel).comp hb,
    hc.mono (fun x hx => mem_iUnion.2 hx), ?_⟩
  intro x hx y hy hxy he
  have hxb := hsel (mem_iUnion.1 hx)
  have hyb := hsel (mem_iUnion.1 hy)
  change sel (bits x) = sel (bits y) at he
  rw [← he] at hyb
  exact hi _ x hxb y hyb hxy

/-- Abstract nonradial version. The hypotheses are only imposed on the scalar probability
of color coincidence; there is no sample-path measurability or sample regularity. -/
theorem masks_of_regular_gram {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype ι] (X : ℂ → Ω → ι) (hX : ∀ x i, MeasurableSet {ω | X x ω = i})
    (G : ℂ → ℂ → ℝ) (hG : Continuous (Function.uncurry G))
    (hoff : ∀ x y, x ≠ y → μ.real {ω | X x ω = X y ω} = G x y)
    (hu : ∀ x y, dist x y = 1 → G x y = 0) : HasConullMasks ι := by
  obtain ⟨Q, hc, hp, hs, hg⟩ := continuous_palette μ X hX G hG hoff
  exact masks_of_continuous_L2 μ Q hc hp hs fun x y hxy => (hg x y).trans (hu x y hxy)

/-- Ready-to-use statement for a radial covariance plus an optional diagonal nugget.
Here `F` is the *continuous part*: it need not satisfy `F 0 = 1`. Only the unit edge is
assumed a.s. proper at each fixed pair. -/
theorem coloring_of_regular_covariance {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (X : ℂ → Ω → ι) (hX : ∀ x, Measurable (X x)) (F : ℝ → ℝ) (hF : Continuous F)
    (hcov : ∀ x y, x ≠ y → μ.real {ω | X x ω = X y ω} = F (dist x y))
    (hproper : ∀ x y, dist x y = 1 → ∀ᵐ ω ∂μ, X x ω ≠ X y ω) : HasConullColoring ι := by
  apply HasConullMasks.coloring
  apply masks_of_regular_gram μ X (fun x i => (hX x) (measurableSet_singleton i))
    (fun x y => F (dist x y)) (hF.comp continuous_dist) hcov
  intro x y hxy
  have hne : x ≠ y := by rintro rfl; simp at hxy
  rw [← hcov _ _ hne, measureReal_eq_zero_iff]
  simpa using ae_iff.1 (hproper _ _ hxy)
end ColorCov23
#print axioms ColorCov23.coloring_of_regular_covariance
#print axioms ColorCov23.masks_of_regular_gram
end

section
/-! The density-one translation filter lifts a Borel coloring proper on a conull subplane
to an everywhere proper coloring which agrees a.e. with it. This gives Lebesgue (completed)
measurability, NOT Borel measurability of the full coloring. Closed admissible lists are preserved. -/
open MeasureTheory MeasureTheory.Measure Filter Set Metric Topology
open scoped ENNReal
namespace ColorCov23

private def rel (s : Set ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume (s ∩ closedBall (0 : ℂ) r) / volume (closedBall (0 : ℂ) r)

/-- The filter of sets whose complement has outer volume density zero at the origin.
Using outer measure makes this a filter on *all* subsets, not just Borel subsets. -/
def densityFilter : Filter ℂ where
  sets := {s | Tendsto (rel sᶜ) (𝓝[>] 0) (𝓝 0)}
  univ_sets := by
    change Tendsto (fun r => volume (univᶜ ∩ closedBall (0 : ℂ) r) / volume (closedBall (0 : ℂ) r)) _ _
    simp
  sets_of_superset := by
    intro s t hs hst
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
    exact fun r => ENNReal.div_le_div_right (measure_mono (inter_subset_inter (compl_subset_compl.2 hst) Subset.rfl)) _
  inter_sets := by
    intro s t hs ht
    change Tendsto (rel sᶜ) _ _ at hs
    change Tendsto (rel tᶜ) _ _ at ht
    have hst : Tendsto (fun r => rel sᶜ r + rel tᶜ r) (𝓝[>] 0) (𝓝 0) := by simpa using hs.add ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hst (fun _ => zero_le)
    intro r
    simp only [rel, compl_inter, union_inter_distrib_right, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right (measure_union_le _ _) _

instance : densityFilter.NeBot := by
  constructor
  intro h
  have hs : (∅ : Set ℂ) ∈ densityFilter := by rw [h]; simp
  change Tendsto (rel (∅ : Set ℂ)ᶜ) (𝓝[>] 0) (𝓝 0) at hs
  have ht : Tendsto (rel (∅ : Set ℂ)ᶜ) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    simp only [rel, compl_empty, univ_inter, ENNReal.div_self (measure_closedBall_pos volume (0 : ℂ) hr).ne'
      (measure_closedBall_lt_top.ne)]
  exact zero_ne_one (tendsto_nhds_unique hs ht)

theorem densityFilter_le_ae : densityFilter ≤ ae (volume : Measure ℂ) := by
  intro s hs
  change Tendsto (rel sᶜ) (𝓝[>] 0) (𝓝 0)
  apply tendsto_const_nhds.congr
  intro r
  have hz : volume (sᶜ ∩ closedBall (0 : ℂ) r) = 0 :=
    measure_mono_null inter_subset_left (ae_iff.1 hs : volume sᶜ = 0)
  simp only [rel, hz, ENNReal.zero_div]

theorem densityFilter_le_nhds : densityFilter ≤ 𝓝 (0 : ℂ) := by
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  change Tendsto (rel sᶜ) (𝓝[>] 0) (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hh : sᶜ ∩ closedBall (0 : ℂ) r = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    exact fun t ht => ht.1 (hball (closedBall_subset_ball hr.2 ht.2))
  simp [rel, hh]

/-- At a.e. site a measurable finite coloring is locally stable in the density filter. -/
theorem ae_stable_colors {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {c : ℂ → ι} (hc : Measurable c) :
    ∀ᵐ x ∂volume, ∀ᶠ t in densityFilter, c (t + x) = c x := by
  let bad (i : ι) := {x : ℂ | c x ≠ i}
  have hbad (i : ι) : MeasurableSet (bad i) := (hc (measurableSet_singleton i)).compl
  have h (i : ι) := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume (hbad i)
  filter_upwards [ae_all_iff.2 h] with x hx
  change Tendsto (rel {t : ℂ | c (t+x) = c x}ᶜ) (𝓝[>] 0) (𝓝 0)
  have hs : Tendsto (fun r => volume (bad (c x) ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by simpa [bad] using hx (c x)
  apply hs.congr
  intro r
  have he : (fun t : ℂ => t+x) ⁻¹' (bad (c x) ∩ closedBall x r) =
      {t : ℂ | c (t+x) = c x}ᶜ ∩ closedBall (0 : ℂ) r := by
    ext t
    simp [bad, Metric.mem_closedBall, dist_eq_norm]
  rw [rel, ← he, (measurePreserving_add_right volume x).measure_preimage
    (((hbad (c x)).inter measurableSet_closedBall).nullMeasurableSet), addHaar_closedBall_center]

/-- Proper coloring on a conull set `B` extends, *up to a null change*, to a proper coloring
of all sites. An arbitrary family of closed hue-lists valid a.e. is valid everywhere after
the extension. No closedness/measurability for `B` itself is needed. -/
theorem full_coloring_with_lists {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (B : Set ℂ) (hB : ∀ᵐ x ∂volume, x ∈ B) (c : ℂ → ι) (hc : Measurable c)
    (hp : ∀ x ∈ B, ∀ y ∈ B, dist x y = 1 → c x ≠ c y)
    (F : ι → Set ℂ) (hF : ∀ i, IsClosed (F i)) (hL : ∀ᵐ x ∂volume, x ∈ F (c x)) :
    ∃ d : ℂ → ι, (d =ᵐ[volume] c) ∧ AEMeasurable d volume ∧
      (∀ x, x ∈ F (d x)) ∧ ∀ x y, dist x y = 1 → d x ≠ d y := by
  let U := Ultrafilter.of densityFilter
  have hU : (U : Filter ℂ) ≤ densityFilter := Ultrafilter.of_le _
  have hconst (x : ℂ) : ∃ i, ∀ᶠ t in (U : Filter ℂ), c (t+x) = i := by
    obtain ⟨i, hi⟩ := (U.map fun t => c (t+x)).eq_pure_of_finite
    refine ⟨i, ?_⟩
    suffices {i} ∈ U.map (fun t => c (t+x)) from Ultrafilter.mem_map.1 this
    rw [hi]; simp
  choose d hd using hconst
  have he : d =ᵐ[volume] c := by
    filter_upwards [ae_stable_colors hc] with x hx
    exact ((hd x).and (hU hx)).exists.elim (fun t ht => ht.1.symm.trans ht.2)
  refine ⟨d, he, hc.aemeasurable.congr he.symm, ?_, ?_⟩
  · intro x
    have ht : Tendsto (fun t : ℂ => t + x) U (𝓝 x) := by
      have hcont : Continuous (fun t : ℂ => t + x) := continuous_id.add continuous_const
      have : Tendsto (fun t : ℂ => t + x) (𝓝 0) (𝓝 x) := by simpa using hcont.tendsto 0
      exact this.mono_left (hU.trans densityFilter_le_nhds)
    apply (hF (d x)).mem_of_tendsto ht
    filter_upwards [hU (densityFilter_le_ae ((measurePreserving_add_right volume x).quasiMeasurePreserving.ae hL)),
      hd x] with t ht heq
    exact heq ▸ ht
  · intro x y hxy heq
    have hb (z : ℂ) : ∀ᶠ t in (U : Filter ℂ), t+z ∈ B :=
      hU (densityFilter_le_ae ((measurePreserving_add_right volume z).quasiMeasurePreserving.ae hB))
    have hh : ∀ᶠ t in (U : Filter ℂ), False := by
      filter_upwards [hb x, hb y, hd x, hd y] with t hx hy h₁ h₂
      exact hp _ hx _ hy (by rwa [dist_add_left]) (h₁.trans (heq.trans h₂.symm))
    exact hh.exists.elim (fun _ h => h)

/-- Lebesgue-measurable, everywhere proper coloring of the plane. The stronger Borel result
is only asserted on a conull set. -/
theorem HasConullColoring.full {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (h : HasConullColoring ι) : ∃ c : ℂ → ι, AEMeasurable c volume ∧
      ∀ x y, dist x y = 1 → c x ≠ c y := by
  obtain ⟨B, c, -, hc, hB, hp⟩ := h
  obtain ⟨d, -, hd, -, hup⟩ := full_coloring_with_lists B hB c hc hp (fun _ => univ)
    (fun _ => isClosed_univ) (Eventually.of_forall fun _ => mem_univ _)
  exact ⟨d, hd, hup⟩
end ColorCov23
#print axioms ColorCov23.full_coloring_with_lists
#print axioms ColorCov23.HasConullColoring.full
end

section
/-! Conversion of the complex-plane interface to the precise geometry of the specification. -/
open MeasureTheory SimpleGraph
namespace ColorCov23
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Transfer the Borel conull coloring to the specification's unit distance graph. -/
theorem HasConullColoring.plane {ι : Type*} [MeasurableSpace ι] (h : HasConullColoring ι) :
    ∃ V : Set Plane, MeasurableSet V ∧ (∀ᵐ v ∂volume, v ∈ V) ∧
      ∃ C : (UnitDistancePlaneGraph V).Coloring ι, Measurable (C : V → ι) := by
  obtain ⟨B, c, hB, hc, hfull, hp⟩ := h
  let e : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let V := e ⁻¹' B
  let C : (UnitDistancePlaneGraph V).Coloring ι := .mk (fun x => c (e x.1))
    (fun {x y} hxy => hp _ x.2 _ y.2 ((e.isometry.dist_eq _ _).trans hxy))
  exact ⟨V, hB.preimage e.continuous.measurable, e.measurePreserving.quasiMeasurePreserving.ae hfull,
    C, (hc.comp e.continuous.measurable).comp measurable_subtype_coe⟩
end ColorCov23
#print axioms ColorCov23.HasConullColoring.plane
end

section
/-! Endpoints tailored to per-hue two-site probabilities and to `Fin 5` in the problem. -/
open MeasureTheory Filter Set Topology
namespace ColorCov23

/-- Coincidence probability is exactly the sum of per-hue joint occupation probabilities. -/
theorem coincidence_eq_sum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [Fintype ι] (X : ℂ → Ω → ι) (hX : ∀ x i, MeasurableSet {ω | X x ω = i}) (x y : ℂ) :
    μ.real {ω | X x ω = X y ω} = ∑ i, μ.real ({ω | X x ω = i} ∩ {ω | X y ω = i}) := by
  classical
  let s (i : ι) := {ω | X x ω = i} ∩ {ω | X y ω = i}
  have hu : (⋃ i, s i) = {ω | X x ω = X y ω} := by
    ext ω
    simp only [s, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, hy⟩ => hx.trans hy.symm, fun h => ⟨_, h, rfl⟩⟩
  have hd : Pairwise (Function.onFun Disjoint s) := fun i j hij => disjoint_left.2
    (fun _ hi hj => hij (hi.1.symm.trans hj.1))
  exact hu ▸ measureReal_iUnion_fintype (μ := μ) hd (fun i => (hX x i).inter (hX y i))

/-- For an invariant coloring it suffices for each hue to have an ordinary continuous part
`p i : ℂ → ℝ` agreeing with joint occupation away from the diagonal. Whether the fields
live on a common separable space, and whether the original process has measurable sample
paths, play no role. `p i 0` need not be the one-site occupation probability. -/
theorem masks_of_regular_hues {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype ι] (X : ℂ → Ω → ι) (hX : ∀ x i, MeasurableSet {ω | X x ω = i})
    (hparts : ∀ i, ∃ p : ℂ → ℝ, Continuous p ∧ ∀ x y, x ≠ y →
      μ.real ({ω | X x ω = i} ∩ {ω | X y ω = i}) = p (x - y))
    (hproper : ∀ x y, dist x y = 1 → ∀ᵐ ω ∂μ, X x ω ≠ X y ω) : HasConullMasks ι := by
  choose p hp heq using hparts
  have hsum (x y : ℂ) (hne : x ≠ y) : μ.real {ω | X x ω = X y ω} = ∑ i, p i (x - y) :=
    (coincidence_eq_sum μ X hX x y).trans (Finset.sum_congr rfl fun i _ => heq i x y hne)
  apply masks_of_regular_gram μ X hX (fun x y => ∑ i, p i (x - y))
    (continuous_finsetSum _ (fun i _ => (hp i).comp (continuous_fst.sub continuous_snd))) hsum
  intro x y hxy
  have hne : x ≠ y := by rintro rfl; simp at hxy
  rw [← hsum _ _ hne, measureReal_eq_zero_iff]
  simpa using ae_iff.1 (hproper _ _ hxy)

/-- Specialized final check in the exact graph language: five Borel colors on a conull
Borel vertex set of the standard `UnitDistancePlaneGraph`. -/
theorem conull5_of_regular_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℂ → Ω → Fin 5) (hX : ∀ x, Measurable (X x))
    (F : ℝ → ℝ) (hF : Continuous F)
    (hcov : ∀ x y, x ≠ y → μ.real {ω | X x ω = X y ω} = F (dist x y))
    (hproper : ∀ x y, dist x y = 1 → ∀ᵐ ω ∂μ, X x ω ≠ X y ω) :
    ∃ V : Set Plane, MeasurableSet V ∧ (∀ᵐ v ∂volume, v ∈ V) ∧
      ∃ C : (SimpleGraph.UnitDistancePlaneGraph V).Coloring (Fin 5), Measurable (C : V → Fin 5) :=
  (coloring_of_regular_covariance μ X hX F hF hcov hproper).plane

/-- Also obtain a coloring proper on *all* pairs, Lebesgue measurable (not claimed Borel). -/
theorem full5_of_regular_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℂ → Ω → Fin 5) (hX : ∀ x, Measurable (X x))
    (F : ℝ → ℝ) (hF : Continuous F)
    (hcov : ∀ x y, x ≠ y → μ.real {ω | X x ω = X y ω} = F (dist x y))
    (hproper : ∀ x y, dist x y = 1 → ∀ᵐ ω ∂μ, X x ω ≠ X y ω) :
    ∃ d : ℂ → Fin 5, AEMeasurable d volume ∧ ∀ x y, dist x y = 1 → d x ≠ d y :=
  (coloring_of_regular_covariance μ X hX F hF hcov hproper).full
end ColorCov23
#print axioms ColorCov23.masks_of_regular_hues
#print axioms ColorCov23.conull5_of_regular_covariance
#print axioms ColorCov23.full5_of_regular_covariance
end

end
