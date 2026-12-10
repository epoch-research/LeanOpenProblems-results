import Mathlib

/-!
# Borel five-color extraction from vanishing local collision energy

`UpExtract.exists_borel_zero_collision` acts on the plane with a finite Borel
step measure. `UpExtract.exists_borel_zero_collision_circle` accepts a probability
on `Circle` and iterated integrals. `UpExtract.exists_borel_zero_collision_growing`
only needs the mass on the nth ball of the nth approximant to vanish.

There are two independent analytic interfaces:

* `exists_borel_zero_collision_of_double_ac`: for a symmetric probability law,
  assume *only* absolute continuity of the sum of two independent steps. No
  compact-operator lemma is required. The file proves strong convergence of
  the averaged masked fields. Riesz and sequentialization on a bounded weak-dual
  ball allow ordinary dominated convergence after testing against truncated
  Radon–Nikodym densities. The identity `∫ (S d)² = ∫ d · S²d` uses translation
  invariance of plane volume and symmetry of the step law.
* `exists_borel_zero_collision`: alternatively, supply `LocalCompactPairing`,
  a compact real L² operator for each window with the stated quadratic form.
  For unit steps the intended operator is `1_{B_R} S 1_{B_{R+2}}`.

Unit support and symmetry alone are not asserted to imply absolute continuity
of the two-step law, or compactness. Indeed discrete step laws need not smooth.

Multiplying all indicator fields by one positive global L² mask avoids any
choice of incompatible limits on overlapping boxes. Banach–Alaoglu and Riesz
give common weak limits along one ultrafilter. Norm-closed convex positivity
and the finite sum identity persist; their pointwise versions are arranged on
a Borel common conull set, with an explicit fallback elsewhere. Compactness
yields strong convergence of the operator images and thus convergence of each
local quadratic form. Selecting a positive coordinate (through the finite set
of support patterns) converts zero products into zero color coincidences.
-/

namespace UpExtract

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section

abbrev H := Lp ℝ 2 (volume : Measure ℂ)

/-- The joint law of a starting point in the radius-`R` window and a displacement. -/
def window (σ : Measure ℂ) (R : ℕ) : Measure (ℂ × ℂ) :=
  (volume.restrict (Metric.ball (0 : ℂ) (R : ℝ))).prod σ

instance (σ : Measure ℂ) [IsFiniteMeasure σ] (R : ℕ) : IsFiniteMeasure (window σ R) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (R : ℝ))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  unfold window
  infer_instance

/-- Unnormalized collision energy on a bounded window, counting all monochromatic edges. -/
def collision (σ : Measure ℂ) (R : ℕ) (b : ℂ → Fin 5) : ℝ :=
  ∫ p, (if b p.1 = b (p.1 + p.2) then (1 : ℝ) else 0) ∂window σ R

/-- One compact quadratic form per window, with the specified convolution pairing
on bounded Borel test fields. Symmetry and unit support need not be repeated as
hypotheses to the extraction theorem; they are relevant to constructing `K`. -/
def LocalCompactPairing (σ : Measure ℂ) : Prop :=
  ∀ R : ℕ, ∃ K : H →L[ℝ] H, IsCompactOperator K ∧
    ∀ (f : ℂ → ℝ) (hf : MemLp f 2 volume), Measurable f → (∀ x, f x ∈ Icc 0 1) →
      ⟪hf.toLp f, K (hf.toLp f)⟫_ℝ = ∫ p, f p.1 * f (p.1 + p.2) ∂window σ R

/-- One strictly positive square-integrable mask, common to all colors and windows. -/
def weight (x : ℂ) : ℝ := (1 + ‖x‖) ^ (-(3 : ℝ))

lemma measurable_weight : Measurable weight := by unfold weight; fun_prop

lemma weight_pos (x : ℂ) : 0 < weight x := Real.rpow_pos_of_pos (by positivity) _

lemma weight_le_one (x : ℂ) : weight x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)

lemma memLp_weight : MemLp weight 2 volume := by
  have hi : Integrable weight volume :=
    integrable_one_add_norm (by norm_num [Complex.finrank_real_complex])
  apply (memLp_two_iff_integrable_sq measurable_weight.aestronglyMeasurable).mpr
  apply hi.mono' (measurable_weight.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (weight_pos x).le (weight_le_one x)

end
end UpExtract

namespace UpExtract

open Filter Set Topology
open scoped InnerProductSpace
noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak convergence expressed using the ordinary continuous linear functionals. -/
def WeakLim (l : Filter I) (v : I → E) (g : E) : Prop :=
  ∀ L : StrongDual ℝ E, Tendsto (fun n ↦ L (v n)) l (𝓝 (L g))

/-- Every bounded family has a weak limit along **any prescribed** ultrafilter.
Thus the ultrafilter can be shared between all the color coordinates. -/
theorem exists_weakLim [CompleteSpace E] (U : Ultrafilter I) {v : I → E} {C : ℝ} (hb : ∀ n, ‖v n‖ ≤ C) :
    ∃ g : E, WeakLim (U : Filter I) v g := by
  let Φ : I → WeakDual ℝ E := fun n ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (v n))
  have hmem : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C ∈ U.map Φ := by
    apply Ultrafilter.mem_map.mpr
    apply Eventually.of_forall
    intro n
    change dist (InnerProductSpace.toDual ℝ E (v n)) 0 ≤ C
    simpa using hb n
  obtain ⟨z, _, hz⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) C).ultrafilter_le_nhds'
    (U.map Φ) hmem
  let g := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual z)
  refine ⟨g, fun L ↦ ?_⟩
  let y := (InnerProductSpace.toDual ℝ E).symm L
  have hz' : Tendsto Φ (U : Filter I) (𝓝 z) := hz
  have ht := ((WeakDual.eval_continuous y).tendsto z).comp hz'
  change Tendsto (fun n ↦ ⟪v n, y⟫_ℝ) (U : Filter I) (𝓝 (z y)) at ht
  have he (p : E) : ⟪p, y⟫_ℝ = L p := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
  have hg : z y = L g := (InnerProductSpace.toDual_symm_apply (x := y)
    (y := WeakDual.toStrongDual z)).symm.trans (he g)
  simpa only [he, hg] using ht

/-- Norm-closed convex constraints are preserved by weak limits. -/
theorem WeakLim.mem_closed_convex {l : Filter I} [l.NeBot] {v : I → E} {g : E}
    (hw : WeakLim l v g) {s : Set E} (hcv : Convex ℝ s) (hcl : IsClosed s)
    (hv : ∀ n, v n ∈ s) : g ∈ s := by
  by_contra h
  obtain ⟨L, r, hs, hr⟩ := geometric_hahn_banach_closed_point hcv hcl h
  exact hr.not_ge (le_of_tendsto' (hw L) fun n ↦ (hs _ (hv n)).le)

/-- A compact operator takes a bounded weak ultralimit to a norm ultralimit. -/
theorem WeakLim.compact_strong {U : Ultrafilter I} {v : I → E} {g : E}
    (hw : WeakLim (U : Filter I) v g) {C : ℝ} (hb : ∀ n, ‖v n‖ ≤ C)
    (K : E →L[ℝ] E) (hc : IsCompactOperator K) :
    Tendsto (fun n ↦ K (v n)) (U : Filter I) (𝓝 (K g)) := by
  obtain ⟨A, hA, hKA⟩ := hc.image_closedBall_subset_compact (f := K.toLinearMap) C
  have hmem : A ∈ U.map (fun n ↦ K (v n)) := Ultrafilter.mem_map.mpr <|
    Eventually.of_forall fun n ↦ hKA ⟨v n, by simpa using hb n, rfl⟩
  obtain ⟨z, _, hz⟩ := hA.ultrafilter_le_nhds' _ hmem
  have hz' : Tendsto (fun n ↦ K (v n)) (U : Filter I) (𝓝 z) := hz
  have he : z = K g := by
    apply ext_inner_left ℝ
    intro y
    let L := innerSL ℝ y
    exact tendsto_nhds_unique ((L.continuous.tendsto z).comp hz') (hw (L.comp K))
  rwa [← he]

/-- Weak continuity on a bounded family of the diagonal quadratic form of a
compact operator. There is no self-adjointness hypothesis. -/
theorem WeakLim.compact_quadratic {U : Ultrafilter I} {v : I → E} {g : E}
    (hw : WeakLim (U : Filter I) v g) {C : ℝ} (hb : ∀ n, ‖v n‖ ≤ C)
    (K : E →L[ℝ] E) (hc : IsCompactOperator K) :
    Tendsto (fun n ↦ ⟪v n, K (v n)⟫_ℝ) (U : Filter I) (𝓝 ⟪g, K g⟫_ℝ) := by
  have hk := hw.compact_strong hb K hc
  have h0 : Tendsto (fun n ↦ K (v n) - K g) (U : Filter I) (𝓝 0) := by
    simpa only [sub_self] using hk.sub (tendsto_const_nhds (x := K g))
  have h1 : Tendsto (fun n ↦ ⟪v n, K (v n) - K g⟫_ℝ) (U : Filter I) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n ↦ C * ‖K (v n) - K g‖)
    · exact fun n ↦ (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
    · simpa using h0.norm.const_mul C
  have h2 : Tendsto (fun n ↦ ⟪v n, K g⟫_ℝ) (U : Filter I) (𝓝 ⟪g, K g⟫_ℝ) := by
    simpa only [innerSL_apply_apply, real_inner_comm (K g)] using hw (innerSL ℝ (K g))
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using h1.add h2

end
end UpExtract

namespace UpExtract

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- Indicator of one color multiplied by the common strictly positive mask. -/
def field (b : ℂ → Fin 5) (i : Fin 5) (x : ℂ) : ℝ := if b x = i then weight x else 0

lemma measurable_field {b : ℂ → Fin 5} (hb : Measurable b) (i : Fin 5) :
    Measurable (field b i) :=
  Measurable.ite (measurableSet_eq_fun hb measurable_const) measurable_weight measurable_const

lemma field_bounds (b : ℂ → Fin 5) (i : Fin 5) (x : ℂ) : field b i x ∈ Icc 0 (weight x) := by
  by_cases h : b x = i <;> simp [field, h, (weight_pos x).le]

lemma sum_field (b : ℂ → Fin 5) (x : ℂ) : ∑ i, field b i x = weight x := by simp [field]

lemma memLp_field {b : ℂ → Fin 5} (hb : Measurable b) (i : Fin 5) : MemLp (field b i) 2 volume :=
  memLp_weight.mono' (measurable_field hb i).aestronglyMeasurable <| ae_of_all _ fun x ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (field_bounds b i x).1] using (field_bounds b i x).2

def fieldH {b : ℂ → Fin 5} (hb : Measurable b) (i : Fin 5) : H :=
  (memLp_field hb i).toLp (field b i)

lemma fieldH_ae {b : ℂ → Fin 5} (hb : Measurable b) (i : Fin 5) :
    ⇑(fieldH hb i) =ᵐ[volume] field b i := (memLp_field hb i).coeFn_toLp

lemma fieldH_bound {b : ℂ → Fin 5} (hb : Measurable b) (i : Fin 5) :
    ‖fieldH hb i‖ ≤ ‖memLp_weight.toLp weight‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [fieldH_ae hb i, memLp_weight.coeFn_toLp] with x h h'
  simpa only [h, h', Real.norm_eq_abs, abs_of_nonneg (field_bounds b i x).1,
    abs_of_pos (weight_pos x)] using (field_bounds b i x).2

lemma fieldH_nonneg {b : ℂ → Fin 5} (hb : Measurable b) (i : Fin 5) : 0 ≤ fieldH hb i := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [fieldH_ae hb i] with x h using h ▸ (field_bounds b i x).1

lemma sum_fieldH {b : ℂ → Fin 5} (hb : Measurable b) : ∑ i, fieldH hb i = memLp_weight.toLp weight := by
  apply Lp.ext
  have h : ∀ᵐ x : ℂ, ∀ i, fieldH hb i x = field b i x := ae_all_iff.mpr (fieldH_ae hb)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fieldH hb), h, memLp_weight.coeFn_toLp] with x h1 h2 h3
  exact h1.trans <| (Finset.sum_congr rfl fun i _ ↦ h2 i).trans ((sum_field b x).trans h3.symm)

private lemma convex_positive : Convex ℝ (Ici (0 : H)) := by
  intro f hf g hg a b ha hb _
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g,
    (Lp.coeFn_nonneg f).mpr hf, (Lp.coeFn_nonneg g).mpr hg] with x hadd hsm hsm' hf' hg'
  change 0 ≤ (a • f + b • g) x
  simpa only [hadd, Pi.add_apply, hsm, hsm', Pi.smul_apply, smul_eq_mul] using
    add_nonneg (mul_nonneg ha hf') (mul_nonneg hb hg')

/-- Simultaneous weak limits lie in the global weighted simplex in `L²`. -/
theorem weak_simplex (U : Ultrafilter ℕ) (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n)) :
    ∃ g : Fin 5 → H,
      (∀ i, WeakLim (U : Filter ℕ) (fun n ↦ fieldH (hb n) i) (g i)) ∧
      (∀ i, 0 ≤ g i) ∧ ∑ i, g i = memLp_weight.toLp weight := by
  choose g hw using fun i ↦ exists_weakLim U (fun n ↦ fieldH_bound (hb n) i)
  refine ⟨g, hw, fun i ↦ (hw i).mem_closed_convex convex_positive isClosed_Ici
    (fun n ↦ fieldH_nonneg (hb n) i), ?_⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  have ht := tendsto_finsetSum Finset.univ (fun i _ ↦ hw i L)
  have ht' : Tendsto (fun _ : ℕ ↦ L (memLp_weight.toLp weight)) (U : Filter ℕ)
      (𝓝 (L (∑ i, g i))) := by simpa only [← map_sum, sum_fieldH] using ht
  exact tendsto_nhds_unique ht' tendsto_const_nhds

/-- Simultaneous Borel representatives satisfying the simplex constraints
*everywhere*. On the single Borel null exceptional set use the all-zero-label
partition. The selected representatives still give precisely the weak limits. -/
theorem simplex_fields (U : Ultrafilter ℕ) (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n)) :
    ∃ (f : Fin 5 → ℂ → ℝ) (hf : ∀ i, MemLp (f i) 2 volume),
      (∀ i, Measurable (f i)) ∧ (∀ i x, f i x ∈ Icc 0 1) ∧
      (∀ x, ∑ i, f i x = weight x) ∧
      ∀ i, WeakLim (U : Filter ℕ) (fun n ↦ fieldH (hb n) i) ((hf i).toLp (f i)) := by
  classical
  obtain ⟨g, hw, hg, hs⟩ := weak_simplex U b hb
  let good : Set ℂ := (⋂ i, {x | 0 ≤ g i x}) ∩ {x | ∑ i, g i x = weight x}
  have h_good : MeasurableSet good := (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
      (Lp.stronglyMeasurable (g i)).measurable).inter <| measurableSet_eq_fun
      (Finset.univ.measurable_sum fun i _ ↦ (Lp.stronglyMeasurable (g i)).measurable) measurable_weight
  have h_ae : ∀ᵐ x : ℂ, x ∈ good := by
    have hpos : ∀ᵐ x : ℂ, ∀ i, 0 ≤ g i x := ae_all_iff.mpr fun i ↦ (Lp.coeFn_nonneg _).mpr (hg i)
    filter_upwards [hpos, Lp.coeFn_fun_finsetSum Finset.univ g, memLp_weight.coeFn_toLp] with x hx h1 h2
    exact ⟨mem_iInter.mpr hx, h1.symm.trans (hs ▸ h2)⟩
  let f : Fin 5 → ℂ → ℝ := fun i x ↦ if x ∈ good then g i x else field (fun _ ↦ 0) i x
  have hfg (i : Fin 5) : f i =ᵐ[volume] ⇑(g i) := h_ae.mono fun x hx ↦ if_pos hx
  have hf (i : Fin 5) : MemLp (f i) 2 volume := (memLp_congr_ae (hfg i)).2 (Lp.memLp (g i))
  have hsum (x : ℂ) : ∑ i, f i x = weight x := by
    by_cases hx : x ∈ good
    · simpa only [f, if_pos hx] using (show ∑ i, g i x = weight x from hx.2)
    · simpa only [f, if_neg hx] using sum_field (fun _ ↦ 0) x
  have hpos (i : Fin 5) (x : ℂ) : 0 ≤ f i x := by
    by_cases hx : x ∈ good
    · simpa only [f, if_pos hx] using (show 0 ≤ g i x from mem_iInter.mp hx.1 i)
    · simpa only [f, if_neg hx] using (field_bounds (fun _ ↦ 0) i x).1
  refine ⟨f, hf, fun i ↦ Measurable.ite h_good (Lp.stronglyMeasurable (g i)).measurable
    (measurable_field measurable_const _), fun i x ↦ ⟨hpos i x, ?_⟩, hsum, fun i ↦ ?_⟩
  · calc
      f i x ≤ ∑ j, f j x := Finset.single_le_sum (fun j _ ↦ hpos j x) (Finset.mem_univ i)
      _ ≤ 1 := (hsum x).le.trans (weight_le_one x)
  · have he : (hf i).toLp (f i) = g i := Lp.ext ((hf i).coeFn_toLp.trans (hfg i))
    rw [he]; exact hw i

end
end UpExtract

namespace UpExtract
open Filter Set Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- The mixed-point product of a `[0,1]`-valued Borel field is integrable on every window. -/
lemma product_integrable {σ : Measure ℂ} [IsFiniteMeasure σ] (R : ℕ) {f : ℂ → ℝ}
    (hm : Measurable f) (h : ∀ x, f x ∈ Icc 0 1) :
    Integrable (fun p : ℂ × ℂ ↦ f p.1 * f (p.1 + p.2)) (window σ R) := by
  apply Integrable.of_bound ((hm.comp measurable_fst).mul
    (hm.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable 1
  filter_upwards with p
  change ‖f p.1 * f (p.1 + p.2)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h _).1 (h _).1)]
  exact mul_le_one₀ (h _).2 (h _).1 (h _).2

private lemma integrable_collision {σ : Measure ℂ} [IsFiniteMeasure σ] (R : ℕ) {b : ℂ → Fin 5}
    (hb : Measurable b) : Integrable (fun p : ℂ × ℂ ↦
      if b p.1 = b (p.1 + p.2) then (1 : ℝ) else 0) (window σ R) := by
  apply Integrable.of_bound (Measurable.ite (measurableSet_eq_fun (hb.comp measurable_fst)
    (hb.comp (measurable_fst.add measurable_snd))) measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with p
  split_ifs <;> norm_num

lemma collision_eq_iterated {σ : Measure ℂ} [IsFiniteMeasure σ] (R : ℕ) {b : ℂ → Fin 5}
    (hb : Measurable b) : collision σ R b = ∫ x in Metric.ball (0 : ℂ) (R : ℝ),
      ∫ u, (if b x = b (x+u) then (1 : ℝ) else 0) ∂σ :=
  integral_prod _ (integrable_collision R hb)

private lemma field_unit_bounds (b : ℂ → Fin 5) (i : Fin 5) (x : ℂ) : field b i x ∈ Icc 0 1 :=
  ⟨(field_bounds b i x).1, (field_bounds b i x).2.trans (weight_le_one x)⟩

/-- Weighted monochromatic mass of any *one* color is bounded by the usual
(unweighted, all-colors) collision energy. -/
lemma field_energy_le {σ : Measure ℂ} [IsFiniteMeasure σ] (R : ℕ) {b : ℂ → Fin 5}
    (hb : Measurable b) (i : Fin 5) :
    (∫ p, field b i p.1 * field b i (p.1 + p.2) ∂window σ R) ≤ collision σ R b := by
  apply integral_mono (product_integrable R (measurable_field hb i) (field_unit_bounds b i))
    (integrable_collision R hb)
  intro p
  by_cases h1 : b p.1 = i <;> by_cases h2 : b (p.1 + p.2) = i
  · simpa only [field, if_pos h1, if_pos h2, if_pos (h1.trans h2.symm)] using
      mul_le_one₀ (weight_le_one p.1) (weight_pos (p.1+p.2)).le (weight_le_one _)
  all_goals simp [field, h1, h2] <;> split_ifs <;> norm_num

/-- Vanishing energy supplies a simultaneous global family of Borel fields
summing to the strictly positive mask and having zero products on a.e. edges
of *each* window. -/
theorem zero_energy_fields (σ : Measure ℂ) [IsFiniteMeasure σ] (hop : LocalCompactPairing σ)
    (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n))
    (he : ∀ R, Tendsto (fun n ↦ collision σ R (b n)) atTop (𝓝 0)) :
    ∃ f : Fin 5 → ℂ → ℝ, (∀ i, Measurable (f i)) ∧ (∀ x, ∑ i, f i x = weight x) ∧
      ∀ R, ∀ᵐ p ∂window σ R, ∀ i, f i p.1 * f i (p.1 + p.2) = 0 := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨f, hf, hm, h01, hs, hw⟩ := simplex_fields U b hb
  refine ⟨f, hm, hs, fun R ↦ ae_all_iff.mpr (fun i ↦ ?_)⟩
  obtain ⟨K, hK, hk⟩ := hop R
  have hlim := (hw i).compact_quadratic (fun n ↦ fieldH_bound (hb n) i) K hK
  have hzero : Tendsto (fun n ↦ ⟪fieldH (hb n) i, K (fieldH (hb n) i)⟫_ℝ) (U : Filter ℕ) (𝓝 0) := by
    apply squeeze_zero _ _ ((he R).mono_left (Ultrafilter.of_le atTop))
    · intro n
      rw [fieldH, hk _ _ (measurable_field (hb n) _) (field_unit_bounds _ _)]
      exact integral_nonneg fun p ↦ mul_nonneg (field_bounds _ _ _).1 (field_bounds _ _ _).1
    · intro n
      rw [fieldH, hk _ _ (measurable_field (hb n) _) (field_unit_bounds _ _)]
      exact field_energy_le R (hb n) i
  have hdiag := tendsto_nhds_unique hlim hzero
  rw [hk (f i) (hf i) (hm i) (h01 i)] at hdiag
  exact (integral_eq_zero_iff_of_nonneg (fun p ↦ mul_nonneg (h01 i _).1 (h01 i _).1)
    (product_integrable R (hm i) (h01 i))).mp hdiag

end
end UpExtract

namespace UpExtract
open Filter Set Topology MeasureTheory
noncomputable section

/-- Borel positive-coordinate selection. The selection itself factors through
the finite space of Boolean support patterns, not an arbitrary choice on `ℂ`. -/
theorem select_positive (f : Fin 5 → ℂ → ℝ) (hm : ∀ i, Measurable (f i))
    (hs : ∀ x, ∑ i, f i x = weight x) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ x, 0 < f (c x) x := by
  classical
  let pattern (x : ℂ) (i : Fin 5) : Bool := decide (0 < f i x)
  have hp : Measurable pattern := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simpa [pattern, preimage] using measurableSet_lt measurable_const (hm i)
  let select (s : Fin 5 → Bool) : Fin 5 := if h : ∃ i, s i = true then h.choose else 0
  refine ⟨select ∘ pattern, (measurable_of_countable select).comp hp, fun x ↦ ?_⟩
  have hex : ∃ i, 0 < f i x := by
    by_contra! hn
    exact (weight_pos x).not_ge <| (hs x).symm.trans_le (Finset.sum_nonpos fun j _ ↦ hn j)
  have h : ∃ i, pattern x i = true := hex.imp fun i hi ↦ decide_eq_true hi
  have he : pattern x (select (pattern x)) = true := by simpa only [select, dif_pos h] using h.choose_spec
  exact of_decide_eq_true he

/-- The countable windows exhaust the whole plane; no limit, stationarity, or
choice of origin for the coloring is used here. -/
lemma ae_of_windows {σ : Measure ℂ} [SFinite σ] {P : ℂ → ℂ → Prop}
    (h : ∀ R, ∀ᵐ p ∂window σ R, P p.1 p.2) : ∀ᵐ x : ℂ, ∀ᵐ u ∂σ, P x u := by
  have hR (R : ℕ) : ∀ᵐ x : ℂ, x ∈ Metric.ball (0 : ℂ) (R : ℝ) → ∀ᵐ u ∂σ, P x u :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp <| Measure.ae_ae_of_ae_prod (h R)
  filter_upwards [ae_all_iff.mpr hR] with x hx
  obtain ⟨R, hR'⟩ := exists_nat_gt (dist x 0)
  exact hx R hR'

/-- Positive-coordinate rounding of the zero edge products on all windows. -/
theorem round_zero_energy {σ : Measure ℂ} [SFinite σ] (f : Fin 5 → ℂ → ℝ)
    (hm : ∀ i, Measurable (f i)) (hs : ∀ x, ∑ i, f i x = weight x)
    (hz : ∀ R, ∀ᵐ p ∂window σ R, ∀ i, f i p.1 * f i (p.1 + p.2) = 0) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ᵐ x : ℂ, ∀ᵐ u ∂σ, c x ≠ c (x+u) := by
  obtain ⟨c, hc, hp⟩ := select_positive f hm hs
  refine ⟨c, hc, ae_of_windows (fun R ↦ (hz R).mono fun p ha he ↦ ?_)⟩
  have h := hp (p.1+p.2)
  rw [← he] at h
  exact (mul_pos (hp p.1) h).ne' (ha _)

end
end UpExtract

namespace UpExtract
open Filter Set Topology MeasureTheory
noncomputable section

/-- **Local weak-extraction bridge**, with ordinary plane volume and the step
measure `σ` on `ℂ`. It suffices to assume convergence on the integer-radius balls.
No measurability of any weakly converging sequence on a function space is needed. -/
theorem exists_borel_zero_collision (σ : Measure ℂ) [IsFiniteMeasure σ]
    (hop : LocalCompactPairing σ) (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n))
    (he : ∀ R, Tendsto (fun n ↦ collision σ R (b n)) atTop (𝓝 0)) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ᵐ x : ℂ, ∀ᵐ u ∂σ, c x ≠ c (x+u) := by
  obtain ⟨f, hm, hs, hz⟩ := zero_energy_fields σ hop b hb he
  exact round_zero_energy f hm hs hz

lemma collision_eq_mass {σ : Measure ℂ} (R : ℕ) {b : ℂ → Fin 5} (hb : Measurable b) :
    collision σ R b = (window σ R).real {p | b p.1 = b (p.1+p.2)} := by
  let s : Set (ℂ × ℂ) := {p | b p.1 = b (p.1+p.2)}
  have h : MeasurableSet s := measurableSet_eq_fun (hb.comp measurable_fst)
    (hb.comp (measurable_fst.add measurable_snd))
  simpa [s, collision, indicator_apply] using integral_indicator_one (μ := window σ R) h

/-- Unnormalized mass on the growing ball bounds mass on any fixed ball eventually. -/
lemma collision_tendsto_of_growing (σ : Measure ℂ) [IsFiniteMeasure σ]
    (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n))
    (he : Tendsto (fun n ↦ collision σ n (b n)) atTop (𝓝 0)) :
    ∀ R, Tendsto (fun n ↦ collision σ R (b n)) atTop (𝓝 0) := by
  intro R
  apply squeeze_zero' _ _ he
  · filter_upwards with n
    rw [collision_eq_mass _ (hb n)]
    exact ENNReal.toReal_nonneg
  · filter_upwards [eventually_ge_atTop R] with n hn
    rw [collision_eq_mass R (hb n), collision_eq_mass n (hb n)]
    have hle : window σ R ≤ window σ n :=
      Measure.prod_mono (Measure.restrict_mono_set volume (Metric.ball_subset_ball (by exact_mod_cast hn))) le_rfl
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hle _)

/-- An alternative input often obtained from mesh approximants: it suffices that
one sequence of *expanding* windows has unnormalized mass tending to zero. -/
theorem exists_borel_zero_collision_growing (σ : Measure ℂ) [IsFiniteMeasure σ]
    (hop : LocalCompactPairing σ) (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n))
    (he : Tendsto (fun n ↦ collision σ n (b n)) atTop (𝓝 0)) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ᵐ x : ℂ, ∀ᵐ u ∂σ, c x ≠ c (x+u) :=
  exists_borel_zero_collision σ hop b hb (collision_tendsto_of_growing σ b hb he)

/-- Fubini adapter for displacement laws supplied on a parameter space such as `Circle`. -/
lemma collision_map_eq_iterated {A : Type*} [MeasurableSpace A] (σ : Measure A) [IsFiniteMeasure σ]
    {u : A → ℂ} (hu : Measurable u) (R : ℕ) {b : ℂ → Fin 5} (hb : Measurable b) :
    collision (σ.map u) R b = ∫ x in Metric.ball (0 : ℂ) (R : ℝ),
      ∫ v, (if b x = b (x+u v) then (1 : ℝ) else 0) ∂σ := by
  rw [collision_eq_iterated R hb]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_map hu.aemeasurable <| (Measurable.ite (measurableSet_eq_fun measurable_const
    (hb.comp (measurable_const.add measurable_id))) measurable_const measurable_const).aestronglyMeasurable

/-- Direct circle version of the bridge, taking iterated collision integrals as input. -/
theorem exists_borel_zero_collision_circle [MeasurableSpace Circle] [BorelSpace Circle]
    (σ : Measure Circle) [IsProbabilityMeasure σ] (hop : LocalCompactPairing (σ.map (fun u : Circle ↦ (u : ℂ))))
    (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n))
    (he : ∀ R : ℕ, Tendsto (fun n ↦ ∫ x in Metric.ball (0 : ℂ) (R : ℝ),
      ∫ u : Circle, (if b n x = b n (x+(u:ℂ)) then (1 : ℝ) else 0) ∂σ) atTop (𝓝 0)) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ᵐ x : ℂ, ∀ᵐ u : Circle ∂σ, c x ≠ c (x+(u:ℂ)) := by
  have hu : Measurable (fun u : Circle ↦ (u : ℂ)) := by fun_prop
  have he' R : Tendsto (fun n ↦ collision (σ.map (fun u : Circle ↦ (u : ℂ))) R (b n)) atTop (𝓝 0) :=
    Tendsto.congr (fun n ↦ (collision_map_eq_iterated σ hu R (hb n)).symm) (he R)
  obtain ⟨c, hc, hz⟩ := exists_borel_zero_collision _ hop b hb he'
  exact ⟨c, hc, hz.mono fun x hx ↦ ae_of_ae_map hu.aemeasurable hx⟩

end
end UpExtract


namespace UpExtract
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section

/-- On bounded color families, the common weak ultralimit can also be reached by a subsequence. -/
theorem seq_of_weak_family {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {a : ℕ → Fin 5 → H} {g : Fin 5 → H} {C : ℝ} (ha : ∀ n i, ‖a n i‖ ≤ C)
    (hg : ∀ i, WeakLim (U : Filter ℕ) (fun n ↦ a n i) (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, WeakLim atTop (fun n ↦ a (φ n) i) (g i) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let D := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C
  have hc : IsCompact D := WeakDual.isCompact_closedBall _ _
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let : TopologicalSpace.MetrizableSpace D := WeakDual.metrizable_of_isCompact ℝ H D hc
  let v : ℕ → (Fin 5 → D) := fun n i ↦ ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (a n i)), by
    change dist (InnerProductSpace.toDual ℝ H (a n i)) 0 ≤ C; simpa using ha n i⟩
  obtain ⟨z, _, hz⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map v) (Ultrafilter.mem_map.mpr (univ_mem : univ ∈ (U : Filter ℕ)))
  have hz' : Tendsto v (U : Filter ℕ) (𝓝 z) := hz
  obtain ⟨φ, hφ, hv⟩ := (hz'.mapClusterPt.mono hU).tendsto_subseq
  refine ⟨φ, hφ, fun i L ↦ ?_⟩
  let y := (InnerProductSpace.toDual ℝ H).symm L
  let F : (Fin 5 → D) → ℝ := fun w ↦ (w i).1 y
  have hF : Continuous F := (WeakDual.eval_continuous y).comp
    (continuous_subtype_val.comp (continuous_apply i))
  have he (n : ℕ) : F (v n) = L (a n i) := by
    change ⟪a n i, y⟫_ℝ = L (a n i)
    exact (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
  have ht : Tendsto (fun n ↦ L (a n i)) (U : Filter ℕ) (𝓝 (F z)) := by
    simpa only [Function.comp_def, he] using (hF.tendsto z).comp hz'
  have hze := tendsto_nhds_unique ht (hg i L)
  simpa only [Function.comp_def, he, hze] using (hF.tendsto z).comp hv

/-- The integral against an `L²` test is the Riesz pairing for the given representatives. -/
lemma inner_toLp_real {f g : ℂ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x := by
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp only [Real.inner_apply, h1, h2]

/-- Weak convergence of uniformly bounded fields suffices for testing against
any finite absolutely continuous measure (truncate its L¹ Radon–Nikodym density). -/
theorem tendsto_integral_ac {d : ℕ → ℂ → ℝ} (hd : ∀ n, MemLp (d n) 2 volume)
    (hw : WeakLim atTop (fun n ↦ (hd n).toLp (d n)) 0) (hb : ∀ n x, ‖d n x‖ ≤ 1)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hac : ν ≪ volume) :
    Tendsto (fun n ↦ ∫ x, d n x ∂ν) atTop (𝓝 0) := by
  let ρ := fun x ↦ (ν.rnDeriv volume x).toReal
  have hm : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hi : Integrable ρ volume := Measure.integrable_toReal_rnDeriv
  have hp (x : ℂ) : 0 ≤ ρ x := ENNReal.toReal_nonneg
  let q (m : ℕ) (x : ℂ) := min (ρ x) (m : ℝ)
  have qm m : Measurable (q m) := hm.min measurable_const
  have qp (m : ℕ) (x : ℂ) : 0 ≤ q m x := le_min (hp x) (Nat.cast_nonneg _)
  have qle (m : ℕ) (x : ℂ) : q m x ≤ ρ x := min_le_left ..
  have qi m : Integrable (q m) volume := hi.mono' (qm m).aestronglyMeasurable <| ae_of_all _ fun x ↦
    (Real.norm_of_nonneg (qp m x)).trans_le (qle m x)
  have qt m : MemLp (q m) 2 volume := by
    apply (memLp_two_iff_integrable_sq (qm m).aestronglyMeasurable).mpr
    apply (hi.const_mul (m : ℝ)).mono' ((qm m).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul (min_le_right ..) (qle m x) (qp m x) (Nat.cast_nonneg _)
  have htail : Tendsto (fun m ↦ ∫ x, ρ x - q m x) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
      (F := fun m x ↦ ρ x - q m x) (f := fun _ ↦ 0) ρ
      (fun m ↦ (hm.sub (qm m)).aestronglyMeasurable) hi (fun m ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (qle m x))]; exact sub_le_self _ (qp m x))
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <|
        ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (ρ x)).mono fun m h ↦ by simp [q, min_eq_left h])
    simpa using hdom
  have htest (m : ℕ) : Tendsto (fun n ↦ ∫ x, q m x * d n x) atTop (𝓝 0) := by
    simpa only [innerSL_apply_apply, inner_zero_right, inner_toLp_real] using hw (innerSL ℝ ((qt m).toLp (q m)))
  have herror (m n : ℕ) : |(∫ x, d n x ∂ν) - (∫ x, q m x * d n x)| ≤ ∫ x, ρ x - q m x := by
    rw [← integral_toReal_rnDeriv_mul hac]
    change |(∫ x, ρ x * d n x) - (∫ x, q m x * d n x)| ≤ _
    rw [← integral_sub (hi.mul_bdd (hd n).1 (ae_of_all _ (hb n))) ((qi m).mul_bdd (hd n).1 (ae_of_all _ (hb n)))]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hi.sub (qi m))
    filter_upwards with x
    rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (qle m x))]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (qle m x)) (hb n x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm'⟩ := ((Metric.tendsto_nhds.mp htail) (ε / 2) (half_pos hε)).exists
  filter_upwards [(Metric.tendsto_nhds.mp (htest m)) (ε / 2) (half_pos hε)] with n hn
  calc
    dist (∫ x, d n x ∂ν) 0 ≤ dist (∫ x, d n x ∂ν) (∫ x, q m x * d n x) + dist _ 0 := dist_triangle ..
    _ < ε := by
      simp only [Real.dist_eq] at hm' hn ⊢
      have h := herror m n
      have hh := le_abs_self ((∫ x, ρ x - q m x) - 0)
      linarith

end
end UpExtract

namespace UpExtract
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section

/-- Arithmetic displacement average on the plane. -/
def avg (σ : Measure ℂ) (f : ℂ → ℝ) (x : ℂ) : ℝ := ∫ u, f (x+u) ∂σ

def doubleStep (σ : Measure ℂ) : Measure ℂ := (σ.prod σ).map (fun p : ℂ × ℂ ↦ p.1+p.2)

instance (σ : Measure ℂ) [IsFiniteMeasure σ] : IsFiniteMeasure (doubleStep σ) := by unfold doubleStep; infer_instance

lemma avg_measurable (σ : Measure ℂ) [SFinite σ] {f : ℂ → ℝ} (hm : Measurable f) : Measurable (avg σ f) :=
  (hm.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma avg_bound {σ : Measure ℂ} [IsProbabilityMeasure σ] {f : ℂ → ℝ} {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) (x : ℂ) : ‖avg σ f x‖ ≤ C := by
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    ∫ u, ‖f (x+u)‖ ∂σ ≤ ∫ _ : ℂ, C ∂σ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const _) (ae_of_all _ fun _ ↦ hb _)
    _ = C := by simp

lemma avg_integrable (σ : Measure ℂ) [IsFiniteMeasure σ] {f : ℂ → ℝ} (hm : Measurable f)
    (hi : Integrable f volume) : Integrable (avg σ f) volume := by
  have hm' : Measurable (fun p : ℂ × ℂ ↦ f (p.1+p.2)) := hm.comp (measurable_fst.add measurable_snd)
  apply Integrable.integral_prod_left (f := fun p : ℂ × ℂ ↦ f (p.1+p.2))
  apply (integrable_prod_iff' hm'.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun u ↦ ((measurePreserving_add_right volume u).integrable_comp hi.1).2 hi), ?_⟩
  simpa only [integral_add_right_eq_self (fun x ↦ ‖f x‖)] using
    (integrable_const (∫ x : ℂ, ‖f x‖) : Integrable (fun _ : ℂ ↦ ∫ x : ℂ, ‖f x‖) σ)

/-- The symmetric averaging form, proved at the level of representatives by
Fubini, translation invariance of volume and reversal of the step law. -/
lemma avg_swap {σ : Measure ℂ} [IsFiniteMeasure σ] [σ.IsNegInvariant] {f g : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (fi : Integrable f volume) (gi : Integrable g volume)
    {C D : ℝ} (fb : ∀ x, ‖f x‖ ≤ C) (gb : ∀ x, ‖g x‖ ≤ D) :
    (∫ x, f x * avg σ g x) = ∫ x, avg σ f x * g x := by
  have int1 : Integrable (fun p : ℂ × ℂ ↦ f p.1 * g (p.1+p.2)) (volume.prod σ) :=
    (fi.comp_fst σ).mul_bdd (hg.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable (ae_of_all _ fun _ ↦ gb _)
  have int2 : Integrable (fun p : ℂ × ℂ ↦ f (p.1+p.2) * g p.1) (volume.prod σ) :=
    (gi.comp_fst σ).bdd_mul (hf.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable (ae_of_all _ fun _ ↦ fb _)
  calc
    (∫ x, f x * avg σ g x) = ∫ x, ∫ u, f x * g (x+u) ∂σ := by simp only [integral_const_mul, avg]
    _ = ∫ u, ∫ x, f x * g (x+u) ∂volume ∂σ := integral_integral_swap int1
    _ = ∫ u, ∫ x, f (x+(-u)) * g x ∂volume ∂σ := by
      apply integral_congr_ae; filter_upwards with u
      simpa only [add_neg_cancel_right] using
        (integral_add_right_eq_self (fun x ↦ f (x+(-u)) * g x) u)
    _ = ∫ u, ∫ x, f (x+u) * g x ∂volume ∂σ := integral_neg_eq_self (fun u ↦ ∫ x, f (x+u) * g x) σ
    _ = ∫ x, ∫ u, f (x+u) * g x ∂σ := (integral_integral_swap int2).symm
    _ = _ := by simp only [integral_mul_const, avg]

lemma avg_avg (σ : Measure ℂ) [IsFiniteMeasure σ] {f : ℂ → ℝ} (hm : Measurable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (x : ℂ) : avg σ (avg σ f) x = avg (doubleStep σ) f x := by
  unfold avg doubleStep
  have hmx : Measurable (fun z : ℂ ↦ f (x+z)) := hm.comp (measurable_const.add measurable_id)
  rw [integral_map (φ := fun p : ℂ × ℂ ↦ p.1+p.2) (measurable_fst.add measurable_snd).aemeasurable hmx.aestronglyMeasurable]
  rw [integral_prod]
  · simp only [add_assoc]
  · apply Integrable.of_bound ((hmx.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable) C
    exact ae_of_all _ fun _ ↦ hb _

/-- Local quadratic averages of the square of the one-step images reduce to
a pairing against a two-step absolutely continuous measure. -/
lemma square_avg (σ : Measure ℂ) [IsProbabilityMeasure σ] [σ.IsNegInvariant] {f : ℂ → ℝ}
    (hm : Measurable f) (hi : Integrable f volume) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x, (avg σ f x)^2) = ∫ x, f x * avg (doubleStep σ) f x := by
  have h := (avg_swap (σ := σ) hm (avg_measurable σ hm) hi (avg_integrable σ hm hi) hb
    (avg_bound hb)).symm
  simpa only [sq, avg_avg σ hm hb] using h

end
end UpExtract

namespace UpExtract
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section

lemma integrable_weight : Integrable weight volume :=
  integrable_one_add_norm (by norm_num [Complex.finrank_real_complex])

lemma integrable_of_mask {d : ℂ → ℝ} (hm : Measurable d) (hb : ∀ x, ‖d x‖ ≤ weight x) :
    Integrable d volume := integrable_weight.mono' hm.aestronglyMeasurable (ae_of_all _ hb)

lemma memLp_avg {σ : Measure ℂ} [IsProbabilityMeasure σ] {d : ℂ → ℝ} (hm : Measurable d)
    (hb : ∀ x, ‖d x‖ ≤ weight x) : MemLp (avg σ d) 2 volume := by
  apply (memLp_two_iff_integrable_sq (avg_measurable σ hm).aestronglyMeasurable).mpr
  simpa only [sq] using (avg_integrable σ hm (integrable_of_mask hm hb)).mul_bdd
    (avg_measurable σ hm).aestronglyMeasurable (ae_of_all _ (avg_bound fun x ↦ (hb x).trans (weight_le_one x)))

lemma doubleStep_prob (σ : Measure ℂ) [IsProbabilityMeasure σ] : IsProbabilityMeasure (doubleStep σ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

/-- For masked uniformly bounded fields, symmetry and absolute continuity of
`σ * σ` give *strong* convergence of the one-step averages without an abstract
operator compactness assumption. -/
theorem strong_avg_of_double_ac {σ : Measure ℂ} [IsProbabilityMeasure σ] [σ.IsNegInvariant]
    (hac : doubleStep σ ≪ volume) {d : ℕ → ℂ → ℝ} (hm : ∀ n, Measurable (d n))
    (hb : ∀ n x, ‖d n x‖ ≤ weight x) (hd : ∀ n, MemLp (d n) 2 volume)
    (hw : WeakLim atTop (fun n ↦ (hd n).toLp (d n)) 0) :
    Tendsto (fun n ↦ (memLp_avg (hm n) (hb n)).toLp (avg σ (d n))) atTop (𝓝 0) := by
  let ν := doubleStep σ
  have : IsProbabilityMeasure ν := doubleStep_prob _
  have hb1 n x : ‖d n x‖ ≤ 1 := (hb n x).trans (weight_le_one x)
  have hpt (x : ℂ) : Tendsto (fun n ↦ avg ν (d n) x) atTop (𝓝 0) := by
    have htr : Measurable (fun z : ℂ ↦ x+z) := measurable_const.add measurable_id
    have hν : ν.map (fun z ↦ x+z) ≪ volume :=
      (measurePreserving_add_left volume x).map_eq ▸ hac.map htr
    refine Tendsto.congr (fun n ↦ ?_) (tendsto_integral_ac hd hw hb1 hν)
    exact integral_map htr.aemeasurable (hm n).aestronglyMeasurable
  have hres : Tendsto (fun n ↦ ∫ x, d n x * avg ν (d n) x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
      (F := fun n x ↦ d n x * avg ν (d n) x) (f := fun _ ↦ 0) weight
      (fun n ↦ ((hm n).mul (avg_measurable ν (hm n))).aestronglyMeasurable) integrable_weight
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (avg_bound (hb1 n) x)).trans (hb n x))
      (ae_of_all _ fun x ↦ squeeze_zero_norm (a := fun n ↦ ‖avg ν (d n) x‖) (fun n ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb1 n x)) (by simpa using (hpt x).norm))
  let v (n : ℕ) := (memLp_avg (hm n) (hb n)).toLp (avg σ (d n))
  have he n : ‖v n‖^2 = ∫ x, d n x * avg ν (d n) x := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_real]
    simpa only [sq] using square_avg σ (hm n) (integrable_of_mask (hm n) (hb n)) (hb1 n)
  have hsq : Tendsto (fun n ↦ ‖v n‖^2) atTop (𝓝 0) := Tendsto.congr (fun n ↦ (he n).symm) hres
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end
end UpExtract

namespace UpExtract
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section

lemma indicator_pair {f g : ℂ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    {s : Set ℂ} (hs : MeasurableSet s) :
    ⟪(hf.indicator hs).toLp (s.indicator f), hg.toLp g⟫_ℝ = ∫ x in s, f x * g x := by
  rw [inner_toLp_real, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ s <;> simp [h]

lemma integral_field_avg {σ : Measure ℂ} [IsFiniteMeasure σ] (R : ℕ) {f : ℂ → ℝ}
    (hm : Measurable f) (hb : ∀ x, f x ∈ Icc 0 1) :
    (∫ p, f p.1 * f (p.1+p.2) ∂window σ R) = ∫ x in Metric.ball (0 : ℂ) (R : ℝ), f x * avg σ f x := by
  calc
    _ = ∫ x in Metric.ball (0 : ℂ) (R : ℝ), ∫ u, f x * f (x+u) ∂σ := integral_prod _ (product_integrable R hm hb)
    _ = _ := by simp only [integral_const_mul, avg]

private lemma swap_cut {a t : ℂ → ℝ} (ha : MemLp a 2 volume) (ht : MemLp t 2 volume)
    {s : Set ℂ} (hs : MeasurableSet s) :
    ⟪(ht.indicator hs).toLp (s.indicator t), ha.toLp a⟫_ℝ =
      ⟪(ha.indicator hs).toLp (s.indicator a), ht.toLp t⟫_ℝ := by
  rw [indicator_pair ht ha hs, indicator_pair ha ht hs]; simp only [mul_comm]

/-- The specific local quadratic forms are weakly sequentially continuous on
masked simplex fields if the symmetric probability has an absolutely continuous
sum of two independent steps. -/
theorem diagonal_of_double_ac {σ : Measure ℂ} [IsProbabilityMeasure σ] [σ.IsNegInvariant]
    (hac : doubleStep σ ≪ volume) (R : ℕ) {a : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (ha : ∀ n, MemLp (a n) 2 volume) (hf : MemLp f 2 volume)
    (am : ∀ n, Measurable (a n)) (fm : Measurable f)
    (ab : ∀ n x, a n x ∈ Icc 0 (weight x)) (fb : ∀ x, f x ∈ Icc 0 (weight x))
    (hw : WeakLim atTop (fun n ↦ (ha n).toLp (a n)) (hf.toLp f)) :
    Tendsto (fun n ↦ ∫ p, a n p.1 * a n (p.1+p.2) ∂window σ R) atTop
      (𝓝 (∫ p, f p.1 * f (p.1+p.2) ∂window σ R)) := by
  let d n := a n - f
  have dm n : Measurable (d n) := (am n).sub fm
  have hd n : MemLp (d n) 2 volume := (ha n).sub hf
  have db n x : ‖d n x‖ ≤ weight x := by
    apply abs_sub_le_iff.mpr
    exact ⟨(sub_le_self _ (fb x).1).trans (ab n x).2, (sub_le_self _ (ab n x).1).trans (fb x).2⟩
  have wd : WeakLim atTop (fun n ↦ (hd n).toLp (d n)) 0 := by
    intro L
    have he n : (hd n).toLp (d n) = (ha n).toLp (a n) - hf.toLp f := (ha n).toLp_sub hf
    simpa only [he, map_sub, map_zero, sub_self] using (hw L).sub_const (L (hf.toLp f))
  let s := Metric.ball (0 : ℂ) (R : ℝ)
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have ab' n x : ‖a n x‖ ≤ weight x := (Real.norm_of_nonneg (ab n x).1).trans_le (ab n x).2
  have fb' x : ‖f x‖ ≤ weight x := (Real.norm_of_nonneg (fb x).1).trans_le (fb x).2
  let A n := ((ha n).indicator hs).toLp (s.indicator (a n))
  let F := (hf.indicator hs).toLp (s.indicator f)
  let T n := (memLp_avg (σ := σ) (am n) (ab' n)).toLp (avg σ (a n))
  let G := (memLp_avg (σ := σ) fm fb').toLp (avg σ f)
  let D n := (memLp_avg (σ := σ) (dm n) (db n)).toLp (avg σ (d n))
  have hDT n : D n = T n - G := by
    apply Lp.ext
    filter_upwards [(memLp_avg (σ := σ) (dm n) (db n)).coeFn_toLp, Lp.coeFn_sub (T n) G,
      (memLp_avg (σ := σ) (am n) (ab' n)).coeFn_toLp, (memLp_avg (σ := σ) fm fb').coeFn_toLp]
      with x h1 h2 h3 h4
    exact h1.trans <| (integral_sub
      (Integrable.of_bound ((am n).comp (measurable_const.add measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ (ab' n (x+u)).trans (weight_le_one _)))
      (Integrable.of_bound (fm.comp (measurable_const.add measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ (fb' (x+u)).trans (weight_le_one _)))).trans (by rw [h2]; exact congrArg₂ (· - ·) h3.symm h4.symm)
  have hstrong : Tendsto (fun n ↦ T n - G) atTop (𝓝 0) :=
    Tendsto.congr hDT (strong_avg_of_double_ac hac dm db hd wd)
  have hC n : ‖A n‖ ≤ ‖memLp_weight.toLp weight‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [((ha n).indicator hs).coeFn_toLp, memLp_weight.coeFn_toLp] with x h1 h2
    rw [h1, h2, Real.norm_of_nonneg (weight_pos _).le]
    by_cases hx : x ∈ s
    · simpa only [indicator_of_mem hx] using ab' n x
    · simp [indicator_of_notMem hx, (weight_pos x).le]
  have hsmall : Tendsto (fun n ↦ ⟪A n, T n - G⟫_ℝ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n ↦ ‖memLp_weight.toLp weight‖ * ‖T n - G‖)
    · exact fun n ↦ (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
    · simpa using hstrong.norm.const_mul ‖memLp_weight.toLp weight‖
  have ht := hw (innerSL ℝ (((memLp_avg (σ := σ) fm fb').indicator hs).toLp (s.indicator (avg σ f))))
  have hfix : Tendsto (fun n ↦ ⟪A n, G⟫_ℝ) atTop (𝓝 ⟪F, G⟫_ℝ) := by
    simpa only [innerSL_apply_apply, swap_cut (ha _) (memLp_avg fm fb') hs,
      swap_cut hf (memLp_avg fm fb') hs] using ht
  have ht' : Tendsto (fun n ↦ ⟪A n, T n⟫_ℝ) atTop (𝓝 ⟪F, G⟫_ℝ) := by
    simpa only [inner_sub_right, sub_add_cancel, zero_add] using hsmall.add hfix
  have hprod {k : ℂ → ℝ} (hk : MemLp k 2 volume) (km : Measurable k) (kb : ∀ x, k x ∈ Icc 0 (weight x))
      (kb' : ∀ x, ‖k x‖ ≤ weight x) :
      (∫ p, k p.1 * k (p.1+p.2) ∂window σ R) =
      ⟪(hk.indicator hs).toLp (s.indicator k), (memLp_avg km kb').toLp (avg σ k)⟫_ℝ := by
    rw [indicator_pair hk (memLp_avg km kb') hs, integral_field_avg R km (fun x ↦ ⟨(kb x).1, (kb x).2.trans (weight_le_one _)⟩)]
  simpa only [hprod (ha _) (am _) (ab _) (ab' _), hprod hf fm fb fb'] using ht'

end
end UpExtract

namespace UpExtract
open Filter Set Topology MeasureTheory
noncomputable section

/-- The concrete spread-out version. No local compactness hypothesis and no
operator or norm-compactness certificate are inputs. The two-independent-step
law must be absolutely continuous (equivalently here, have an L¹ density). -/
theorem exists_borel_zero_collision_of_double_ac (σ : Measure ℂ) [IsProbabilityMeasure σ]
    [σ.IsNegInvariant] (hac : doubleStep σ ≪ volume)
    (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n))
    (he : ∀ R, Tendsto (fun n ↦ collision σ R (b n)) atTop (𝓝 0)) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ᵐ x : ℂ, ∀ᵐ u ∂σ, c x ≠ c (x+u) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨f, hf, hm, h01, hs, hw⟩ := simplex_fields U b hb
  obtain ⟨φ, hφ, hseq⟩ := seq_of_weak_family (Ultrafilter.of_le atTop)
    (fun n i ↦ fieldH_bound (hb n) i) hw
  apply round_zero_energy f hm hs
  intro R
  apply ae_all_iff.mpr
  intro i
  have hfmask (x : ℂ) : f i x ∈ Icc 0 (weight x) := ⟨(h01 i x).1,
    (Finset.single_le_sum (fun j _ ↦ (h01 j x).1) (Finset.mem_univ i)).trans (hs x).le⟩
  have hdiag := diagonal_of_double_ac hac R (fun n ↦ memLp_field (hb (φ n)) i) (hf i)
    (fun n ↦ measurable_field (hb (φ n)) i) (hm i) (fun n ↦ field_bounds (b (φ n)) i) hfmask (hseq i)
  have hzero : Tendsto (fun n ↦ ∫ p, field (b (φ n)) i p.1 * field (b (φ n)) i (p.1+p.2) ∂window σ R)
      atTop (𝓝 0) := squeeze_zero
    (fun n ↦ integral_nonneg fun p ↦ mul_nonneg (field_bounds _ _ _).1 (field_bounds _ _ _).1)
    (fun n ↦ field_energy_le R (hb (φ n)) i) ((he R).comp hφ.tendsto_atTop)
  exact (integral_eq_zero_iff_of_nonneg (fun p ↦ mul_nonneg (h01 i _).1 (h01 i _).1)
    (product_integrable R (hm i) (h01 i))).mp (tendsto_nhds_unique hdiag hzero)

/-- Adapter for a step-law record supplying `prob`, `negpres`, and `ac` as
ordinary proofs rather than instances. `hac` is written as an explicit map of
the product measure, so no dependency on a particular record is needed. -/
theorem exists_borel_zero_collision_of_step_data {σ : Measure ℂ} (hprob : IsProbabilityMeasure σ)
    (hneg : MeasurePreserving (fun z : ℂ ↦ -z) σ σ)
    (hac : (σ.prod σ).map (fun p : ℂ × ℂ ↦ p.1 + p.2) ≪ volume)
    (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n))
    (he : ∀ R, Tendsto (fun n ↦ collision σ R (b n)) atTop (𝓝 0)) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ᵐ x : ℂ, ∀ᵐ u ∂σ, c x ≠ c (x+u) := by
  have : σ.IsNegInvariant := ⟨hneg.map_eq⟩
  exact exists_borel_zero_collision_of_double_ac σ hac b hb he

/-- Two-step-law bridge with one expanding window for each approximant. -/
theorem exists_borel_zero_collision_of_double_ac_growing (σ : Measure ℂ) [IsProbabilityMeasure σ]
    [σ.IsNegInvariant] (hac : doubleStep σ ≪ volume)
    (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n))
    (he : Tendsto (fun n ↦ collision σ n (b n)) atTop (𝓝 0)) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ᵐ x : ℂ, ∀ᵐ u ∂σ, c x ≠ c (x+u) :=
  exists_borel_zero_collision_of_double_ac σ hac b hb (collision_tendsto_of_growing σ b hb he)

/-- Borel circle formulation of the direct two-step-law theorem. -/
theorem exists_borel_zero_collision_circle_of_double_ac [MeasurableSpace Circle] [BorelSpace Circle]
    (σ : Measure Circle) [IsProbabilityMeasure σ] [σ.IsNegInvariant]
    (hac : doubleStep (σ.map (fun u : Circle ↦ (u : ℂ))) ≪ volume)
    (b : ℕ → ℂ → Fin 5) (hb : ∀ n, Measurable (b n))
    (he : ∀ R : ℕ, Tendsto (fun n ↦ ∫ x in Metric.ball (0 : ℂ) (R : ℝ),
      ∫ u : Circle, (if b n x = b n (x+(u:ℂ)) then (1 : ℝ) else 0) ∂σ) atTop (𝓝 0)) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ᵐ x : ℂ, ∀ᵐ u : Circle ∂σ, c x ≠ c (x+(u:ℂ)) := by
  let u : Circle → ℂ := fun v ↦ (v : ℂ)
  have hu : Measurable u := by dsimp [u]; fun_prop
  let ν := σ.map u
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hu.aemeasurable
  have : ν.IsNegInvariant := ⟨by
    change (σ.map u).map Neg.neg = σ.map u
    calc
      _ = σ.map (Neg.neg ∘ u) := Measure.map_map measurable_neg hu
      _ = σ.map (u ∘ Neg.neg) := rfl
      _ = (σ.map Neg.neg).map u := (Measure.map_map hu measurable_neg).symm
      _ = _ := by rw [Measure.map_neg_eq_self]⟩
  have he' R : Tendsto (fun n ↦ collision ν R (b n)) atTop (𝓝 0) :=
    Tendsto.congr (fun n ↦ (collision_map_eq_iterated σ hu R (hb n)).symm) (he R)
  obtain ⟨c, hc, hz⟩ := exists_borel_zero_collision_of_double_ac ν hac b hb he'
  exact ⟨c, hc, hz.mono fun x hx ↦ ae_of_ae_map hu.aemeasurable hx⟩

end
end UpExtract


