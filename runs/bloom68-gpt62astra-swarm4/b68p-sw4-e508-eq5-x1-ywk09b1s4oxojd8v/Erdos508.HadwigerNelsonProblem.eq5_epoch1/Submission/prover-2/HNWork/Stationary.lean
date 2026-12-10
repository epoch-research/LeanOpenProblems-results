import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph

/-!
# Stationary laws for proper colorings of the physical algebraic plane

We average in the cone of finite measures, where pushforward is linear over `ℝ≥0`.
For a Cesàro average the two orbit endpoints have vanishing weight. This gives a
fixed point in a compact convex set, including inside previously imposed fixed
point conditions. No measurability of the initial coloring is assumed.
-/

noncomputable section

open Set Filter Function MeasureTheory Topology
open scoped NNReal

namespace HNWork.Stationary

section FixedPoints

variable {M : Type*} [AddCommMonoid M] [Module ℝ≥0 M] [TopologicalSpace M]
  [T2Space M] [ContinuousAdd M] [ContinuousSMul ℝ≥0 M] {K : Set M}

/-- Cesàro fixed point lemma, formulated in a positive cone so that it applies
without any subtraction to finite positive measures. -/
theorem exists_fixedPoint_of_compact_convex (hK : IsCompact K) (hc : Convex ℝ≥0 K)
    (hne : K.Nonempty) (F : M →L[ℝ≥0] M) (hF : MapsTo F K K) :
    ∃ x ∈ K, F x = x := by
  obtain ⟨x, hx⟩ := hne
  let o (n : ℕ) : M := F^[n] x
  let w (n : ℕ) : ℝ≥0 := (n : ℝ≥0)⁻¹
  let A (n : ℕ) : M := w n • ∑ k ∈ Finset.range n, o k
  have ho (n : ℕ) : o n ∈ K := hF.iterate n hx
  have hA (n : ℕ) : n ≠ 0 → A n ∈ K := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro _
      by_cases hn : n = 0
      · subst n
        simpa [A, w] using ho 0
      have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hab : w (n + 1) * (n : ℝ≥0) + w (n + 1) = 1 := by
        rw [← mul_add_one]
        simp [w, Nat.cast_add_one]
      have h := hc (ih hn) (ho n) (a := w (n + 1) * (n : ℝ≥0)) (b := w (n + 1))
        zero_le zero_le hab
      simpa only [A, Finset.sum_range_succ, smul_add, smul_smul, w, mul_assoc,
        mul_inv_cancel₀ hn', mul_one] using h
  -- Normalized sums obey an exact endpoint identity, even in a cone.
  have shift (n : ℕ) : F (A n) + w n • x = A n + w n • o n := by
    have hs (k : ℕ) : F (o k) = o (k + 1) := (iterate_succ_apply' _ _ _).symm
    simp only [A, map_smul, map_sum, hs, ← smul_add]
    congr 1
    change (∑ k ∈ Finset.range n, o (k + 1)) + o 0 = _
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨y, hy, hAy : Tendsto A U (𝓝 y)⟩ := hK.ultrafilter_le_nhds' (U.map A)
    (hU (eventually_ne_atTop 0 |>.mono fun n hn ↦ hA n hn))
  obtain ⟨z, _, hoz : Tendsto o U (𝓝 z)⟩ := hK.ultrafilter_le_nhds' (U.map o)
    (Eventually.of_forall ho : ∀ᶠ n in (U : Filter ℕ), o n ∈ K)
  have hw : Tendsto w U (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat.mono_left hU
  have hl := (F.continuous.continuousAt.tendsto.comp hAy).add (hw.smul (tendsto_const_nhds (x := x)))
  have hr := hAy.add (hw.smul hoz)
  exact ⟨y, hy, by simpa using tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall shift)⟩

private def fixedSet (F : M →L[ℝ≥0] M) : Set M := {x | F x = x}

omit [ContinuousAdd M] [ContinuousSMul ℝ≥0 M] in
private lemma isClosed_fixedSet (F : M →L[ℝ≥0] M) : IsClosed (fixedSet F) :=
  isClosed_eq F.continuous continuous_id

omit [T2Space M] [ContinuousAdd M] [ContinuousSMul ℝ≥0 M] in
private lemma convex_fixedSet (F : M →L[ℝ≥0] M) : Convex ℝ≥0 (fixedSet F) := by
  intro x hx y hy a b _ _ _
  change F x = x at hx
  change F y = y at hy
  change F (a • x + b • y) = _
  rw [map_add, map_smul, map_smul, hx, hy]

/-- Common fixed point of an arbitrarily indexed commuting family; no countability
assumption on the index set. -/
theorem exists_common_fixedPoint {ι : Type*} (hK : IsCompact K) (hc : Convex ℝ≥0 K)
    (hne : K.Nonempty) (F : ι → M →L[ℝ≥0] M) (hF : ∀ i, MapsTo (F i) K K)
    (hcomm : ∀ i j, Function.Commute (F i) (F j)) : ∃ x ∈ K, ∀ i, F i x = x := by
  classical
  have hfin (s : Finset ι) : (K ∩ ⋂ i ∈ s, fixedSet (F i)).Nonempty := by
    induction s using Finset.induction_on with
    | empty => simpa using hne
    | @insert j s _ ih =>
      have hmap : MapsTo (F j) (K ∩ ⋂ i ∈ s, fixedSet (F i)) (K ∩ ⋂ i ∈ s, fixedSet (F i)) := by
        intro x hx
        simp only [mem_inter_iff, mem_iInter, fixedSet, mem_ofPred_eq] at hx ⊢
        exact ⟨hF j hx.1, fun i hi ↦ (hcomm i j x).trans (congrArg (F j) (hx.2 i hi))⟩
      obtain ⟨x, hx, hj⟩ := exists_fixedPoint_of_compact_convex
        (hK.inter_right (isClosed_biInter fun i _ ↦ isClosed_fixedSet (F i)))
        (hc.inter (convex_iInter₂ fun i _ ↦ convex_fixedSet (F i))) ih (F j) hmap
      simp only [mem_inter_iff, mem_iInter, fixedSet, mem_ofPred_eq] at hx
      exact ⟨x, hx.1, by simpa [fixedSet, hj] using hx.2⟩
  simpa only [Set.Nonempty, mem_inter_iff, mem_iInter, fixedSet, mem_ofPred_eq] using
    hK.inter_iInter_nonempty (fun i ↦ fixedSet (F i)) (fun i ↦ isClosed_fixedSet (F i)) hfin

/-- A second commuting family needs only normalize the first: for each `i,u`
one may move `F i` across `G u` by changing the index of the first map. -/
theorem exists_common_fixedPoint_of_normalizes {ι υ : Type*} (hK : IsCompact K)
    (hc : Convex ℝ≥0 K) (hne : K.Nonempty) (F : ι → M →L[ℝ≥0] M) (G : υ → M →L[ℝ≥0] M)
    (hF : ∀ i, MapsTo (F i) K K) (hG : ∀ u, MapsTo (G u) K K)
    (hFF : ∀ i j, Function.Commute (F i) (F j)) (hGG : ∀ u v, Function.Commute (G u) (G v))
    (hFG : ∀ i u, ∃ j, ∀ x, F i (G u x) = G u (F j x)) :
    ∃ x ∈ K, (∀ i, F i x = x) ∧ (∀ u, G u x = x) := by
  let L := K ∩ ⋂ i, fixedSet (F i)
  have hL (x : M) : x ∈ L ↔ x ∈ K ∧ ∀ i, F i x = x := by simp [L, fixedSet]
  obtain ⟨x, hx, hfix⟩ := exists_common_fixedPoint hK hc hne F hF hFF
  have hm (u : υ) : MapsTo (G u) L L := by
    intro y hy
    obtain ⟨hyK, hyF⟩ := (hL y).mp hy
    refine (hL _).mpr ⟨hG u hyK, fun i ↦ ?_⟩
    obtain ⟨j, hj⟩ := hFG i u
    rw [hj, hyF]
  obtain ⟨y, hy, hyG⟩ := exists_common_fixedPoint
    (hK.inter_right (isClosed_iInter fun i ↦ isClosed_fixedSet (F i)))
    (hc.inter (convex_iInter fun i ↦ convex_fixedSet (F i)))
    (show L.Nonempty from ⟨x, (hL _).mpr ⟨hx, hfix⟩⟩) G hm hGG
  exact ⟨y, ((hL _).mp hy).1, ((hL _).mp hy).2, hyG⟩

end FixedPoints

section Probability

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma push_relation {f g h k : X → X} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hk : Continuous k) (he : ∀ x, f (g x) = h (k x)) (μ : FiniteMeasure X) :
    FiniteMeasure.mapCLM hf (FiniteMeasure.mapCLM hg μ) =
      FiniteMeasure.mapCLM hh (FiniteMeasure.mapCLM hk μ) := by
  apply FiniteMeasure.toMeasure_injective
  change ((μ : Measure X).map g).map f = ((μ : Measure X).map k).map h
  rw [Measure.map_map hf.measurable hg.measurable, Measure.map_map hh.measurable hk.measurable,
    show f ∘ g = h ∘ k from funext he]

/-- A compact metrizable Borel space carries a common invariant probability for
two commuting families of continuous self-maps, if the second normalizes the first.
The parameter sets need not be countable or topological, and invertibility is not required. -/
theorem exists_stationary_probability [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [Nonempty X] {ι υ : Type*} (T : ι → X → X) (R : υ → X → X)
    (hT : ∀ i, Continuous (T i)) (hR : ∀ u, Continuous (R u))
    (hTT : ∀ i j, Function.Commute (T i) (T j)) (hRR : ∀ u v, Function.Commute (R u) (R v))
    (hTR : ∀ i u, ∃ j, ∀ x, T i (R u x) = R u (T j x)) :
    ∃ μ : ProbabilityMeasure X,
      (∀ i, MeasurePreserving (T i) (μ : Measure X) μ) ∧
      (∀ u, MeasurePreserving (R u) (μ : Measure X) μ) := by
  let K := {μ : FiniteMeasure X | μ.mass = 1}
  have hc : Convex ℝ≥0 K := by
    intro μ hμ ν hν a b _ _ hab
    change μ univ = 1 at hμ
    change ν univ = 1 at hν
    change (a • μ + b • ν) univ = 1
    simpa only [FiniteMeasure.coeFn_add, Pi.add_apply, FiniteMeasure.smul_apply, smul_eq_mul,
      hμ, hν, mul_one] using hab
  have hp {f : X → X} (hf : Continuous f) : MapsTo (FiniteMeasure.mapCLM hf) K K := by
    intro μ hμ
    change μ univ = 1 at hμ
    change μ.map f univ = 1
    simpa only [FiniteMeasure.map_apply _ hf.measurable MeasurableSet.univ, preimage_univ] using hμ
  let δ := diracProba (Classical.arbitrary X)
  obtain ⟨ν, hν, hνT, hνR⟩ := exists_common_fixedPoint_of_normalizes
    (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace X 1) hc
    (show K.Nonempty from ⟨δ.toFiniteMeasure, δ.mass_toFiniteMeasure⟩)
    (fun i ↦ FiniteMeasure.mapCLM (hT i)) (fun u ↦ FiniteMeasure.mapCLM (hR u))
    (fun i ↦ hp (hT i)) (fun u ↦ hp (hR u))
    (fun i j ↦ push_relation (hT i) (hT j) (hT j) (hT i) (hTT i j))
    (fun u v ↦ push_relation (hR u) (hR v) (hR v) (hR u) (hRR u v))
    (fun i u ↦ by
      obtain ⟨j, hj⟩ := hTR i u
      exact ⟨j, push_relation (hT i) (hR u) (hR u) (hT j) hj⟩)
  obtain ⟨μ, rfl⟩ : ν ∈ range ProbabilityMeasure.toFiniteMeasure :=
    by rwa [ProbabilityMeasure.range_toFiniteMeasure]
  exact ⟨μ, fun i ↦ ⟨(hT i).measurable, congrArg FiniteMeasure.toMeasure (hνT i)⟩,
    fun u ↦ ⟨(hR u).measurable, congrArg FiniteMeasure.toMeasure (hνR u)⟩⟩

/-- Homeomorphism formulation of `exists_stationary_probability`. -/
theorem exists_stationary_probability_homeomorph [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] [Nonempty X] {ι υ : Type*} (T : ι → X ≃ₜ X) (R : υ → X ≃ₜ X)
    (hTT : ∀ i j, Function.Commute (T i) (T j)) (hRR : ∀ u v, Function.Commute (R u) (R v))
    (hTR : ∀ i u, ∃ j, ∀ x, T i (R u x) = R u (T j x)) :
    ∃ μ : ProbabilityMeasure X,
      (∀ i, MeasurePreserving (T i) (μ : Measure X) μ) ∧
      (∀ u, MeasurePreserving (R u) (μ : Measure X) μ) :=
  exists_stationary_probability (fun i ↦ T i) (fun u ↦ R u) (fun i ↦ (T i).continuous)
    (fun u ↦ (R u).continuous) hTT hRR hTR

end Probability

section Physical

/-- Algebraic numbers in their specified embedding in the complex plane. -/
abbrev Ω := ↥(algebraicClosure ℚ ℂ)

instance countableOmega : Countable Ω := by
  have he : (↑(algebraicClosure ℚ ℂ) : Set ℂ) = {x | IsAlgebraic ℚ x} :=
    Set.ext fun _ ↦ mem_algebraicClosure_iff
  exact (he ▸ Algebraic.countable ℚ ℂ : (↑(algebraicClosure ℚ ℂ) : Set ℂ).Countable).to_subtype

/-- All norm-one algebraic multipliers, a commutative group. -/
abbrev U := ↥(Metric.sphere (0 : Ω) 1)

theorem unit_norm (u : U) : ‖((u : Ω) : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2

theorem dist_physical (x y : Ω) : dist x y = ‖(x : ℂ) - (y : ℂ)‖ :=
  dist_eq_norm (x : ℂ) (y : ℂ)

/-- No regularity of this map in its site argument is imposed. -/
def Proper {k : ℕ} (c : Ω → Fin k) : Prop := ∀ x y, dist x y = 1 → c x ≠ c y

/-- Sample space of everywhere proper colorings, with the product subspace topology. -/
abbrev Coloring (k : ℕ) := ↥{c : Ω → Fin k | Proper c}

theorem clopen_edge_constraint (k : ℕ) (x y : Ω) :
    IsClopen {c : Ω → Fin k | c x ≠ c y} := by
  change IsClopen ((fun c : Ω → Fin k ↦ (c x, c y)) ⁻¹' {p : Fin k × Fin k | p.1 ≠ p.2})
  exact (isClopen_discrete {p : Fin k × Fin k | p.1 ≠ p.2}).preimage
    ((continuous_apply x).prodMk (continuous_apply y))

theorem isClosed_proper (k : ℕ) : IsClosed {c : Ω → Fin k | Proper c} := by
  simp only [Proper, ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    (clopen_edge_constraint k x y).isClosed

instance compactColoring (k : ℕ) : CompactSpace (Coloring k) :=
  isCompact_iff_compactSpace.mp (isClosed_proper k).isCompact

/-- In particular the sample space with its existing Borel structure is standard Borel. -/
instance polishColoring (k : ℕ) : PolishSpace (Coloring k) := by
  let := TopologicalSpace.metrizableSpaceMetric (Coloring k)
  infer_instance

variable {k : ℕ}

/-- Reading a color at a fixed site is a continuous finite-valued random variable. -/
def colorAt (z : Ω) (c : Coloring k) : Fin k := c.1 z

@[fun_prop] theorem continuous_colorAt (z : Ω) : Continuous (colorAt (k := k) z) :=
  (continuous_apply z).comp continuous_subtype_val

@[fun_prop] theorem measurable_colorAt (z : Ω) : Measurable (colorAt (k := k) z) :=
  (continuous_colorAt z).measurable

/-- The unit-edge constraint holds for every sample, not merely almost surely. -/
theorem colorAt_ne_add_unit (c : Coloring k) (z : Ω) (u : U) :
    colorAt z c ≠ colorAt (z + (u : Ω)) c := c.2 _ _ (by simp [dist_eq_norm])

/-- Reindex the colors by any isometric bijection of the algebraic sites. -/
def reindex (e : Ω ≃ᵢ Ω) : Coloring k ≃ₜ Coloring k where
  toFun c := ⟨fun z ↦ c.1 (e z), fun x y h ↦ c.2 _ _ ((e.dist_eq x y).trans h)⟩
  invFun c := ⟨fun z ↦ c.1 (e.symm z), fun x y h ↦ c.2 _ _ ((e.symm.dist_eq x y).trans h)⟩
  left_inv c := Subtype.ext (funext fun z ↦ congrArg c.1 (e.apply_symm_apply z))
  right_inv c := Subtype.ext (funext fun z ↦ congrArg c.1 (e.symm_apply_apply z))
  continuous_toFun := (continuous_pi fun z ↦ continuous_colorAt (e z)).subtype_mk _
  continuous_invFun := (continuous_pi fun z ↦ continuous_colorAt (e.symm z)).subtype_mk _

/-- Physical rotation at the sites, `z ↦ uz`. -/
def rotateSite (u : U) : Ω ≃ᵢ Ω where
  toEquiv := Equiv.mulLeft₀ (u : Ω) (ne_zero_of_mem_unit_sphere u)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist ((u : Ω) * x) ((u : Ω) * y) = dist x y
    simp only [dist_eq_norm, ← mul_sub, norm_mul, norm_eq_of_mem_sphere, one_mul]

/-- Pullback convention: the color at `z` after shifting by `a` is the old color at `z+a`. -/
def shift (a : Ω) : Coloring k ≃ₜ Coloring k := reindex (IsometryEquiv.addRight a)

/-- The color at `z` after rotation by `u` is the old color at `uz`. -/
def rotate (u : U) : Coloring k ≃ₜ Coloring k := reindex (rotateSite u)

@[simp] theorem shift_apply (a : Ω) (c : Coloring k) (z : Ω) :
    (shift a c).1 z = c.1 (z + a) := rfl

@[simp] theorem rotate_apply (u : U) (c : Coloring k) (z : Ω) :
    (rotate u c).1 z = c.1 ((u : Ω) * z) := rfl

@[simp] theorem shift_zero (c : Coloring k) : shift 0 c = c := by
  apply Subtype.ext; funext z; simp

theorem shift_shift (a b : Ω) (c : Coloring k) : shift a (shift b c) = shift (a + b) c := by
  apply Subtype.ext; funext z; simp [add_assoc]

@[simp] theorem rotate_one (c : Coloring k) : rotate 1 c = c := by
  apply Subtype.ext; funext z; simp

theorem rotate_rotate (u v : U) (c : Coloring k) : rotate u (rotate v c) = rotate (u * v) c := by
  apply Subtype.ext; funext z; simp [mul_left_comm, mul_assoc]

theorem shift_rotate (a : Ω) (u : U) (c : Coloring k) :
    shift a (rotate u c) = rotate u (shift ((u : Ω) * a) c) := by
  apply Subtype.ext; funext z; simp [mul_add]

/-- The two simultaneous invariance properties of a law of proper colorings. -/
def IsStationary (μ : ProbabilityMeasure (Coloring k)) : Prop :=
  (∀ a : Ω, MeasurePreserving (shift a) (μ : Measure (Coloring k)) μ) ∧
  (∀ u : U, MeasurePreserving (rotate u) (μ : Measure (Coloring k)) μ)

/-- Any nonempty proper coloring space admits a law stationary under *every*
algebraic translation and *every* norm-one algebraic rotation. -/
theorem exists_stationary_coloring (h : Nonempty (Coloring k)) :
    ∃ μ : ProbabilityMeasure (Coloring k), IsStationary μ := by
  let := h
  apply exists_stationary_probability_homeomorph (shift (k := k)) (rotate (k := k))
  · exact fun a b c ↦ by rw [shift_shift, shift_shift, add_comm a b]
  · exact fun u v c ↦ by rw [rotate_rotate, rotate_rotate, mul_comm u v]
  · exact fun a u ↦ ⟨(u : Ω) * a, shift_rotate a u⟩

/-- Start from a single arbitrary proper coloring of `Ω`. -/
theorem exists_stationary_of_coloring (c : Ω → Fin k) (hc : Proper c) :
    ∃ μ : ProbabilityMeasure (Coloring k), IsStationary μ :=
  exists_stationary_coloring ⟨⟨c, hc⟩⟩

/-- Restrict an ordinary (not necessarily measurable) coloring of the complex plane. -/
theorem exists_stationary_of_complex_coloring (c : ℂ → Fin k)
    (hc : ∀ x y, dist x y = 1 → c x ≠ c y) :
    ∃ μ : ProbabilityMeasure (Coloring k), IsStationary μ :=
  exists_stationary_of_coloring (fun z ↦ c z) (fun x y hxy ↦ hc x y hxy)

/-- The plane in `UnitDistancePlaneGraph` is the real Euclidean two-space. Transport
along the physical linear isometry `z ↦ (re z, im z)` before restricting. -/
theorem exists_stationary_of_plane_coloring (c : EuclideanSpace ℝ (Fin 2) → Fin k)
    (hc : ∀ x y, dist x y = 1 → c x ≠ c y) :
    ∃ μ : ProbabilityMeasure (Coloring k), IsStationary μ :=
  exists_stationary_of_complex_coloring (fun z ↦ c (Complex.orthonormalBasisOneI.repr z))
    (fun x y h ↦ hc _ _ ((Complex.orthonormalBasisOneI.repr.dist_map x y).trans h))

/-- Direct bridge from ordinary colorability of the actual unit-distance plane graph. -/
theorem exists_stationary_of_plane_colorable
    (h : (SimpleGraph.UnitDistancePlaneGraph univ).Colorable k) :
    ∃ μ : ProbabilityMeasure (Coloring k), IsStationary μ := by
  obtain ⟨c⟩ := h
  apply exists_stationary_of_plane_coloring (fun x ↦ c ⟨x, mem_univ _⟩)
  exact fun _ _ hxy ↦ c.valid hxy

theorem exists_stationary_of_chromaticNumber_le
    (h : (SimpleGraph.UnitDistancePlaneGraph univ).chromaticNumber ≤ k) :
    ∃ μ : ProbabilityMeasure (Coloring k), IsStationary μ :=
  exists_stationary_of_plane_colorable (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)

end Physical

end HNWork.Stationary
