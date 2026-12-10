import Submission.E773.Base

/-! # Nearest-point projection onto an atomic budget

This module only concerns the Hilbert-space projection argument.  The atoms can
be arbitrary, and scalars can be real or complex.  All hulls are *real* convex
hulls; the modulus estimate in the complex case comes from testing all phases.

* `exists_atomic_projection_compact` and `exists_atomic_projection_finite`: exact
  nearest point, finite expansion, and dual bound `‖f‖² / (4*B)`.
* `exists_indexed_sum_bounded`: finite expansion and dual bound `‖f‖² / B`
  without compactness of the dictionary or attainment of a supremum.
* `exists_real_finset_sum`: the same result as ordinary finite sums of real coordinates.
-/

noncomputable section
open Set Finset
open scoped Pointwise InnerProductSpace

namespace E773.ProjAtom5

variable {E : Type*} [NormedAddCommGroup E]

section RealProjection
variable [InnerProductSpace ℝ E]

/-- The nearest point and the consequences of its variational inequality. -/
structure NearestBounds (K : Set E) (f g : E) : Prop where
  mem : g ∈ K
  nearest : ∀ v ∈ K, ‖f - g‖ ≤ ‖f - v‖
  gap : ∀ v ∈ K, ‖f - g‖ ^ 2 + ‖v - g‖ ^ 2 ≤ ‖f - v‖ ^ 2
  energy : ‖g‖ ^ 2 + ‖f - g‖ ^ 2 ≤ ‖f‖ ^ 2
  norm_le : ‖g‖ ≤ ‖f‖
  residual_le : ‖f - g‖ ≤ ‖f‖
  support_le : ∀ v ∈ K, ⟪f - g, v⟫_ℝ ≤ ‖f‖ ^ 2 / 4

/-- Projection onto any complete convex set containing zero. No compactness,
finite dimensionality, or bound on the diameter of the set is used here. -/
theorem exists_nearestBounds {K : Set E} (h0 : (0 : E) ∈ K) (hcmp : IsComplete K)
    (hcv : Convex ℝ K) (f : E) : ∃ g, NearestBounds K f g := by
  obtain ⟨g, hg, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, h0⟩ hcmp hcv f
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hcv hg).mp hmin
  have hpos : 0 ≤ ⟪f - g, g⟫_ℝ := by simpa using hvar 0 h0
  have hsum := norm_add_sq_real (f - g) g
  rw [sub_add_cancel] at hsum
  have henergy : ‖g‖ ^ 2 + ‖f - g‖ ^ 2 ≤ ‖f‖ ^ 2 := by linarith
  refine ⟨g, hg, ?_, ?_, henergy, ?_, ?_, ?_⟩
  · intro v hv
    rw [hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨v, hv⟩ : K)
  · intro v hv
    have hh := norm_sub_sq_real (f - g) (v - g)
    rw [sub_sub_sub_cancel_right] at hh
    linarith [hvar v hv]
  · nlinarith [sq_nonneg ‖f - g‖, norm_nonneg f, norm_nonneg g]
  · nlinarith [sq_nonneg ‖g‖, norm_nonneg f, norm_nonneg (f - g)]
  · intro v hv
    have hv' := hvar v hv
    rw [inner_sub_right] at hv'
    linarith [norm_sub_sq_real (f - g) g, sq_nonneg ‖(f - g) - g‖]

/-- Approximate a closure minimizer while retaining both norm bounds *exactly*.
First choose a nearly minimizing `v ∈ K`, then project onto the segment `[0,v]`.
The squared-distance gap forces this new feasible point to be close to `p`. -/
private theorem feasible_approx {K : Set E} {f p : E} (h0 : (0 : E) ∈ K)
    (hcv : Convex ℝ K) (hp : p ∈ closure K)
    (hgap : ∀ v ∈ closure K, ‖f - p‖ ^ 2 + ‖v - p‖ ^ 2 ≤ ‖f - v‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ K, ‖g‖ ≤ ‖f‖ ∧ ‖f - g‖ ≤ ‖f‖ ∧ ‖g - p‖ < ε := by
  let U := {v : E | ‖f - v‖ ^ 2 < ‖f - p‖ ^ 2 + ε ^ 2}
  have ho : IsOpen U := isOpen_lt ((continuous_const.sub continuous_id).norm.pow 2) continuous_const
  have hpU : p ∈ U := lt_add_of_pos_right _ (sq_pos_of_pos hε)
  obtain ⟨v, hvU, hv⟩ := mem_closure_iff.mp hp U ho hpU
  have hcmp : IsCompact (segment ℝ (0 : E) v) := by
    rw [← convexHull_pair]; exact ((Set.finite_singleton v).insert 0).isCompact_convexHull ℝ
  obtain ⟨g, hg⟩ := exists_nearestBounds (left_mem_segment ℝ 0 v) hcmp.isComplete
    (convex_segment ..) f
  have hgK := hcv.segment_subset h0 hv hg.mem
  refine ⟨g, hgK, hg.norm_le, hg.residual_le, (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hg.nearest v (right_mem_segment ..)) 2
  change ‖f - v‖ ^ 2 < ‖f - p‖ ^ 2 + ε ^ 2 at hvU
  linarith [hgap g (subset_closure hgK)]

end RealProjection

section HullCompactness
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-dimensional Carathéodory in a `Fin n` format suitable for summing. -/
theorem exists_fin_combo {A : Set E} {x : E} (hx : x ∈ convexHull ℝ A) :
    ∃ n ≤ Module.finrank ℝ E + 1, ∃ (a : Fin n → A) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • (a i : E) = x := by
  obtain ⟨ι, _, v, p, hv, hi, hp, h1, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, hi.card_le_finrank_succ.trans (Nat.add_le_add_right
    (Submodule.finrank_le _) 1), fun i ↦ ⟨v (e i), hv ⟨e i, rfl⟩⟩,
    fun i ↦ p (e i), fun i ↦ (hp _).le, (e.sum_comp p).trans h1, ?_⟩
  exact (e.sum_comp (fun i ↦ p i • v i)).trans he

/-- In finite dimension the (not closed by definition) real convex hull of a
compact set is compact. Use finitely many simplex images, one for each allowed
length, so no padding or inhabitant of the atom set is required. -/
theorem isCompact_convexHull {A : Set E} (hA : IsCompact A) :
    IsCompact (convexHull ℝ A) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let F (n : ℕ) (p : stdSimplex ℝ (Fin n) × (Fin n → A)) : E :=
    ∑ i, p.1.val i • ((p.2 i : A) : E)
  have hF (n : ℕ) : Continuous (F n) :=
    continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have heq : convexHull ℝ A = ⋃ n : Fin (Module.finrank ℝ E + 2), Set.range (F n.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn, a, w, hpos, h1, hw⟩ := exists_fin_combo hx
      exact Set.mem_iUnion.mpr ⟨⟨n, by omega⟩, ⟨(⟨w, hpos, h1⟩, a), hw⟩⟩
    · intro hx
      obtain ⟨n, ⟨w, a⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w.val (fun i ↦ (a i : E)) w.2.1 w.2.2
        (fun i ↦ (a i).2) rfl
  rw [heq]
  exact isCompact_iUnion fun n ↦ isCompact_range (hF n.val)

end HullCompactness

section AtomicBudget
variable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- The real or complex atom dictionary with coefficient disk of radius `B`.
We adjoin zero so even the empty dictionary has a nonempty feasible set. -/
def generators (A : Set E) (B : ℝ) : Set E :=
  insert 0 (Metric.closedBall (0 : 𝕜) B • A)

/-- The radius-`B` atomic ball, without any topological closure. -/
def budgetHull (A : Set E) (B : ℝ) : Set E :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 E
  convexHull ℝ (generators 𝕜 A B)

/-- A literal finite sum of atoms, with the total variation budget. -/
def AtomicSum (A : Set E) (B : ℝ) (x : E) : Prop :=
  ∃ (n : ℕ) (a : Fin n → A) (c : Fin n → 𝕜),
    (∑ i, ‖c i‖) ≤ B ∧ (∑ i, c i • (a i : E)) = x

variable {𝕜} {A : Set E} {B : ℝ} {x : E}

lemma smul_mem_generators {a : E} {c : 𝕜} (ha : a ∈ A) (hc : ‖c‖ ≤ B) :
    c • a ∈ generators 𝕜 A B :=
  Set.mem_insert_of_mem _ <| Set.mem_smul.mpr ⟨c, by simpa using hc, a, ha, rfl⟩

lemma zero_atomicSum (hB : 0 ≤ B) : AtomicSum 𝕜 A B 0 :=
  ⟨0, Fin.elim0, Fin.elim0, by simpa using hB, by simp⟩

/-- Retrieve indices of the original dictionary, not just points in its range. -/
lemma atomicSum_range_iff {ι : Type*} {D : ι → E} :
    AtomicSum 𝕜 (Set.range D) B x ↔ ∃ (n : ℕ) (j : Fin n → ι) (c : Fin n → 𝕜),
      (∑ i, ‖c i‖) ≤ B ∧ (∑ i, c i • D (j i)) = x := by
  constructor
  · rintro ⟨n, a, c, hc, he⟩
    choose j hj using fun i ↦ (a i).2
    exact ⟨n, j, c, hc, by simpa only [hj] using he⟩
  · rintro ⟨n, j, c, hc, he⟩
    exact ⟨n, fun i ↦ ⟨D (j i), j i, rfl⟩, c, hc, he⟩

lemma AtomicSum.smul {x : E} (h : AtomicSum 𝕜 A B x) (u : 𝕜) :
    AtomicSum 𝕜 A (‖u‖ * B) (u • x) := by
  obtain ⟨n, a, c, hc, rfl⟩ := h
  refine ⟨n, a, fun i ↦ u * c i, ?_, by simp [Finset.smul_sum, mul_smul]⟩
  simpa only [norm_mul, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left hc (norm_nonneg u)

/-- Conversion out of the hull requires no dimension or compactness assumption. -/
theorem atomicSum_of_mem_budgetHull (hB : 0 ≤ B) (hx : x ∈ budgetHull 𝕜 A B) :
    AtomicSum 𝕜 A B x := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  change x ∈ convexHull ℝ (generators 𝕜 A B) at hx
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have hx0 : x = 0 := by simpa [generators] using hx
    exact hx0 ▸ zero_atomicSum hB
  obtain ⟨ι, _, w, z, hw, h1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hrep (i : ι) : ∃ c : 𝕜, ‖c‖ ≤ B ∧ ∃ a : A, c • (a : E) = z i := by
    rcases hz i with hi | hi
    · exact ⟨0, by simpa using hB, ⟨a₀, ha₀⟩, by simp [hi]⟩
    · obtain ⟨c, hc, a, ha, eq⟩ := Set.mem_smul.mp hi
      exact ⟨c, by simpa using hc, ⟨a, ha⟩, eq⟩
  choose u hu a hzu using hrep
  let c (i : ι) : 𝕜 := (w i : 𝕜) * u i
  have hc : ∑ i, ‖c i‖ ≤ B := calc
    ∑ i, ‖c i‖ ≤ ∑ i, w i * B := by
      apply Finset.sum_le_sum; intro i _
      simpa [c, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw i)] using
        mul_le_mul_of_nonneg_left (hu i) (hw i)
    _ = B := by rw [← Finset.sum_mul, h1, one_mul]
  have hcs : ∑ i, c i • (a i : E) = x := by
    simpa only [c, mul_smul, hzu, ← RCLike.real_smul_eq_coe_smul] using hsum
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, a ∘ e, c ∘ e,
    (e.sum_comp (fun i ↦ ‖c i‖)).le.trans hc,
    (e.sum_comp (fun i ↦ c i • (a i : E))).trans hcs⟩

/-- Conversely any budgeted finite sum is in the actual (not just closed) hull. -/
theorem mem_budgetHull_of_atomicSum (hB : 0 < B) (hx : AtomicSum 𝕜 A B x) :
    x ∈ budgetHull 𝕜 A B := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  obtain ⟨n, a, c, hc, rfl⟩ := hx
  choose u hu hcu using fun i ↦ RCLike.exists_norm_mul_eq_self (c i)
  let w (i : Fin n) := ‖c i‖ / B
  let v (i : Fin n) : E := ((B : 𝕜) * u i) • (a i : E)
  have hw : ∑ i, w i ≤ 1 := by
    simpa only [w, ← Finset.sum_div, div_le_one hB] using hc
  have hv (i) : v i ∈ generators 𝕜 A B :=
    smul_mem_generators (a i).2 (by simp [norm_mul, hu, abs_of_pos hB])
  have hterm (i) : w i • v i = c i • (a i : E) := by
    change w i • (((B : 𝕜) * u i) • (a i : E)) = _
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
    congr 1
    rw [← mul_assoc, ← RCLike.ofReal_mul, show w i * B = ‖c i‖ from div_mul_cancel₀ _ hB.ne',
      mul_comm, hcu]
  let W : Option (Fin n) → ℝ := Option.elim' (1 - ∑ i, w i) w
  let V : Option (Fin n) → E := Option.elim' 0 v
  apply mem_convexHull_of_exists_fintype W V
  · intro i; cases i with
    | none => exact sub_nonneg.mpr hw
    | some i => exact div_nonneg (norm_nonneg _) hB.le
  · rw [Fintype.sum_option]; exact sub_add_cancel ..
  · intro i; cases i with
    | none => exact Set.mem_insert ..
    | some i => exact hv i
  · rw [Fintype.sum_option]; simp [V, W, hterm]

lemma atomicSum_iff_mem_budgetHull (hB : 0 < B) :
    AtomicSum 𝕜 A B x ↔ x ∈ budgetHull 𝕜 A B :=
  ⟨mem_budgetHull_of_atomicSum hB, atomicSum_of_mem_budgetHull hB.le⟩

/-- Literally the scalar dilation of the unit absolutely convex atomic ball. -/
lemma budgetHull_eq_smul_unit (hB : 0 < B) :
    budgetHull 𝕜 A B = (B : 𝕜) • budgetHull 𝕜 A 1 := by
  ext x; constructor
  · intro hx
    refine ⟨(B : 𝕜)⁻¹ • x, mem_budgetHull_of_atomicSum zero_lt_one ?_,
      smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr hB.ne') x⟩
    simpa [norm_inv, abs_of_pos hB, inv_mul_cancel₀ hB.ne'] using
      (atomicSum_of_mem_budgetHull hB.le hx).smul (B : 𝕜)⁻¹
  · rintro ⟨y, hy, rfl⟩
    apply mem_budgetHull_of_atomicSum hB
    simpa [abs_of_pos hB] using (atomicSum_of_mem_budgetHull zero_le_one hy).smul (B : 𝕜)

/-- For a nonempty dictionary, the radius-`B` ball is *exactly*
`B • convexHull ℝ {u • a | ‖u‖ = 1, a ∈ A}`. No adjoined zero or closed hull
is needed in this description. -/
lemma budgetHull_eq_scaled_circled (hB : 0 < B) (hA : A.Nonempty) :
    budgetHull 𝕜 A B = (B : 𝕜) •
      (letI := NormedSpace.restrictScalars ℝ 𝕜 E
       convexHull ℝ (Metric.sphere (0 : 𝕜) 1 • A)) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  let S := Metric.sphere (0 : 𝕜) 1 • A
  have hcv := convex_convexHull ℝ S
  have hat {a : E} (ha : a ∈ A) {u : 𝕜} (hu : ‖u‖ = 1) : u • a ∈ convexHull ℝ S :=
    subset_convexHull ℝ S (Set.mem_smul.mpr ⟨u, by simpa using hu, a, ha, rfl⟩)
  obtain ⟨a₀, ha₀⟩ := hA
  have hp : a₀ ∈ convexHull ℝ S := by simpa using hat ha₀ (norm_one (α := 𝕜))
  have hm : -a₀ ∈ convexHull ℝ S := by simpa using hat ha₀ (show ‖(-1 : 𝕜)‖ = 1 by simp)
  have h0 : (0 : E) ∈ convexHull ℝ S := by
    simpa using hcv hp hm (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)
  have he : budgetHull 𝕜 A 1 = convexHull ℝ S := by
    refine le_antisymm (convexHull_min ?_ hcv) (convexHull_mono ?_)
    · rintro _ (rfl | ⟨c, hc, a, ha, rfl⟩)
      · exact h0
      · obtain ⟨u, hu, he⟩ := RCLike.exists_norm_mul_eq_self c
        have h := hcv.smul_mem_of_zero_mem h0 (hat ha hu) (t := ‖c‖)
          ⟨norm_nonneg _, by simpa using hc⟩
        rwa [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, mul_comm, he] at h
    · rintro _ ⟨c, hc, a, ha, rfl⟩
      exact smul_mem_generators ha (by simpa using (Metric.mem_sphere.mp hc).le)
  rw [budgetHull_eq_smul_unit hB, he]

/-- Compact dictionaries in finite dimensions have compact *unclosed* budget hulls. -/
theorem isCompact_budgetHull [FiniteDimensional 𝕜 E] (hA : IsCompact A) (B : ℝ) :
    IsCompact (budgetHull 𝕜 A B) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ 𝕜 E
  exact isCompact_convexHull (((isCompact_closedBall (0 : 𝕜) B).smul_set hA).insert 0)

/-- Finite dictionaries need no finite-dimensionality assumption on the ambient
space: all generators lie in the finite-dimensional span of the atoms. -/
theorem isCompact_budgetHull_of_finite (hA : A.Finite) (B : ℝ) :
    IsCompact (budgetHull 𝕜 A B) := by
  let S := Submodule.span 𝕜 A
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  let := NormedSpace.restrictScalars ℝ 𝕜 S
  let := IsScalarTower.restrictScalars ℝ 𝕜 S
  have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 hA
  have : FiniteDimensional ℝ S := FiniteDimensional.trans ℝ 𝕜 S
  let L := S.subtype.restrictScalars ℝ
  let G := generators 𝕜 A B
  have hG : G ⊆ Set.range L := by
    rintro x (rfl | ⟨c, _, y, hy, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨⟨c • y, S.smul_mem c (Submodule.subset_span hy)⟩, rfl⟩
  have him : L '' (L ⁻¹' G) = G := Set.image_preimage_eq_of_subset hG
  have hpre : IsCompact (L ⁻¹' G) := by
    apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
    change IsCompact (L '' (L ⁻¹' G))
    rw [him]; exact (((isCompact_closedBall (0 : 𝕜) B).smul_set hA.isCompact).insert 0)
  change IsCompact (convexHull ℝ G)
  rw [← him, ← L.image_convexHull]
  exact (isCompact_convexHull hpre).image continuous_subtype_val

end AtomicBudget

section Projection
variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E]

/-- A nearest-point certificate, together with uniform atomic dual control. -/
structure Projected (K A : Set E) (B : ℝ) (f g : E) : Prop where
  mem : g ∈ K
  nearest : ∀ v ∈ K, ‖f - g‖ ≤ ‖f - v‖
  gap : ∀ v ∈ K, ‖f - g‖ ^ 2 + ‖v - g‖ ^ 2 ≤ ‖f - v‖ ^ 2
  energy : ‖g‖ ^ 2 + ‖f - g‖ ^ 2 ≤ ‖f‖ ^ 2
  norm_le : ‖g‖ ≤ ‖f‖
  residual_le : ‖f - g‖ ≤ ‖f‖
  dual : ∀ a ∈ A, ‖inner 𝕜 (f - g) a‖ ≤ ‖f‖ ^ 2 / (4 * B)

variable {𝕜} {K A : Set E} {B : ℝ}

/-- The sharp `1/4` constant, valid over `ℝ` or `ℂ`. The disk supplies the
phase which turns each inner product into a nonnegative real number. -/
theorem exists_projected_of_complete (hB : 0 < B) (hgen : generators 𝕜 A B ⊆ K)
    (hcmp : IsComplete K) (hcv : letI := NormedSpace.restrictScalars ℝ 𝕜 E; Convex ℝ K)
    (f : E) : ∃ g, Projected 𝕜 K A B f g := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  obtain ⟨g, h⟩ := exists_nearestBounds (hgen (Set.mem_insert ..)) hcmp hcv f
  refine ⟨g, h.mem, h.nearest, h.gap, h.energy, h.norm_le, h.residual_le, ?_⟩
  intro a ha
  obtain ⟨c, hc, hrotate⟩ := RCLike.exists_norm_eq_mul_self (inner 𝕜 (f - g) a)
  have hm := h.support_le (((B : 𝕜) * c) • a) (hgen (smul_mem_generators ha
    (by simp [norm_mul, hc, abs_of_pos hB])))
  rw [real_inner_eq_re_inner 𝕜, inner_smul_right, mul_assoc, ← hrotate,
    ← RCLike.ofReal_mul, RCLike.ofReal_re] at hm
  apply (le_div_iff₀ (mul_pos (by norm_num) hB)).mpr
  linarith

/-- Exact nearest point in the budget hull and an explicit finite atom expansion.
The only attainment hypothesis here is completeness of the hull itself. -/
theorem exists_atomic_projection (hB : 0 < B) (hcmp : IsComplete (budgetHull 𝕜 A B))
    (f : E) : ∃ g, AtomicSum 𝕜 A B g ∧ Projected 𝕜 (budgetHull 𝕜 A B) A B f g := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  obtain ⟨g, h⟩ := exists_projected_of_complete hB (subset_convexHull ℝ _) hcmp
    (convex_convexHull ℝ _) f
  exact ⟨g, atomicSum_of_mem_budgetHull hB.le h.mem, h⟩

/-- In finite dimensions a compact (in particular a finite) atom set suffices. -/
theorem exists_atomic_projection_compact [FiniteDimensional 𝕜 E] (hB : 0 < B)
    (hA : IsCompact A) (f : E) :
    ∃ g, AtomicSum 𝕜 A B g ∧ Projected 𝕜 (budgetHull 𝕜 A B) A B f g :=
  exists_atomic_projection hB (isCompact_budgetHull hA B).isComplete f

/-- A finite dictionary has an exact finite-sum projection, even in an arbitrary
(not necessarily complete or finite-dimensional) inner product space. -/
theorem exists_atomic_projection_finite (hB : 0 < B) (hA : A.Finite) (f : E) :
    ∃ g, AtomicSum 𝕜 A B g ∧ Projected 𝕜 (budgetHull 𝕜 A B) A B f g :=
  exists_atomic_projection hB (isCompact_budgetHull_of_finite hA B).isComplete f

/-- Arbitrary dictionaries in a Hilbert space: the exact projection is in the
*closure* of the finite-budget sums, with no boundedness or attainment needed. -/
theorem exists_atomic_projection_closure [CompleteSpace E] (hB : 0 < B) (A : Set E) (f : E) :
    ∃ g, Projected 𝕜 (closure (budgetHull 𝕜 A B)) A B f g := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  exact exists_projected_of_complete hB ((subset_convexHull ℝ _).trans subset_closure)
    isClosed_closure.isComplete (convex_convexHull ℝ _).closure f

/-- The less sharp, often convenient normalization `‖f‖²/B`. -/
lemma Projected.dual_le {f g : E} (h : Projected 𝕜 K A B f g) (hB : 0 < B)
    {a : E} (ha : a ∈ A) : ‖inner 𝕜 (f - g) a‖ ≤ ‖f‖ ^ 2 / B := by
  apply (h.dual _ ha).trans
  exact div_le_div_of_nonneg_left (sq_nonneg _) hB (by linarith)

/-- Without any finiteness, compactness, or attainment assumption on the dictionary,
a *finite* sum of actual atoms still satisfies both norm bounds and the requested
dual estimate. The nearest point may only lie in the closure; we use the slack
between the `1/4` projection bound and `1` to pass to a feasible approximant. -/
theorem exists_atomicSum_bounded [CompleteSpace E] (hB : 0 < B) {C : ℝ}
    (hC : ∀ a ∈ A, ‖a‖ ≤ C) (f : E) :
    ∃ g, AtomicSum 𝕜 A B g ∧ ‖g‖ ≤ ‖f‖ ∧ ‖f - g‖ ≤ ‖f‖ ∧
      ∀ a ∈ A, ‖inner 𝕜 (f - g) a‖ ≤ ‖f‖ ^ 2 / B := by
  by_cases hf : f = 0
  · subst f; exact ⟨0, zero_atomicSum hB.le, le_rfl, by simp, by simp⟩
  let := InnerProductSpace.rclikeToReal 𝕜 E
  obtain ⟨p, hp⟩ := exists_atomic_projection_closure (𝕜 := 𝕜) hB A f
  let M := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let d := ‖f‖ ^ 2 / (4 * B)
  let ε := (‖f‖ ^ 2 / B - d) / M
  have hε : 0 < ε := div_pos (sub_pos.mpr (div_lt_div_of_pos_left
    (sq_pos_of_pos (norm_pos_iff.mpr hf)) hB (by linarith))) hM
  have h0 := mem_budgetHull_of_atomicSum (𝕜 := 𝕜) (A := A) hB (zero_atomicSum hB.le)
  obtain ⟨g, hg, hg₁, hg₂, hgp⟩ := feasible_approx h0 (convex_convexHull ℝ _)
    hp.mem hp.gap hε
  refine ⟨g, atomicSum_of_mem_budgetHull hB.le hg, hg₁, hg₂, ?_⟩
  intro a ha
  calc
    ‖inner 𝕜 (f - g) a‖ ≤ ‖inner 𝕜 (f - p) a‖ + ‖inner 𝕜 (p - g) a‖ := by
      rw [show f - g = (f - p) + (p - g) by abel, inner_add_left]; exact norm_add_le _ _
    _ ≤ d + ‖p - g‖ * ‖a‖ := add_le_add (hp.dual a ha) (norm_inner_le_norm ..)
    _ ≤ d + ε * M := by
      rw [norm_sub_rev p g]
      exact add_le_add_right (mul_le_mul hgp.le ((hC a ha).trans (le_max_left ..))
        (norm_nonneg _) hε.le) _
    _ = ‖f‖ ^ 2 / B := by dsimp only [ε]; rw [div_mul_cancel₀ _ hM.ne']; ring

/-- Direct `Fin n` interface for a bounded indexed dictionary. No topology on the
parameter type, compactness argument for its range, or supremum choice is needed. -/
theorem exists_indexed_sum_bounded [CompleteSpace E] {ι : Type*} (D : ι → E)
    (hB : 0 < B) {C : ℝ} (hC : ∀ t, ‖D t‖ ≤ C) (f : E) :
    ∃ (n : ℕ) (j : Fin n → ι) (c : Fin n → 𝕜), (∑ i, ‖c i‖) ≤ B ∧
      let g := ∑ i, c i • D (j i)
      ‖g‖ ≤ ‖f‖ ∧ ‖f - g‖ ≤ ‖f‖ ∧ ∀ t, ‖inner 𝕜 (f - g) (D t)‖ ≤ ‖f‖ ^ 2 / B := by
  obtain ⟨g, hs, hg, hr, hd⟩ := exists_atomicSum_bounded (𝕜 := 𝕜) (A := Set.range D) hB
    (C := C) (by rintro _ ⟨t, rfl⟩; exact hC t) f
  obtain ⟨n, j, c, hc, rfl⟩ := atomicSum_range_iff.mp hs
  exact ⟨n, j, c, hc, hg, hr, fun t ↦ hd _ ⟨t, rfl⟩⟩

end Projection

/-- Coordinate-only version for a finite set of sites and a real-valued dictionary.
The coefficients are indexed by `Fin n`. Only pointwise boundedness on the sites
is required; the parameter type `τ` and its dictionary may be completely arbitrary. -/
theorem exists_real_finset_sum {ι τ : Type*} (s : Finset ι) (D : τ → ι → ℝ)
    {B C : ℝ} (hB : 0 < B) (hC : ∀ t x, x ∈ s → |D t x| ≤ C) (f : ι → ℝ) :
    ∃ (n : ℕ) (j : Fin n → τ) (c : Fin n → ℝ), (∑ k, |c k|) ≤ B ∧
      let g := fun x ↦ ∑ k, c k * D (j k) x
      (∑ x ∈ s, (g x) ^ 2) ≤ ∑ x ∈ s, (f x) ^ 2 ∧
      (∑ x ∈ s, (f x - g x) ^ 2) ≤ ∑ x ∈ s, (f x) ^ 2 ∧
      ∀ t, |∑ x ∈ s, (f x - g x) * D t x| ≤ (∑ x ∈ s, (f x) ^ 2) / B := by
  let F : EuclideanSpace ℝ s := WithLp.toLp 2 fun x : s ↦ f x
  let d (t : τ) : EuclideanSpace ℝ s := WithLp.toLp 2 fun x : s ↦ D t x
  have hd (t : τ) : ‖d t‖ ≤ Real.sqrt ((s.card : ℝ) * C ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : s, D t i ^ 2 ≤ ∑ _i : s, C ^ 2 := Finset.sum_le_sum fun i _ ↦
        sq_le_sq.mpr ((hC t i i.2).trans (le_abs_self _))
      _ = _ := by simp
  obtain ⟨n, j, c, hc, hg, hr, hdual⟩ := exists_indexed_sum_bounded (𝕜 := ℝ) d hB hd F
  let G : EuclideanSpace ℝ s := ∑ k, c k • d (j k)
  let g (x : ι) := ∑ k, c k * D (j k) x
  have hG (i : s) : G i = g i := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ k, c k • d (j k)) = _
    rw [map_sum]
    rfl
  have hF2 : ‖F‖ ^ 2 = ∑ x ∈ s, (f x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact s.sum_coe_sort (fun x ↦ (f x) ^ 2)
  have hG2 : ‖G‖ ^ 2 = ∑ x ∈ s, (g x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [hG]; exact s.sum_coe_sort (fun x ↦ (g x) ^ 2)
  have hr2 : ‖F - G‖ ^ 2 = ∑ x ∈ s, (f x - g x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply, hG]; exact s.sum_coe_sort (fun x ↦ (f x - g x) ^ 2)
  have hip (t) : inner ℝ (F - G) (d t) = ∑ x ∈ s, (f x - g x) * D t x := by
    rw [PiLp.inner_apply]; simp only [Real.inner_apply, PiLp.sub_apply, hG]; exact s.sum_coe_sort (fun x ↦ (f x - g x) * D t x)
  refine ⟨n, j, c, by simpa only [Real.norm_eq_abs] using hc, ?_, ?_, ?_⟩
  · rw [← hG2, ← hF2]; exact pow_le_pow_left₀ (norm_nonneg _) hg 2
  · rw [← hr2, ← hF2]; exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  · intro t; rw [← hip, ← hF2, ← Real.norm_eq_abs]; exact hdual t

end E773.ProjAtom5
