import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Axis embeddings for the two definite factors of a cone

`axis C s hs` fixes the common core `C` and sends the last scalar coordinate to a
multiple of the unit vector `s`. The radial `compress` is *not* a linear map: its last
coordinate is nonnegative. `axisAt x` selects an axis on which `compress x` represents
`x`, including when the tail of `x` is zero. Use it independently in the two definite
factors; `axes_for_labels` packages this for an arbitrary family of equal-norm pairs.
-/

noncomputable section

namespace Erdos1083.ConeAxes

/-- The ambient L²-product, for either choice of tail space. -/
abbrev BigSpace (C : Type*) (P : Type*) := WithLp 2 (C × P)

/-- The same small space for both choices of tail. -/
abbrev SmallSpace (C : Type*) := BigSpace C ℝ

section Compress

variable {C P : Type*}

/-- Radial coordinates; no choice of a unit vector and no nontriviality assumption. -/
def compress [Norm P] (x : BigSpace C P) : SmallSpace C := WithLp.toLp 2 (x.fst, ‖x.snd‖)

@[simp] theorem compress_fst [Norm P] (x : BigSpace C P) : (compress x).fst = x.fst := rfl

@[simp] theorem compress_snd [Norm P] (x : BigSpace C P) : (compress x).snd = ‖x.snd‖ := rfl

@[simp] theorem norm_compress [SeminormedAddCommGroup C] [SeminormedAddCommGroup P]
    (x : BigSpace C P) : ‖compress x‖ = ‖x‖ := by
  simp only [WithLp.prod_norm_eq_of_L2, compress_fst, compress_snd, norm_norm]

@[simp] theorem compress_eq_zero_iff [NormedAddCommGroup C] [NormedAddCommGroup P]
    (x : BigSpace C P) : compress x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero (a := compress x), norm_compress, norm_eq_zero]

end Compress

section Axis

variable (C : Type*) {P : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The product of the identity on the core and the scalar isometry onto a tail line. -/
def axis (s : P) (hs : ‖s‖ = 1) : SmallSpace C →ₗᵢ[ℝ] BigSpace C P :=
  LinearIsometry.withLpProdMap 2 .id (LinearIsometry.toSpanSingleton ℝ P hs)

variable {C}

theorem axis_apply (s : P) (hs : ‖s‖ = 1) (e : SmallSpace C) :
    axis C s hs e = WithLp.toLp 2 (e.fst, e.snd • s) := rfl

@[simp] theorem axis_fst (s : P) (hs : ‖s‖ = 1) (e : SmallSpace C) :
    (axis C s hs e).fst = e.fst := rfl

@[simp] theorem axis_snd (s : P) (hs : ‖s‖ = 1) (e : SmallSpace C) :
    (axis C s hs e).snd = e.snd • s := rfl

theorem norm_axis (s : P) (hs : ‖s‖ = 1) (e : SmallSpace C) : ‖axis C s hs e‖ = ‖e‖ :=
  (axis C s hs).norm_map e

/-- On a fixed axis radial compression takes the absolute value, not the signed scalar. -/
theorem compress_axis (s : P) (hs : ‖s‖ = 1) (e : SmallSpace C) :
    compress (axis C s hs e) = WithLp.toLp 2 (e.fst, |e.snd|) := by
  simp [compress, norm_smul, hs, Real.norm_eq_abs]

theorem mem_range_axis_iff (s : P) (hs : ‖s‖ = 1) (x : BigSpace C P) :
    x ∈ (axis C s hs).toLinearMap.range ↔ x.snd ∈ ℝ ∙ s := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.snd, rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨WithLp.toLp 2 (x.fst, a), (WithLp.ext_iff 2).2 (Prod.ext rfl ha)⟩

/-- In particular if `x.snd = 0` then *every* unit axis reconstructs `x`. -/
theorem axis_compress_eq_iff (s : P) (hs : ‖s‖ = 1) (x : BigSpace C P) :
    axis C s hs (compress x) = x ↔ ‖x.snd‖ • s = x.snd := by
  rw [WithLp.ext_iff, Prod.ext_iff]
  exact and_iff_right rfl

/-- With a nonzero tail the normalized direction works without choosing a fallback. -/
theorem axis_normalized_compress (x : BigSpace C P) (hx : x.snd ≠ 0) :
    axis C (‖x.snd‖⁻¹ • x.snd) (norm_smul_inv_norm (𝕜 := ℝ) hx) (compress x) = x := by
  apply (axis_compress_eq_iff _ _ _).2
  simp [smul_smul, hx]

end Axis

section Direction

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Nontrivial P]

/-- The normalized tail if it is nonzero; at zero use one fixed unit direction in `P`. -/
def direction (v : P) : {s : P // ‖s‖ = 1} := by
  classical
  exact if hv : v = 0 then
    ⟨(exists_norm_eq P zero_le_one).choose, (exists_norm_eq P zero_le_one).choose_spec⟩
  else ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (𝕜 := ℝ) hv⟩

@[simp] theorem norm_direction (v : P) : ‖(direction v : P)‖ = 1 := (direction v).property

theorem direction_of_ne_zero {v : P} (hv : v ≠ 0) : (direction v : P) = ‖v‖⁻¹ • v := by
  simp [direction, hv]

@[simp] theorem norm_smul_direction (v : P) : ‖v‖ • (direction v : P) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · simp [direction_of_ne_zero hv, smul_smul, hv]

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The isometric embedding to pass to a chart for this particular ambient vector. -/
def axisAt (x : BigSpace C P) : SmallSpace C →ₗᵢ[ℝ] BigSpace C P :=
  axis C (direction x.snd) (direction x.snd).property

@[simp] theorem axisAt_compress (x : BigSpace C P) : axisAt x (compress x) = x :=
  (axis_compress_eq_iff _ _ x).2 (norm_smul_direction x.snd)

theorem exists_mem_range_axis (x : BigSpace C P) :
    ∃ (s : P) (hs : ‖s‖ = 1), x ∈ (axis C s hs).toLinearMap.range :=
  ⟨_, (direction x.snd).property, compress x, axisAt_compress x⟩

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [Nontrivial N]

/-- Both embeddings for every label, with their preimages in the *same* small space.
No finiteness, nonemptiness, or injectivity condition on the labels is needed. -/
theorem axes_for_labels {J : Sort*} (x : J → BigSpace C P) (z : J → BigSpace C N)
    (h : ∀ b, ‖x b‖ = ‖z b‖) :
    ∃ (i : J → SmallSpace C →ₗᵢ[ℝ] BigSpace C P) (j : J → SmallSpace C →ₗᵢ[ℝ] BigSpace C N),
      ∀ b, i b (compress (x b)) = x b ∧ j b (compress (z b)) = z b ∧
        ‖compress (x b)‖ = ‖compress (z b)‖ :=
  ⟨fun b ↦ axisAt (x b), fun b ↦ axisAt (z b), fun b ↦
    ⟨axisAt_compress _, axisAt_compress _, by simpa only [norm_compress] using h b⟩⟩

end Direction

section Inner

open scoped RealInnerProductSpace

variable {C P : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Coefficients of a red inner-product functional restricted to a specified axis. -/
theorem inner_axis (q : BigSpace C P) (s : P) (hs : ‖s‖ = 1) (e : SmallSpace C) :
    ⟪q, axis C s hs e⟫ = ⟪q.fst, e.fst⟫ + e.snd * ⟪q.snd, s⟫ := by
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, axis_fst, axis_snd,
    inner_smul_right]

end Inner

section Dimension

variable (C P : Type*) [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
  [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]

@[simp] theorem finrank_big : Module.finrank ℝ (BigSpace C P) =
    Module.finrank ℝ C + Module.finrank ℝ P :=
  (WithLp.linearEquiv 2 ℝ (C × P)).finrank_eq.trans Module.finrank_prod

@[simp] theorem finrank_small : Module.finrank ℝ (SmallSpace C) = Module.finrank ℝ C + 1 := by
  rw [finrank_big, Module.finrank_self]

end Dimension

/-- Each axis has small dimension, even if the ambient tail is infinite-dimensional. -/
theorem finrank_range_axis (C : Type*) {P : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ C] [NormedAddCommGroup P] [NormedSpace ℝ P] (s : P) (hs : ‖s‖ = 1) :
    Module.finrank ℝ (axis C s hs).toLinearMap.range = Module.finrank ℝ C + 1 :=
  (LinearMap.finrank_range_of_inj (f := (axis C s hs).toLinearMap) (axis C s hs).injective).trans
    (finrank_small C)

section SphereCoordinates

variable {P I : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [Fintype I]

/-- Quadratic equation for the one omitted coordinate of a unit tail. -/
theorem unit_coord_sq [DecidableEq I] (B : OrthonormalBasis I ℝ P) (s : P) (hs : ‖s‖ = 1) (i : I) :
    B.repr s i ^ 2 = 1 - ∑ j ∈ Finset.univ.erase i, B.repr s j ^ 2 := by
  rw [eq_sub_iff_add_eq, Finset.add_sum_erase _ (fun j ↦ B.repr s j ^ 2) (Finset.mem_univ i),
    ← EuclideanSpace.real_norm_sq_eq, B.repr.norm_map, hs, one_pow]

/-- Forgetting one basis coordinate on the unit sphere has fibers of cardinality at most two.
The bound uses extended cardinality, so it implies finiteness as well. -/
theorem unit_fiber_encard_le_two (B : OrthonormalBasis I ℝ P) (i : I) (a : {j : I // j ≠ i} → ℝ) :
    {s : P | ‖s‖ = 1 ∧ ∀ j : {j : I // j ≠ i}, B.repr s j = a j}.encard ≤ 2 := by
  classical
  let S := {s : P | ‖s‖ = 1 ∧ ∀ j : {j : I // j ≠ i}, B.repr s j = a j}
  let sign (s : P) := decide (0 ≤ B.repr s i)
  have hinj : Set.InjOn sign S := by
    rintro s ⟨hs, hsa⟩ t ⟨ht, hta⟩ hsign
    have hrest (j : I) (hj : j ≠ i) : B.repr s j = B.repr t j :=
      (hsa ⟨j, hj⟩).trans (hta ⟨j, hj⟩).symm
    have hsq : B.repr s i ^ 2 = B.repr t i ^ 2 := by
      rw [unit_coord_sq B s hs i, unit_coord_sq B t ht i]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦
        congrArg (· ^ 2 : ℝ → ℝ) (hrest j (Finset.ne_of_mem_erase hj))
    apply B.repr.injective
    apply PiLp.ext
    intro j
    rcases eq_or_ne j i with rfl | hj
    · have he : 0 ≤ B.repr s j ↔ 0 ≤ B.repr t j := decide_eq_decide.mp hsign
      have ha := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
      by_cases hz : 0 ≤ B.repr s j
      · simpa only [abs_of_nonneg hz, abs_of_nonneg (he.mp hz)] using ha
      · simpa only [abs_of_neg (lt_of_not_ge hz), abs_of_neg (lt_of_not_ge (he.not.mp hz)),
          neg_inj] using ha
    · exact hrest j hj
  calc
    S.encard ≤ (Set.univ : Set Bool).encard :=
      Set.encard_le_encard_of_injOn (Set.mapsTo_univ _ _) hinj
    _ = 2 := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]; rfl

end SphereCoordinates

end Erdos1083.ConeAxes
