import FormalConjecturesUtil
/-!
# Deterministic frames from maximal evaluation minors
-/
noncomputable section
open scoped Matrix
namespace FlexBasis3
variable {I J X : Type*} {k : ℕ}
def evalMatrix (g : Fin k → I → ℝ) (b : Fin k → I) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => g j (b i)
@[simp] theorem evalMatrix_apply (g : Fin k → I → ℝ) (b : Fin k → I) (i j : Fin k) :
    evalMatrix g b i j = g j (b i) := rfl
def minor (g : Fin k → I → ℝ) (b : Fin k → I) : ℝ := (evalMatrix g b).det
def RankLE (C : Set (I → ℝ)) (k : ℕ) : Prop :=
  ∀ (f : Fin (k+1) → I → ℝ), (∀ j, f j ∈ C) → ∀ b, minor f b = 0
def AtMax (C : Set (I → ℝ)) (g : Fin k → I → ℝ) (b : Fin k → I) : Prop :=
  ∀ (f : Fin k → I → ℝ), (∀ j, f j ∈ C) → |minor f b| ≤ |minor g b|
def Active (C : Set (I → ℝ)) (b : Fin k → I) : Prop :=
  ∃ f : Fin k → I → ℝ, (∀ j, f j ∈ C) ∧ minor f b ≠ 0
def IsAuerbach (C : Set (I → ℝ)) (g : Fin k → I → ℝ) : Prop :=
  (∀ j, g j ∈ C) ∧ ∀ b, AtMax C g b
def coeff (g : Fin k → I → ℝ) (b : Fin k → I) (w : I → ℝ) : Fin k → ℝ :=
  (evalMatrix g b)⁻¹ *ᵥ (fun i => w (b i))
def combine (g : Fin k → I → ℝ) (c : Fin k → ℝ) : I → ℝ := fun x => ∑ j, g j x * c j
variable {C : Set (I → ℝ)} {g f : Fin k → I → ℝ} {b b' : Fin k → I} {w : I → ℝ}
@[simp] theorem minor_zero (g : Fin 0 → I → ℝ) (b : Fin 0 → I) : minor g b = 1 :=
  Matrix.det_fin_zero
theorem minor_snoc (hb : minor g b ≠ 0) (w : I → ℝ) (x : I) :
    minor (Fin.snoc g w) (Fin.snoc b x) = minor g b * (w x - combine g (coeff g b w) x) := by
  let A := evalMatrix g b
  let B : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun i _ => w (b i)
  let R : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ j => g j x
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => w x
  let N := evalMatrix (Fin.snoc g w) (Fin.snoc b x)
  let e : Fin k ⊕ Fin 1 ≃ Fin (k+1) := finSumFinEquiv
  have hblock : N.submatrix e e = Matrix.fromBlocks A B R D := by
    rw [show N = evalMatrix (Fin.append g (fun _ : Fin 1 => w))
        (Fin.append b (fun _ : Fin 1 => x)) by simp [N, Fin.append_right_eq_snoc]]
    ext i j
    cases i <;> cases j <;> simp [e, A, B, R, D]
  let : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hb)
  change N.det = A.det * _
  rw [← Matrix.det_submatrix_equiv_self e N, hblock, Matrix.det_fromBlocks₁₁,
    Matrix.det_fin_one, Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc]
  rfl
theorem combine_coeff (hr : RankLE C k) (hg : ∀ j, g j ∈ C) (hb : minor g b ≠ 0)
    (hw : w ∈ C) : combine g (coeff g b w) = w := by
  have hfw : ∀ j, Fin.snoc (α := fun _ => I → ℝ) g w j ∈ C := Fin.lastCases (by simpa using hw) (fun j => by
    simpa using hg j)
  funext x
  have h := hr _ hfw (Fin.snoc b x)
  rw [minor_snoc hb] at h
  exact (sub_eq_zero.mp (mul_eq_zero.mp h |>.resolve_left hb)).symm
theorem eq_coeff_of_combine_eq (hb : minor g b ≠ 0) {c : Fin k → ℝ} (hc : combine g c = w) :
    c = coeff g b w := by
  subst w
  change c = (evalMatrix g b)⁻¹ *ᵥ ((evalMatrix g b) *ᵥ c)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb), Matrix.one_mulVec]
theorem evalMatrix_update (g : Fin k → I → ℝ) (b : Fin k → I) (w : I → ℝ) (j : Fin k) :
    evalMatrix (Function.update g j w) b = (evalMatrix g b).updateCol j (fun i => w (b i)) := by
  ext i a
  by_cases h : a = j
  · subst a; simp
  · simp [h, Function.update_of_ne]
theorem coeff_eq_minor_div (g : Fin k → I → ℝ) (b : Fin k → I) (w : I → ℝ) (j : Fin k) :
    coeff g b w j = minor (Function.update g j w) b / minor g b := by
  by_cases hb : minor g b = 0
  · have h : ¬ IsUnit (evalMatrix g b).det := by simpa only [isUnit_iff_ne_zero, not_not, minor] using hb
    simp [coeff, (evalMatrix g b).nonsing_inv_apply_not_isUnit h, hb]
  · apply (eq_div_iff hb).mpr
    rw [mul_comm]
    simp only [minor, evalMatrix_update]
    exact (congrFun ((evalMatrix g b).det_smul_inv_mulVec_eq_cramer (fun i => w (b i))
      (isUnit_iff_ne_zero.mpr hb)) j).trans (Matrix.cramer_apply _ _ _)
theorem abs_coeff_le_one (hg : ∀ j, g j ∈ C) (hb : minor g b ≠ 0) (hm : AtMax C g b)
    (hw : w ∈ C) (j : Fin k) : |coeff g b w j| ≤ 1 := by
  rw [coeff_eq_minor_div, abs_div, div_le_one (abs_pos.mpr hb)]
  apply hm
  intro a
  by_cases h : a = j
  · simpa [h] using hw
  · simpa [Function.update_of_ne h] using hg a
def coordMatrix (g : Fin k → I → ℝ) (b : Fin k → I) (f : Fin k → I → ℝ) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => coeff g b (f j) i
theorem evalMatrix_factor (hr : RankLE C k) (hg : ∀ j, g j ∈ C) (hb : minor g b ≠ 0)
    (hf : ∀ j, f j ∈ C) (b' : Fin k → I) :
    evalMatrix f b' = evalMatrix g b' * coordMatrix g b f := by
  ext i j
  exact (congrFun (combine_coeff hr hg hb (hf j)) (b' i)).symm
theorem minor_factor (hr : RankLE C k) (hg : ∀ j, g j ∈ C) (hb : minor g b ≠ 0)
    (hf : ∀ j, f j ∈ C) (b' : Fin k → I) :
    minor f b' = minor g b' * (coordMatrix g b f).det :=
  (congrArg Matrix.det (evalMatrix_factor hr hg hb hf b')).trans (Matrix.det_mul _ _)
theorem abs_det_coordMatrix_le_one (hr : RankLE C k) (hg : ∀ j, g j ∈ C) (hb : minor g b ≠ 0)
    (hm : AtMax C g b) (hf : ∀ j, f j ∈ C) : |(coordMatrix g b f).det| ≤ 1 := by
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr hb)).mp
  rw [mul_one, ← abs_mul, ← minor_factor hr hg hb hf b]
  exact hm f hf
theorem isAuerbach_of_atMax (hr : RankLE C k) (hg : ∀ j, g j ∈ C) (hb : minor g b ≠ 0)
    (hm : AtMax C g b) : IsAuerbach C g := by
  refine ⟨hg, fun b' f hf => ?_⟩
  rw [minor_factor hr hg hb hf b', abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_det_coordMatrix_le_one hr hg hb hm hf)
theorem minor_ne_zero_of_atMax (hm : AtMax C g b) (ha : Active C b) : minor g b ≠ 0 := by
  obtain ⟨f, hf, hn⟩ := ha
  exact abs_pos.mp ((abs_pos.mpr hn).trans_le (hm f hf))
theorem minor_ne_zero_of_active (h : IsAuerbach C g) (ha : Active C b) : minor g b ≠ 0 :=
  minor_ne_zero_of_atMax (h.2 b) ha
def relabelClass (e : J ≃ I) (C : Set (I → ℝ)) : Set (J → ℝ) := {v | v ∘ e.symm ∈ C}
@[simp] theorem comp_mem_relabelClass (e : J ≃ I) (w : I → ℝ) : w ∘ e ∈ relabelClass e C ↔ w ∈ C := by
  simp [relabelClass, Function.comp_assoc]
theorem minor_comp_labels (e : J → I) (g : Fin k → I → ℝ) (d : Fin k → J) :
    minor (fun j => g j ∘ e) d = minor g (e ∘ d) := rfl
theorem rankLE_relabel_iff (e : J ≃ I) : RankLE (relabelClass e C) k ↔ RankLE C k := by
  constructor
  · intro h f hf b
    have := h (fun j => f j ∘ e) (fun j => (comp_mem_relabelClass e _).2 (hf j)) (e.symm ∘ b)
    simpa [minor_comp_labels, ← Function.comp_assoc] using this
  · intro h f hf d
    have := h (fun j => f j ∘ e.symm) hf (e ∘ d)
    simpa [minor_comp_labels, ← Function.comp_assoc] using this
theorem active_relabel_iff (e : J ≃ I) (d : Fin k → J) :
    Active (relabelClass e C) d ↔ Active C (e ∘ d) := by
  constructor
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun j => f j ∘ e.symm, hf, ?_⟩
    simpa [minor_comp_labels, ← Function.comp_assoc] using hn
  · rintro ⟨f, hf, hn⟩
    exact ⟨fun j => f j ∘ e, fun j => (comp_mem_relabelClass e _).2 (hf j), hn⟩
theorem atMax_relabel_iff (e : J ≃ I) (d : Fin k → J) :
    AtMax (relabelClass e C) (fun j => g j ∘ e) d ↔ AtMax C g (e ∘ d) := by
  constructor
  · intro h f hf
    exact h (fun j => f j ∘ e) (fun j => (comp_mem_relabelClass e _).2 (hf j))
  · intro h f hf
    have := h (fun j => f j ∘ e.symm) hf
    simpa [minor_comp_labels, ← Function.comp_assoc] using this
theorem isAuerbach_relabel_iff (e : J ≃ I) :
    IsAuerbach (relabelClass e C) (fun j => g j ∘ e) ↔ IsAuerbach C g := by
  constructor
  · rintro ⟨hg, hm⟩
    refine ⟨fun j => (comp_mem_relabelClass e _).1 (hg j), fun b => ?_⟩
    simpa [← Function.comp_assoc] using (atMax_relabel_iff e (e.symm ∘ b)).1 (hm _)
  · rintro ⟨hg, hm⟩
    exact ⟨fun j => (comp_mem_relabelClass e _).2 (hg j),
      fun d => (atMax_relabel_iff e d).2 (hm _)⟩
theorem continuous_minor [TopologicalSpace X] {G : X → Fin k → I → ℝ} {B : X → Fin k → I}
    (h : ∀ i j, Continuous (fun x => G x j (B x i))) : Continuous (fun x => minor (G x) (B x)) :=
  (continuous_matrix (f := fun x => evalMatrix (G x) (B x)) h).matrix_det
theorem measurable_minor [MeasurableSpace X] {G : X → Fin k → I → ℝ} {B : X → Fin k → I}
    (h : ∀ i j, Measurable (fun x => G x j (B x i))) : Measurable (fun x => minor (G x) (B x)) := by
  have hd : Continuous (fun a : Fin k → Fin k → ℝ => (Matrix.of a).det) :=
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
  exact hd.measurable.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ (h i))
theorem measurable_coeff [MeasurableSpace X] {G : X → Fin k → I → ℝ} {B : X → Fin k → I}
    {W : X → I → ℝ} (hG : ∀ i j, Measurable (fun x => G x j (B x i)))
    (hW : ∀ i, Measurable (fun x => W x (B x i))) : Measurable (fun x => coeff (G x) (B x) (W x)) := by
  apply measurable_pi_lambda
  intro j
  simp only [coeff_eq_minor_div]
  refine (measurable_minor ?_).div (measurable_minor hG)
  intro i a
  by_cases h : a = j
  · simpa [h] using hW i
  · simpa [Function.update_of_ne h] using hG i a
theorem span_range_eq (hr : RankLE C k) (hg : ∀ j, g j ∈ C) (hb : minor g b ≠ 0) :
    Submodule.span ℝ (Set.range g) = Submodule.span ℝ C := by
  apply le_antisymm (Submodule.span_mono (Set.range_subset_iff.mpr hg))
  apply Submodule.span_le.mpr
  intro w hw
  let c := coeff g b w
  have h : w = ∑ j, c j • g j := by
    rw [← combine_coeff hr hg hb hw]
    ext i
    simp [combine, c, Finset.sum_apply, mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
theorem rankLE_of_finrank_le {V : Submodule ℝ (I → ℝ)} [FiniteDimensional ℝ V]
    (hCV : C ⊆ V) (hV : Module.finrank ℝ V ≤ k) : RankLE C k := by
  intro f hf b
  by_contra hn
  let u : Fin (k+1) → V := fun j => ⟨f j, hCV (hf j)⟩
  let L := (LinearMap.funLeft ℝ ℝ b).comp V.subtype
  have hi : LinearIndependent ℝ (L ∘ u) :=
    Matrix.linearIndependent_cols_of_det_ne_zero (A := evalMatrix f b) hn
  have hc := (LinearIndependent.of_comp L hi).fintype_card_le_finrank
  rw [Fintype.card_fin] at hc
  omega
end FlexBasis3
