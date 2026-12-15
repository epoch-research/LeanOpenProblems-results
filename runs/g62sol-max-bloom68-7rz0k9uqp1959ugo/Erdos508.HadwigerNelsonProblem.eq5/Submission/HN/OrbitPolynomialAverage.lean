import Submission.HN.OrbitPolynomialInterval
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak interval averaging in real Hilbert spaces

The average of a bounded vector map is characterized by its scalar pairings.
In particular, even nonmeasurable orbits can be averaged. Jensen's inequality
and the translation boundary estimate are inherited from the scalar average.
-/

namespace HN.Orbit

open Set HN.Regularize
open scoped InnerProductSpace

section BoundedVectors

variable {X Y H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Uniformly bounded vector-valued functions, without any regularity requirement. -/
def boundedVectors (X H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Submodule ℝ (X → H) where
  carrier := {f | ∃ B : ℝ, ∀ t, ‖f t‖ ≤ B}
  zero_mem' := ⟨0, fun _ => norm_zero.le⟩
  add_mem' := by
    rintro f g ⟨B, hB⟩ ⟨C, hC⟩
    exact ⟨B + C, fun t => (norm_add_le _ _).trans (add_le_add (hB t) (hC t))⟩
  smul_mem' c := by
    rintro f ⟨B, hB⟩
    refine ⟨‖c‖ * B, fun t => ?_⟩
    change ‖c • f t‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)

abbrev BoundedVectors (X H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  ↥(boundedVectors X H)

namespace BoundedVectors

/-- Package a vector-valued function with a uniform bound. -/
def ofBound (f : X → H) (B : ℝ) (hB : ∀ t, ‖f t‖ ≤ B) : BoundedVectors X H :=
  ⟨f, ⟨B, hB⟩⟩

@[simp] theorem ofBound_apply (f : X → H) (B : ℝ) (hB : ∀ t, ‖f t‖ ≤ B) (t : X) :
    (ofBound f B hB).1 t = f t := rfl

@[ext] theorem ext {F G : BoundedVectors X H} (h : ∀ t, F.1 t = G.1 t) : F = G :=
  Subtype.ext (funext h)

/-- The constant vector map. -/
def const (y : H) : BoundedVectors X H := ofBound (fun _ => y) ‖y‖ (fun _ => le_rfl)

@[simp] theorem const_apply (y : H) (t : X) : (const y : BoundedVectors X H).1 t = y := rfl

/-- Evaluation as a linear map. -/
def pointEval (t : X) : BoundedVectors X H →ₗ[ℝ] H where
  toFun F := F.1 t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (F : ι → BoundedVectors X H) (t : X) :
    (∑ i ∈ s, F i).1 t = ∑ i ∈ s, (F i).1 t := map_sum (pointEval t) F s

/-- Precompose a bounded vector map with an arbitrary function. -/
def precomp (h : Y → X) : BoundedVectors X H →ₗ[ℝ] BoundedVectors Y H where
  toFun F := ⟨F.1 ∘ h, let ⟨B, hB⟩ := F.2; ⟨B, fun t => hB (h t)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem precomp_apply (h : Y → X) (F : BoundedVectors X H) (t : Y) :
    (precomp h F).1 t = F.1 (h t) := rfl

variable [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Apply a linear isometry pointwise. -/
def mapIso (u : H ≃ₗᵢ[ℝ] K) : BoundedVectors X H →ₗ[ℝ] BoundedVectors X K where
  toFun F := ⟨fun t => u (F.1 t), by
    obtain ⟨B, hB⟩ := F.2
    exact ⟨B, fun t => by simpa only [u.norm_map] using hB t⟩⟩
  map_add' F G := ext fun t => map_add u (F.1 t) (G.1 t)
  map_smul' c F := ext fun t => map_smul u c (F.1 t)

@[simp] theorem mapIso_apply (u : H ≃ₗᵢ[ℝ] K) (F : BoundedVectors X H) (t : X) :
    (mapIso u F).1 t = u (F.1 t) := rfl

end BoundedVectors
end BoundedVectors

namespace BoundedVectors

variable {X Y H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bounded scalar map obtained from pointwise inner products. -/
def inner (F G : BoundedVectors X H) : BoundedFunctions X :=
  ⟨fun t => ⟪F.1 t, G.1 t⟫_ℝ, by
    obtain ⟨B, hB⟩ := F.2
    obtain ⟨C, hC⟩ := G.2
    exact ⟨max B 0 * max C 0, fun t => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((hB t).trans (le_max_left _ _)) ((hC t).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))⟩⟩

@[simp] theorem inner_apply (F G : BoundedVectors X H) (t : X) :
    (F.inner G).1 t = ⟪F.1 t, G.1 t⟫_ℝ := rfl

/-- A bounded scalar map obtained by pairing with a fixed vector. -/
def innerConst (F : BoundedVectors X H) (y : H) : BoundedFunctions X := F.inner (const y)

@[simp] theorem innerConst_apply (F : BoundedVectors X H) (y : H) (t : X) :
    (F.innerConst y).1 t = ⟪F.1 t, y⟫_ℝ := rfl

@[simp] theorem innerConst_precomp (h : Y → X) (F : BoundedVectors X H) (y : H) :
    (precomp h F).innerConst y = BoundedFunctions.precomp h (F.innerConst y) := rfl

/-- The squared norm as a bounded scalar map. -/
def normSq (F : BoundedVectors X H) : BoundedFunctions X := F.inner F

@[simp] theorem normSq_apply (F : BoundedVectors X H) (t : X) :
    F.normSq.1 t = ‖F.1 t‖^2 := real_inner_self_eq_norm_sq _

end BoundedVectors

namespace IntervalAverage

variable {E : Subfield ℝ} (M : IntervalAverage E)
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable section

private def weakFunctionalLinear (F : BoundedVectors E H) : H →ₗ[ℝ] ℝ where
  toFun y := M.toLinearMap (F.innerConst y)
  map_add' y z := by
    rw [← map_add]
    congr 1
    exact BoundedFunctions.ext fun t => inner_add_right _ _ _
  map_smul' c y := by
    rw [← map_smul]
    congr 1
    exact BoundedFunctions.ext fun t => inner_smul_right _ _ _

private def weakFunctional (F : BoundedVectors E H) : H →L[ℝ] ℝ :=
  (M.weakFunctionalLinear F).mkContinuous (Classical.choose F.2) fun y => by
    change ‖M.toLinearMap (F.innerConst y)‖ ≤ Classical.choose F.2 * ‖y‖
    rw [Real.norm_eq_abs]
    exact M.abs_le_of_bound fun t _ => (abs_real_inner_le_norm (F.1 t) y).trans
      (mul_le_mul_of_nonneg_right (Classical.choose_spec F.2 t) (norm_nonneg _))

private theorem inner_riesz (F : BoundedVectors E H) (y : H) :
    ⟪(InnerProductSpace.toDual ℝ H).symm (M.weakFunctional F), y⟫_ℝ =
      M.toLinearMap (F.innerConst y) := InnerProductSpace.toDual_symm_apply

/-- The weak average of a bounded map, obtained by real Fréchet–Riesz representation. -/
def weakAverage : BoundedVectors E H →ₗ[ℝ] H where
  toFun F := (InnerProductSpace.toDual ℝ H).symm (M.weakFunctional F)
  map_add' F G := ext_inner_right ℝ fun y => by
    rw [inner_add_left, M.inner_riesz, M.inner_riesz, M.inner_riesz, ← map_add]
    congr 1
    exact BoundedFunctions.ext fun t => inner_add_left _ _ _
  map_smul' c F := ext_inner_right ℝ fun y => by
    rw [real_inner_smul_left, M.inner_riesz, M.inner_riesz, ← smul_eq_mul, ← map_smul]
    congr 1
    exact BoundedFunctions.ext fun _ => real_inner_smul_left _ _ _

/-- Weak averages are characterized by their pairings with all fixed vectors. -/
@[simp] theorem inner_weakAverage (F : BoundedVectors E H) (y : H) :
    ⟪M.weakAverage F, y⟫_ℝ = M.toLinearMap (F.innerConst y) := M.inner_riesz F y

/-- Like the scalar average, the weak average depends only on the interval restriction. -/
theorem weakAverage_congr {F G : BoundedVectors E H}
    (h : ∀ t ∈ Icc (0 : E) 1, F.1 t = G.1 t) : M.weakAverage F = M.weakAverage G := by
  apply ext_inner_right ℝ
  intro y
  rw [M.inner_weakAverage, M.inner_weakAverage]
  exact M.congr fun t ht => by simp only [BoundedVectors.innerConst_apply, h t ht]

variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Linear isometries commute with weak averages. -/
theorem weakAverage_mapIso (u : H ≃ₗᵢ[ℝ] K) (F : BoundedVectors E H) :
    M.weakAverage (BoundedVectors.mapIso u F) = u (M.weakAverage F) := by
  apply ext_inner_right ℝ
  intro y
  rw [u.inner_map_eq_flip, M.inner_weakAverage, M.inner_weakAverage]
  congr 1
  exact BoundedFunctions.ext fun _ => u.inner_map_eq_flip _ _

omit [CompleteSpace H] in
private theorem norm_le_of_abs_inner_le (x : H) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y : H, |⟪x, y⟫_ℝ| ≤ B * ‖y‖) : ‖x‖ ≤ B := by
  by_cases hx : ‖x‖ = 0
  · simpa only [hx] using hB
  · have hh := h x
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hh
    exact le_of_mul_le_mul_right hh (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))

/-- The weak average has norm at most any bound valid on the interval. -/
theorem norm_weakAverage_le (F : BoundedVectors E H) (B : ℝ)
    (hB : ∀ t ∈ Icc (0 : E) 1, ‖F.1 t‖ ≤ B) : ‖M.weakAverage F‖ ≤ B := by
  refine norm_le_of_abs_inner_le _ ((norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)) ?_
  intro y
  rw [M.inner_weakAverage]
  exact M.abs_le_of_bound fun t ht => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _))

/-- Translating the input costs at most the pointwise norm bound times `2|s|`. -/
theorem norm_weakAverage_shift_sub_le (s : E) (F : BoundedVectors E H) (B : ℝ)
    (hB : ∀ t, ‖F.1 t‖ ≤ B) :
    ‖M.weakAverage (BoundedVectors.precomp (· + s) F) - M.weakAverage F‖ ≤
      2 * |(s : ℝ)| * B := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine norm_le_of_abs_inner_le _ (by positivity) ?_
  intro y
  rw [inner_sub_left, M.inner_weakAverage, M.inner_weakAverage, BoundedVectors.innerConst_precomp,
    mul_assoc]
  exact M.abs_shift_sub_le s (F.innerConst y) (B * ‖y‖) fun t =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _))

/-- Jensen for the squared norm, by averaging the squared distance to the weak average. -/
theorem norm_weakAverage_sq_le (F : BoundedVectors E H) :
    ‖M.weakAverage F‖^2 ≤ M.toLinearMap F.normSq := by
  let z : H := M.weakAverage F
  let W := (F - BoundedVectors.const z).normSq
  have hW : W = F.normSq - (2 : ℝ) • F.innerConst z + BoundedFunctions.const (‖z‖^2) := by
    apply BoundedFunctions.ext
    intro t
    change W.1 t = F.normSq.1 t - 2 * (F.innerConst z).1 t + ‖z‖^2
    rw [BoundedVectors.normSq_apply, BoundedVectors.normSq_apply,
      BoundedVectors.innerConst_apply]
    exact norm_sub_sq_real _ _
  have h := M.nonneg W fun t _ => by rw [BoundedVectors.normSq_apply]; positivity
  rw [hW, map_add, map_sub, map_smul, smul_eq_mul, M.map_const, ← M.inner_weakAverage,
    show M.weakAverage F = z from rfl, real_inner_self_eq_norm_sq] at h
  change ‖z‖^2 ≤ M.toLinearMap F.normSq
  linarith

end
end IntervalAverage
end HN.Orbit
