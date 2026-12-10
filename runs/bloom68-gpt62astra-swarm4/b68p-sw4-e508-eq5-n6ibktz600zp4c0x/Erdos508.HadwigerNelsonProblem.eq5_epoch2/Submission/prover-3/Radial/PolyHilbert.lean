import Submission.Radial.PolyMean

/-! Weak coefficient averages and their agreement on surjectively parametrized orbits. -/
noncomputable section
namespace Radial.Poly

open PolyMean
open scoped InnerProductSpace

variable {G : Type*} [AddCommGroup G] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

lemma bd_coef (R : Rep G E) (φ : G → G) (a b : E) :
    Bd (fun t => ⟪R.U (φ t) a, b⟫_ℝ) :=
  ⟨‖a‖ * ‖b‖, fun t => by simpa only [LinearIsometryEquiv.norm_map] using
    abs_real_inner_le_norm (R.U (φ t) a) b⟩

private lemma abs_avg_le (m : IM G) {f : G → ℝ} {C : ℝ} (h : ∀ t, |f t| ≤ C) :
    |m.avg f| ≤ C := by
  rw [abs_le]
  constructor
  · simpa only [m.const] using m.mono _ _ (bd_const (-C)) ⟨C, h⟩ (fun t => (abs_le.mp (h t)).1)
  · simpa only [m.const] using m.mono _ _ ⟨C, h⟩ (bd_const C) (fun t => (abs_le.mp (h t)).2)

/-- The weak mean along an arbitrary parametrized orbit, as a functional of its input vector. -/
def functional (R : Rep G E) (m : IM G) (φ : G → G) (b : E) : E →L[ℝ] ℝ := by
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun a => m.avg (fun t => ⟪R.U (φ t) a, b⟫_ℝ)
      map_add' := fun a c => by
        simp only [map_add, inner_add_left]
        exact m.add _ _ (bd_coef R φ a b) (bd_coef R φ c b)
      map_smul' := fun r a => by
        simp only [map_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
        exact m.smul r _ (bd_coef R φ a b) }
  refine L.mkContinuous ‖b‖ fun a => ?_
  change ‖m.avg (fun t => ⟪R.U (φ t) a, b⟫_ℝ)‖ ≤ _
  rw [Real.norm_eq_abs, mul_comm]
  apply abs_avg_le m
  intro t
  simpa only [LinearIsometryEquiv.norm_map] using (abs_real_inner_le_norm (R.U (φ t) a) b)

lemma functional_apply (R : Rep G E) (m : IM G) (φ : G → G) (b a : E) :
    functional R m φ b a = m.avg (fun t => ⟪R.U (φ t) a, b⟫_ℝ) := rfl

lemma inner_orbit_diff (R : Rep G E) (g h : G) (v w : E) :
    ⟪R.U g v, R.U h w⟫_ℝ = ⟪R.U (g-h) v, w⟫_ℝ := by
  rw [← (R.U h).inner_map_map (R.U (g-h) v) w, ← R.add, show h+(g-h) = g by abel]

/-- If the weak mean kills all coboundaries, it agrees with the mean along the identity.
The Riesz vector of the difference is fixed, and the difference vanishes on every fixed vector. -/
theorem functional_eq_id_of_kills [CompleteSpace E] (R : Rep G E) (m : IM G) (φ : G → G) (b : E)
    (hk : ∀ z a, functional R m φ b (R.U z a - a) = 0) :
    functional R m φ b = functional R m id b := by
  let D := functional R m φ b - functional R m id b
  have φinv (z : G) (a : E) : functional R m φ b (R.U z a) = functional R m φ b a := by
    simpa only [map_sub, sub_eq_zero] using hk z a
  have linv (z : G) (a : E) : functional R m id b (R.U z a) = functional R m id b a := by
    simp only [functional_apply, id_eq, ← R.add]
    exact m.shift (fun t => ⟪R.U t a, b⟫_ℝ) (bd_coef R id a b) z
  have dinv (z : G) (a : E) : D (R.U z a) = D a := by
    simp only [D, sub_apply, φinv, linv]
  let d := (InnerProductSpace.toDual ℝ E).symm D
  have hD (x : E) : ⟪d,x⟫_ℝ = D x := InnerProductSpace.toDual_symm_apply
  have fixed (z : G) : R.U z d = d := by
    apply ext_inner_right ℝ
    intro y
    rw [(R.U z).inner_map_eq_flip, hD, hD, ← dinv z ((R.U z).symm y), (R.U z).apply_symm_apply]
  have hz : d = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [hD]
    change (m.avg (fun t => ⟪R.U (φ t) d,b⟫_ℝ)) - (m.avg (fun t => ⟪R.U t d,b⟫_ℝ)) = 0
    simp only [fixed, sub_self]
  ext x
  apply sub_eq_zero.mp
  change D x = 0
  rw [← hD, hz, inner_zero_left]

end Radial.Poly
