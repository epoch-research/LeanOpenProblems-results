import Submission.E101.Camera.ChartGeometry
import Submission.E101.Camera.ChartChange
import Submission.E101.Stationary.SceneryCocycle

/-! # Stationary public-field law

`Law` lives over an existing probability space (`Type`, not a field of bundled
sample types). One strict countable `PGL` cocycle, with readable `GL` lifts,
acts on every projective fiber. The lifts need not form a `GL` cocycle. The
physical and name assertions hold simultaneously a.s. on the active factor.
-/
namespace E101.Camera
open Process Periods Stationary MeasureTheory Matrix Function Submodule
open scoped MatrixGroups
noncomputable section

structure Atlas (k : Subfield ℝ) (Ω : Type) [MeasurableSpace Ω] [AddAction Cell Ω] (m : ℕ) : Type where
  view : Ω → Display k m
  measurable_q (i : Flag) : Measurable fun z => (view z).q i
  measurable_col (j : Fin m) : Measurable fun z => (view z).col j
  lift : Cell → Ω → GLab k m
  measurable_lift (g : Cell) : @Measurable _ _ _ ⊤ (lift g)
  zero (z : Ω) : ProjGenLinGroup.mk (lift 0 z) = 1
  add (g h : Cell) (z : Ω) : ProjGenLinGroup.mk (lift (g+h) z) =
    ProjGenLinGroup.mk (lift g (h +ᵥ z)) * ProjGenLinGroup.mk (lift h z)

structure Law (k : Subfield ℝ) [Countable k] {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (gap : ℝ) (X : Ω → Code) (m : ℕ) : Type extends Atlas k Ω m where
  drawing : IsDrawing μ gap X
  geometry : ∀ᵐ z ∂μ, Geometry (X z) (view z)
  motion : ∀ᵐ z ∂μ, ∀ g : Cell, ∃ t > (0 : ℝ), Match (view z) (view (g +ᵥ z)) g (lift g z) t

variable {k : Subfield ℝ} {m : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω]

namespace Atlas
variable (F : Atlas k Ω m)

/-- Old chart to new chart. This group element, unlike an individual lift,
composes exactly, including on the exceptional orbits. -/
def change (g : Cell) (z : Ω) : PGLab k m := ProjGenLinGroup.mk (F.lift g z)

@[simp] theorem change_zero (z : Ω) : F.change 0 z = 1 := F.zero z

theorem change_add (g h : Cell) (z : Ω) : F.change (g+h) z = F.change g (h +ᵥ z) * F.change h z := F.add g h z

theorem measurable_camera {v : Ω → Fin m → ℝ} (mv : Measurable v) : Measurable fun z => (F.view z).camera (v z) := by
  simp only [Display.camera,Fintype.linearCombination_apply]
  exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp mv).smul (F.measurable_col j)

theorem measurable_change (g : Cell) : @Measurable _ _ _ ⊤ (F.change g) := by
  let : MeasurableSpace (PGLab k m) := ⊤
  exact (measurable_from_top (f := ProjGenLinGroup.mk (n := Fin m) (R := k))).comp (F.measurable_lift g)

theorem inverse_change (g : Cell) (z : Ω) : F.change (-g) (g +ᵥ z) = (F.change g z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← F.change_add,neg_add_cancel,F.change_zero]

/-- Transport *any* continuous-action fiber, e.g. moving choices of local
charts. The measurable tests use the discrete public group. -/
def cocycle (S : Type) [TopologicalSpace S] [MeasurableSpace S] [MulAction (PGLab k m) S]
    [ContinuousConstSMul (PGLab k m) S] : Scenery.Cocycle Ω S where
  transport g z := ⟨(F.change g z • ·),continuous_const_smul _⟩
  meas g v := (measurable_from_top (f := fun A : PGLab k m => A • v)).comp (F.measurable_change g)
  zero z v := by change F.change 0 z • v = v; simp [change,F.zero]
  add g h z v := by change F.change (g+h) z • v = _; rw [change,F.add,mul_smul]; rfl

end Atlas

/-- Total optional projective point, with no dummy point at a zero slot. -/
def point? (v : V k m) : Option (Projectivization k (V k m)) :=
  open scoped Classical in if h : v = 0 then none else some (Projectivization.mk k v h)

theorem point?_shift {v w : V k m} {A : GLab k m} (hr : RayEq w (A • v)) :
    point? w = (point? v).map (ProjGenLinGroup.mk A • ·) := by
  classical
  obtain ⟨c,e⟩ := hr
  by_cases hv : v = 0
  · simp [hv] at e; simp [point?,hv,e]
  · have hw : w ≠ 0 := by rw [e,smul_ne_zero_iff_right (Units.ne_zero c)]; exact (smul_ne_zero_iff_ne A).mpr hv
    simp only [point?,dif_neg hw,dif_neg hv,Option.map_some,Projectivization.PGL.mk_smul_mk,Option.some.injEq]
    exact (Projectivization.mk_eq_mk_iff' k ..).mpr ⟨(c : k),e.symm⟩

namespace Law
variable [Countable k] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} (L : Law k μ gap X m)

/-- These Borel projective readings can be evaluated at a base-dependent
enumerated wire or at any finite list of such wires. -/
theorem measurable_point (i : Flag) : @Measurable _ _ _ ⊤ (fun z => point? ((L.view z).q i)) := by
  let : MeasurableSpace (Option (Projectivization k (V k m))) := ⊤
  exact (measurable_of_countable (point? (k := k) (m := m))).comp (L.measurable_q i)

theorem point_shift : ∀ᵐ z ∂μ, ∀ (g : Cell) (i : Flag), point? ((L.view (g +ᵥ z)).q i) =
    (point? ((L.view z).q (Code.moveFlag g i))).map (L.change g z • ·) := by
  filter_upwards [L.motion] with z hz g i
  obtain ⟨_,_,h⟩ := hz g; exact point?_shift (h.rays i)

/-- Membership transport for broadness: one image subspace works for all
names, even for a sample-dependent subspace or one with no frame of names. -/
theorem subspace_shift : ∀ᵐ z ∂μ, ∀ (g : Cell) (S : Submodule k (V k m)) (i : Flag),
    (L.view (g +ᵥ z)).q i ∈ S.map (glEquiv (L.lift g z)).toLinearMap ↔
    (L.view z).q (Code.moveFlag g i) ∈ S := by
  filter_upwards [L.motion] with z hz g S i
  obtain ⟨_,_,h⟩ := hz g; obtain ⟨c,eqn⟩ := h.rays i
  rw [eqn,Submodule.smul_mem_iff _ c.ne_zero,← gl_apply]
  exact ⟨fun ⟨v,hv,he⟩ => (glEquiv _).injective he ▸ hv,fun hv => ⟨_,hv,rfl⟩⟩

include L in
/-- Activity and a genuine marked two-space rule out a vacuous rank. -/
theorem two_le : 2 ≤ m := by
  by_contra! lt
  have dead : ∀ᵐ z ∂μ, (X z).live 0 = false := by
    filter_upwards [L.drawing.valid,L.geometry] with z hz H
    apply Bool.eq_false_iff.mpr; intro hp
    have le := Submodule.finrank_le (span k (Set.range fun a : Role => (L.view z).q (0,a)))
    rw [H.pencil_rank hz hp,Module.finrank_fin_fun] at le; omega
  have e : (∫ z, liveAtZero (X z) ∂μ) = 0 := (integral_congr_ae (dead.mono fun z h => show liveAtZero (X z) = 0 by simp [liveAtZero,h])).trans (by simp)
  exact L.drawing.active.ne' e

end Law
end
end E101.Camera
