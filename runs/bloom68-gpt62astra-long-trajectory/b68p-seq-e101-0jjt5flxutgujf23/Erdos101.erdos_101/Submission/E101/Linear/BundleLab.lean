import Submission.E101.Linear.MotionFlags
import Submission.E101.Process.Mask

/-! # Moving a full parent motion between physical labs

The old polynomial `k + a*t` is read at `g.1 + t` in the new lab. There is
no height term in the transport of a *motion*. The calculation below at the
Jacobian rows does not even require noncoincident base velocities.
-/
namespace E101.Bundle
open Process Motion Matrix LinearMap Stationary
noncomputable section

abbrev Profile := FlagSlot → ℝ

def labMap (g : Cell) : Profile →ₗ[ℝ] Profile where
  toFun w s := if s.2 = 0 then w (Code.moveFlag g s.1,0) + (g.1 : ℝ) * w (Code.moveFlag g s.1,1)
    else w (Code.moveFlag g s.1,1)
  map_add' w u := by funext s; by_cases h : s.2 = 0 <;> simp [h]; ring
  map_smul' a w := by funext s; by_cases h : s.2 = 0 <;> simp [h]; ring

@[simp] theorem labMap_k (g : Cell) (w : Profile) (i : Flag) :
    labMap g w (i,0) = w (Code.moveFlag g i,0) + (g.1 : ℝ) * w (Code.moveFlag g i,1) := rfl
@[simp] theorem labMap_a (g : Cell) (w : Profile) (i : Flag) :
    labMap g w (i,1) = w (Code.moveFlag g i,1) := rfl

@[simp] theorem labMap_zero (w : Profile) : labMap 0 w = w := by
  funext ⟨i,c⟩; fin_cases c <;> simp

theorem labMap_add (g h : Cell) (w : Profile) : labMap (g+h) w = labMap g (labMap h w) := by
  funext ⟨i,c⟩; fin_cases c <;> simp [add_mul]; ring

/-- The ambient linear equivalence (the inverse is the negative lab shift). -/
def lab (g : Cell) : Profile ≃ₗ[ℝ] Profile :=
  { labMap g with
    invFun := labMap (-g)
    left_inv := fun w => by change labMap (-g) (labMap g w) = w; rw [← labMap_add,neg_add_cancel,labMap_zero]
    right_inv := fun w => by change labMap g (labMap (-g) w) = w; rw [← labMap_add,add_neg_cancel,labMap_zero] }

@[simp] theorem lab_apply (g : Cell) (w : Profile) : lab g w = labMap g w := rfl

theorem measurable_lab {Ω : Type*} [MeasurableSpace Ω] {w : Ω → Profile}
    (hw : ∀ i, Measurable fun z => w z i) (g : Cell) (s : FlagSlot) : Measurable fun z => lab g (w z) s := by
  rcases s with ⟨i,c⟩; fin_cases c
  · exact (hw _).add (measurable_const.mul (hw _))
  · exact hw _

/-- Site residuals, name equalities (both coefficients), and zero-padding
are all preserved. Nothing here discards any equation of the parent. -/
theorem lab_mem_full (g : Cell) (P : Code) {w : Profile} (hw : w ∈ full (flagRows P)) :
    lab g w ∈ full (flagRows (Code.shift g P)) := by
  have h := (mem_full_iff ..).1 hw
  apply (mem_full_iff ..).2
  rintro (⟨p,o⟩ | (⟨⟨i,j⟩,c⟩ | ⟨i,c⟩))
  · cases hp : P.live (g+p) with
    | false => simp [flagRows,hp]
    | true =>
      have H := h (.inl (g+p,o))
      simp only [flagRows,hp,if_true,pairing_siteRow] at H
      simp only [flagRows,Code.shift_live,hp,if_true,pairing_siteRow,Code.shift_pos,Prod.fst_sub,Code.shift_vel,
        lab_apply,labMap_k,labMap_a,Code.moveFlag]
      convert H using 2
      funext j; ring
  · cases hij : P.same (Code.moveFlag g i) (Code.moveFlag g j) with
    | false => simp [flagRows,hij]
    | true =>
      have H (d : Fin 2) : w (Code.moveFlag g i,d) = w (Code.moveFlag g j,d) := by
        simpa [flagRows,hij,sub_eq_zero] using h (.inr (.inl ((Code.moveFlag g i,Code.moveFlag g j),d)))
      fin_cases c <;> simp [flagRows,hij,H]
  · cases hi : P.live (g+i.1) with
    | true => simp [flagRows,hi]
    | false =>
      have H (d : Fin 2) : w (Code.moveFlag g i,d) = 0 := by
        simpa [flagRows,Code.moveFlag,hi] using h (.inr (.inr (Code.moveFlag g i,d)))
      fin_cases c <;> simp [flagRows,hi,H]

/-- Exact transport of the full parent, even before any rank bound. -/
theorem map_full_lab (g : Cell) (P : Code) :
    (full (flagRows P)).map (lab g).toLinearMap = full (flagRows (Code.shift g P)) := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩; exact lab_mem_full g P hw
  · intro w hw
    refine ⟨lab (-g) w, ?_, ?_⟩
    · change lab (-g) w ∈ full (flagRows P)
      simpa only [← Code.shift_add, neg_add_cancel, Code.shift_zero] using lab_mem_full (-g) _ hw
    · exact (lab g).apply_symm_apply w

end
end E101.Bundle
