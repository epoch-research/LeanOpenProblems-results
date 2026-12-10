import Submission.ApproxRoot

/-! Transfer rational bounds for a quadratic system to real bounds without recomputing any
finite tables over the reals. -/
set_option maxHeartbeats 1000000
namespace E97Cast
open Matrix ApproxRoot
variable {I : Type*} [Fintype I] [DecidableEq I]

def cm (A : Matrix I I ℚ) : Matrix I I ℝ := fun i j ↦ A i j
def cv (c : I → ℚ) : I → ℝ := fun i ↦ c i

theorem ratRoot (A B K J : Matrix I I ℚ) (c F : I → ℚ) (ε κ η α β : ℚ)
    (hε : 0 < ε) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∀ i, ∑ j, |A i j| ≤ α) (hB : ∀ i, ∑ j, |B i j| ≤ β)
    (hK : ∀ i, ∑ j, |K i j| ≤ κ)
    (hE : ∀ i, ∑ j, |(1 - K * J) i j| ≤ η)
    (hr : ∀ i, |(K *ᵥ F) i| ≤ ε / 2)
    (hF : ∀ i, F i = residual A B c i)
    (hJ : ∀ i j, J i j = jac A B c i j)
    (hsmall : η + 2 * κ * ε * (α^2 + 3*β^2) ≤ 1/2) :
    ∃ t : I → ℝ, (∀ i, |t i - cv c i| ≤ (ε:ℝ)) ∧ ∀ i,
        (((cm A) *ᵥ t) i)^2 + 3*(((cm B) *ᵥ t) i)^2 = 4 := by
  have mv (M : Matrix I I ℚ) (v : I → ℚ) (i : I) :
      (cm M *ᵥ cv v) i = ((M *ᵥ v) i : ℚ) := by
    simp [Matrix.mulVec, dotProduct, cm, cv]
  have jc : jac (cm A) (cm B) (cv c) = cm J := by
    ext i j
    simp only [cm, hJ, jac, mv]
    push_cast
    rfl
  have fc : residual (cm A) (cm B) (cv c) = cv F := by
    ext i
    simp only [hF, ApproxRoot.residual, mv, cv]
    push_cast
    rfl
  have ec (i j : I) : (1 - cm K * cm J) i j = ((1 - K * J) i j : ℚ) := by
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, cm]
    split_ifs <;> push_cast <;> rfl
  refine ApproxRoot.square_root (cm A) (cm B) (cm K) (cv c) ε κ η α β
    (by exact_mod_cast hε) (by exact_mod_cast hκ) (by exact_mod_cast hη)
    (by exact_mod_cast hα) (by exact_mod_cast hβ) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; unfold cm; exact_mod_cast hA i
  · intro i; unfold cm; exact_mod_cast hB i
  · intro i; unfold cm; exact_mod_cast hK i
  · intro i; simp only [jc, ec]; exact_mod_cast hE i
  · intro i; rw [fc, mv]; exact_mod_cast hr i
  · have hs := (Rat.cast_le (K := ℝ)).2 hsmall
    push_cast at hs
    exact hs
end E97Cast
