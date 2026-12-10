import Submission.TuranCone.Upper

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Iterate the ordinary full cone, adding one opposite pair at each stage. -/
namespace TuranCone
open SimpleGraph
variable {W : Type*}

/-- Vertex type after `j` pairs of pins. -/
def TowerV (W : Type*) : ℕ → Type _
  | 0 => W
  | j+1 => TowerV W j ⊕ Bool

instance towerFintype [Fintype W] : (j : ℕ) → Fintype (TowerV W j)
  | 0 => ‹Fintype W›
  | j+1 => letI : Fintype (TowerV W j) := towerFintype j; inferInstanceAs (Fintype (TowerV W j ⊕ Bool))

def towerSide (c : W → Bool) : (j : ℕ) → TowerV W j → Bool
  | 0 => c
  | j+1 => coneSide (towerSide c j)

/-- This is the full symmetric `j,j` cone: old edges remain and every pin is
adjacent to *all* opposite-side vertices, including opposite-side pins. -/
def tower (H : SimpleGraph W) (c : W → Bool) : (j : ℕ) → SimpleGraph (TowerV W j)
  | 0 => H
  | j+1 => cone (tower H c j) (towerSide c j)

theorem tower_proper {H : SimpleGraph W} {c : W → Bool} (hc : Proper H c) (j : ℕ) :
    Proper (tower H c j) (towerSide c j) := by
  induction j with | zero => exact hc | succ j ih => exact cone_proper _ _ ih

theorem tower_preconnected {H : SimpleGraph W} {c : W → Bool} (hH : H.Preconnected) (j : ℕ) :
    (tower H c j).Preconnected := by
  cases j with | zero => exact hH | succ j => exact (cone_connected ..).preconnected

/-- Integer iteration of `cone_isBigO`. -/
theorem tower_isBigO {H : SimpleGraph W} {c : W → Bool} (hc : Proper H c) (hH : H.Preconnected)
    {σ : ℝ} (hσ : 1 ≤ σ) (hu : Upper H σ) (j : ℕ) : Upper (tower H c j) (σ+j) := by
  induction j with
  | zero => rw [Nat.cast_zero, add_zero]; exact hu
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact cone_isBigO (tower_proper hc j) (tower_preconnected hH j) (by linarith [j.cast_nonneg (α := ℝ)]) ih

end TuranCone
