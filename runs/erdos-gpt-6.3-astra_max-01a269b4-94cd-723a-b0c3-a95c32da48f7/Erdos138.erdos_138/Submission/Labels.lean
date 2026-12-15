import Submission.Grid
import Submission.Torus

/-!
# Labels for the recoloring

The first part is a box of the coarse grid. The last three integers, at much higher
precision, are obtained using the map of `Submission.Torus` after winding `L` times.
-/

namespace E138
open Real Finset
noncomputable section

abbrev Label (D : ℕ) := (Fin D → ℤ) × (Fin 3 → ℤ)

variable {D k : ℕ}

def phase (L : ℕ) : ℝ := 2 * π * L

theorem phase_one {L : ℕ} (hL : 0 < L) : 1 ≤ phase L := by
  unfold phase
  exact (show (1 : ℝ) ≤ 2 * π by linarith [pi_gt_three]).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hL))

def label (M b L : ℕ) (d x : Fin D → ℝ) : Label D :=
  (box M x, fun j => ⌊(b : ℝ)^3 * torusMap d (fun i => phase L * x i) j⌋)

def labels (M b L k : ℕ) (d x y : Fin D → ℝ) : Fin k → Label D :=
  fun t => label M b L d (fun i => x i + (t.val : ℝ) * y i)

/-- Same coarse box, with every fine coordinate within `r` units. -/
def Close (r : ℕ) (u v : Label D) : Prop :=
  u.1 = v.1 ∧ ∀ j, |u.2 j - v.2 j| ≤ (r : ℤ)

theorem Close.refl (r : ℕ) (u : Label D) : Close r u u := by simp [Close]

theorem Close.symm {r : ℕ} {u v : Label D} (h : Close r u v) : Close r v u :=
  ⟨h.1.symm, fun j => by rw [abs_sub_comm]; exact h.2 j⟩

theorem Close.trans {r s : ℕ} {u v w : Label D} (h : Close r u v) (h' : Close s v w) :
    Close (r+s) u w := by
  refine ⟨h.1.trans h'.1, fun j => ?_⟩
  rw [Nat.cast_add]
  exact (abs_sub_le _ (v.2 j) _).trans (add_le_add (h.2 j) (h'.2 j))

theorem Close.mono {r s : ℕ} {u v : Label D} (h : Close r u v) (hrs : r ≤ s) : Close s u v :=
  ⟨h.1, fun j => (h.2 j).trans (by exact_mod_cast hrs)⟩

/-- At most two points of a path can be close to any one label. -/
def Spread (P : Fin k → Label D) : Prop :=
  ∀ (z : Label D) (s : Finset (Fin k)), (∀ i ∈ s, Close 8 (P i) z) → #s ≤ 2

end
end E138
