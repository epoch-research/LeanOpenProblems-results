import Submission.HullTables

/-! # Magnitude certificates for intermediate products -/
namespace Torus97

def smallIP (p : IP) (B : ℤ) : Prop := |p.x| + |p.y| ≤ B*scale
instance (p : IP) (B : ℤ) : Decidable (smallIP p B) := inferInstanceAs (Decidable (_ ≤ (_ : ℤ)))

lemma norm_le_small {p : IP} {B : ℤ} (h : smallIP p B) : ‖cvt p‖ ≤ (B:ℝ) := by
  have hp : (0:ℝ) < (scale:ℝ) := by unfold scale; positivity
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [cvt, abs_div, abs_of_pos hp, ← add_div]
  apply (div_le_iff₀ hp).mpr
  exact_mod_cast h

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ai_bound (r : Fin 3) : ‖cvt (ai r)‖ ≤ 3 :=
  norm_le_small (B:=3) ((by decide +kernel : ∀ r, smallIP (ai r) 3) r)

theorem ci_bound (r : Fin 3) : ‖cvt (ci r)‖ ≤ 10^9 := by
  exact (norm_le_small (B:=10^9) ((by decide +kernel : ∀ r, smallIP (ci r) (10^9)) r)).trans_eq (by norm_num)

theorem ui_bound (i : Fin 4) (j : Fin 8) : ‖cvt (ui i j)‖ ≤ 2 :=
  norm_le_small (B:=2) ((by decide +kernel : ∀ i j, smallIP (ui i j) 2) i j)

theorem factorI_bound (r : Fin 3) (i : Fin 4) (j : Fin 8) : ‖cvt (factorI r i j)‖ ≤ 2 :=
  norm_le_small (B:=2) ((by decide +kernel : ∀ r i j, smallIP (factorI r i j) 2) r i j)

theorem prefI_bound (r : Fin 3) (i : Fin 4) (j : Fin 8) : ‖cvt (prefI r i j)‖ ≤ 2 := by
  rw [← prefFast_ok r i j]
  exact norm_le_small (B:=2) ((by decide +kernel : ∀ r i j, smallIP (prefFast r i j) 2) r i j)

end Torus97
