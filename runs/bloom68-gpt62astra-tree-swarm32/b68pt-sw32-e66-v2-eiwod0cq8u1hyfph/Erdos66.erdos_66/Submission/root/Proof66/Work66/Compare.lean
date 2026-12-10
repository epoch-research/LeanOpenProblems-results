import Submission.Proof66.Work66.TargetClock

/-! Entropy bounds uniform on the cells that contribute to a single stage. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Scheduled
open Filter Real
open scoped Topology
variable {cost : ℕ → ℕ} {G : Grid cost} {L : Layout}

/-- The raw target budget in a stage: before compression the cardinality costs at most `2 T`. -/
theorem card_Ico_targets_le (h : Scheduled G L) :
    ∀ᶠ j in atTop,
      ((Finset.Ico (L.N j) (2*L.N (j+1))).card:ℝ) ≤ Real.exp (2 * L.T j) := by
  filter_upwards [h.log_max_target] with j hj
  apply le_trans _ ((Real.log_le_iff_le_exp (x:=(2:ℝ)*L.N (j+1)) (by positivity [L.M_pos (j+1+4)])).mp hj)
  rw [Nat.card_Ico]
  exact_mod_cast Nat.sub_le (2*L.N (j+1)) (L.N j)

/-- The archived prefix has asymptotically vanishing relative entropy. -/
theorem archive_entropy (h : Scheduled G L) :
    Tendsto (fun i ↦ log (L.D i : ℝ)/L.T i) atTop (𝓝 0) := by
  have hBg : Tendsto (fun i ↦ (G.B i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp G.B_tendsto
  apply squeeze_zero' (Eventually.of_forall fun i ↦ div_nonneg (L.T_nonneg (L.bot i)) (L.T_nonneg i))
    _ hBg.inv_tendsto_atTop
  filter_upwards [h.archive_bounds,G.bigK,eventually_ge_atTop 1] with i hi hk hi1
  have hT : 0 < L.T i := (by exact_mod_cast hi1 : (0:ℝ) < i).trans_le (L.index_le_T _)
  have hB : (0:ℝ)< G.B i := by exact_mod_cast G.B_pos i
  have hBk : (G.B i)^2 ≤ G.k i := calc
    (G.B i)^2 ≤ ((G.B i)+1)^2 := by gcongr <;> omega
    _ ≤ (G.B i+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ G.k i := hk
  have hB2 : (G.B i : ℝ) ≤ (G.k i:ℝ)/G.B i := (le_div_iff₀ hB).mpr (by simpa only [← pow_two, Nat.cast_pow] using (Nat.cast_le (α:=ℝ)).mpr hBk)
  have hh : log (L.D i : ℝ) ≤ L.T i / G.B i := hi.2.1.trans
    (div_le_div_of_nonneg_left hT.le hB (by linarith))
  rw [div_le_iff₀ hT]
  change log (L.D i : ℝ) ≤ (G.B i : ℝ)⁻¹ * L.T i
  simpa only [div_eq_inv_mul] using hh

end E66.Scheduled
