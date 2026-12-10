import Submission.D713FramePairs

/-! Cap a near-extremal square-free sequence without changing its order or
losing a positive proportion of covered independent pairs. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Frame
open Finset SimpleGraph Filter BookBounds
open scoped Classical Topology
noncomputable section

theorem regularize {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (Q : (i : ℕ) → SimpleGraph (Fin (n i))) (sf : ∀ i, SquareFree (Q i))
    (hs : Tendsto (fun i ↦ score (Q i)) atTop (𝓝 (1/2:ℝ))) :
    ∃ H : (i : ℕ) → SimpleGraph (Fin (n i)), (∀ i, H i ≤ Q i) ∧
      (∀ i x, (nbr (H i) x).card ≤ order (n i)) ∧
      Tendsto (fun i ↦ ((bad (H i)).card:ℝ)/(n i:ℝ)^2) atTop (𝓝 0) := by
  have pos := hn.eventually (eventually_gt_atTop 0)
  have vr {G : (i : ℕ) → SimpleGraph (Fin (n i))} (sqf : ∀ i, SquareFree (G i))
      (h : Tendsto (fun i ↦ score (G i)) atTop (𝓝 (1/2:ℝ))) :
      Tendsto (fun i ↦ ((bad (G i)).card + variance (G i))/(n i:ℝ)^2) atTop (𝓝 0) := by
    have lim := ((h.const_mul 4).const_sub 2).add ((h.const_mul 4).div_atTop (radius_top.comp hn))
    norm_num at lim
    apply squeeze_zero' _ _ lim
    · exact Eventually.of_forall fun i ↦ by dsimp [variance]; positivity
    · filter_upwards [pos] with i hi using budget_normal hi (sqf i)
  have hV : Tendsto (fun i ↦ variance (Q i)/(n i:ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun i ↦ by dsimp [variance]; positivity) _ (vr sf hs)
    intro i; exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (sq_nonneg _)
  choose H hle hD loss using fun i ↦ trim (Q i) (radius_le_order (n i))
  have hScore : Tendsto (fun i ↦ score (H i)) atTop (𝓝 (1/2:ℝ)) := by
    have low := hs.sub hV.sqrt
    rw [Real.sqrt_zero,sub_zero] at low
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low hs
    · filter_upwards [pos] with i hi
      have hr := radius_pos hi
      have hp : 0 < (n i:ℝ) := by positivity
      change score (Q i) - _ ≤ score (H i)
      rw [sub_le_comm]; apply Real.le_sqrt_of_sq_le
      rw [score_fin,score_fin,← sub_div,div_pow,mul_pow,radius_sq]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right (loss i) (sq_nonneg (n i:ℝ))]
    · exact Eventually.of_forall fun i ↦ by
        simp only [score_fin]; apply div_le_div_of_nonneg_right _ (by unfold BookBounds.radius; positivity)
        exact_mod_cast card_le_card (edgeFinset_mono (hle i))
  have sfH (i) : SquareFree (H i) := fun _ _ _ _ ne a b c d ↦ sf i ne (hle i a) (hle i b) (hle i c) (hle i d)
  refine ⟨H,hle,hD,squeeze_zero (fun _ ↦ by positivity) ?_ (vr sfH hScore)⟩
  intro i; exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by unfold variance; positivity)) (sq_nonneg _)

end
end D713.Frame
