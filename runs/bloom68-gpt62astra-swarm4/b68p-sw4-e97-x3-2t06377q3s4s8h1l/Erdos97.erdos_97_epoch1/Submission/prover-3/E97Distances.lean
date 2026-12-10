import Submission.E97ConfigDef

/-! # Common radii for the four neighbors at each state -/

namespace E97

noncomputable section

variable {J E : Type} [Fintype J] [Fintype E] [DecidableEq J] [DecidableEq E]

/-- A site is the reciprocal product of the generators indicated by its mask. -/
def statePoint (cfg : ConfigData J E) (F : J → Bool → ℂ) (i : E) : ℂ :=
  (∏ b ∈ cfg.sel i, F b.1 b.2)⁻¹

theorem state_ne_zero (cfg : ConfigData J E) (F : J → Bool → ℂ)
    (hF : ∀ a b, F a b ≠ 0) (i : E) : statePoint cfg F i ≠ 0 :=
  inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun b _ => hF b.1 b.2)

/-- Adding a whole pair uses the secondary circle; a single erasure uses the primary circle. -/
theorem distance_next (cfg : ConfigData J E) (F : J → Bool → ℂ)
    (hF : ∀ a b, F a b ≠ 0) (D R : ℝ) (hD : 0 < D) (hR : 0 < R)
    (hprim : ∀ a b, ‖1 - F a b‖ = D)
    (hsec : ∀ a, ‖1 - 1 / (F a true * F a false)‖ = R) (i : E) :
    ∃ r : ℝ, 0 < r ∧ ∀ k, dist (statePoint cfg F i) (statePoint cfg F (cfg.next i k)) = r := by
  classical
  refine ⟨‖statePoint cfg F i‖ * (if cfg.lev i = 0 then R else D),
    mul_pos (norm_pos_iff.mpr (state_ne_zero cfg F hF i)) (by split <;> assumption), ?_⟩
  intro k
  rcases cfg.moves i k with ⟨hl, j, hf, ht, he⟩ | ⟨hl, b, hb, he⟩
  · have hne : (j, true) ∉ insert (j, false) (cfg.sel i) := by simp [ht]
    have eqn : statePoint cfg F (cfg.next i k) = statePoint cfg F i *
        (1 / (F j true * F j false)) := by
      simp only [statePoint, he, Finset.prod_insert hne, Finset.prod_insert hf, mul_inv_rev, one_div]
      ring
    rw [if_pos hl, dist_eq_norm, eqn, ← mul_one_sub, norm_mul, hsec]
  · have hprod := Finset.mul_prod_erase (cfg.sel i) (fun d : J × Bool => F d.1 d.2) hb
    have eqn : statePoint cfg F (cfg.next i k) = statePoint cfg F i * F b.1 b.2 := by
      unfold statePoint
      rw [he, ← hprod, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (hF b.1 b.2), mul_one]
    rw [if_neg hl, dist_eq_norm, eqn, ← mul_one_sub, norm_mul, hprim]

end
end E97
