import Submission.EpisodeStep
import Submission.EpisodeGroup

/-!
# A family of weakly dissociated labels

Starting at the one-node episode `step base`, each iteration decreases the failure
ratio. The group cardinality bound turns an upper bound for this ratio into an upper
bound for the group order relative to the number of bit strings.
-/

namespace E1Walk

private theorem exists_episode (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (E : Episode ι), 0 < Fintype.card ι ∧
      ((k : ℝ) + 4) * ((E.u : ℝ) / E.H) ≤ 2 := by
  induction k with
  | zero =>
    refine ⟨Option (Sum Empty Empty), inferInstance, step base, Fintype.card_pos, ?_⟩
    norm_num
  | succ k ih =>
    obtain ⟨ι, inst, E, _, hk⟩ := ih
    refine ⟨Option (Sum ι ι), inferInstance, step E, Fintype.card_pos, ?_⟩
    rw [Nat.cast_succ, step_ratio]
    let r := (E.u : ℝ) / E.H
    change ((k : ℝ) + 4) * r ≤ 2 at hk
    change ((k : ℝ) + 1 + 4) * (r - r ^ 2 / 2) ≤ 2
    have hH : 0 < (E.H : ℝ) := by exact_mod_cast E.posH
    have hr : r ≤ 1 := (div_le_one hH).mpr (by exact_mod_cast E.u_le_H)
    -- Multiply the previous bound by the nonnegative step factor.
    have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ 1 - r / 2 by linarith only [hr])
    nlinarith only [h, sq_nonneg r]

/-- There are labels in a finite abelian group of order at most `2 * 2^(d+1) / (k+4)`
with no nonzero balanced ternary relation. -/
theorem exists_weak (k : ℕ) :
    ∃ (d : ℕ) (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Fin (d + 1) → G),
      (k + 4) * Fintype.card G ≤ 2 * 2 ^ (d + 1) ∧
      ∀ z : Fin (d + 1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 →
        (∑ i, z i • a i) = 0 → z = 0 := by
  classical
  obtain ⟨ι, inst, E, hpos, hk⟩ := exists_episode k
  obtain ⟨G, gG, fG, a, hsound, hcard⟩ := E.exists_group
  let d := Fintype.card ι - 1
  have hd : Fintype.card ι = d + 1 := by dsimp only [d]; omega
  let e := Fintype.equivFinOfCardEq hd
  refine ⟨d, G, gG, fG, a ∘ e.symm, ?_, ?_⟩
  · have hH : 0 < (E.H : ℝ) := by exact_mod_cast E.posH
    rw [← mul_div_assoc, div_le_iff₀ hH] at hk
    have hu : (k + 4) * E.u ≤ 2 * E.H := by exact_mod_cast hk
    rw [← hd]
    apply (Nat.mul_le_mul_right_iff E.posH).mp
    calc
      (k + 4) * Fintype.card G * E.H = (k + 4) * (Fintype.card G * E.H) := Nat.mul_assoc _ _ _
      _ ≤ (k + 4) * (2 ^ Fintype.card ι * E.u) := Nat.mul_le_mul_left _ hcard
      _ = 2 ^ Fintype.card ι * ((k + 4) * E.u) := by ac_rfl
      _ ≤ 2 ^ Fintype.card ι * (2 * E.H) := Nat.mul_le_mul_left _ hu
      _ = 2 * 2 ^ Fintype.card ι * E.H := by ac_rfl
  · intro z hz hs hg
    have hg' := (e.sum_comp (fun j => z j • (a ∘ e.symm) j)).trans hg
    have hzero := hsound (z ∘ e) (fun i => hz (e i)) ((e.sum_comp z).trans hs) (by simpa using hg')
    funext j
    simpa using congrFun hzero (e.symm j)

end E1Walk

#print axioms E1Walk.exists_weak
