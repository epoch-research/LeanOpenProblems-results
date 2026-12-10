import Submission.Glue
import Submission.OddBlock
import Submission.Project

/-!
# Iterated odd blocks

The quantity to decrease is the determinant on the zero-sum lattice, i.e.,
the full determinant divided by the common column sum. A lift applies one
odd block per old coordinate. The new column sum gains a factor `3/2`, but
the total determinant gains a factor of at most `9/8`.
-/

namespace DSS

open Matrix

private theorem iterateBlocks (k : ℕ) : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℚ} {s : ℚ}, ColSum B s → CutsCube B → 0 < s → 0 < B.det →
    2 ≤ Fintype.card ι → ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℚ),
      0 < n ∧ Slab D ∧ D.det ≠ 0 ∧ |D.det| ≤ (3/4 : ℚ) ^ k * (B.det / s) := by
  induction k with
  | zero =>
    intro ι _ _ B s hc hb hs hd hdim
    obtain ⟨n, D, hn, hD, heq⟩ := projectSlab hc hb hs hd hdim
    have hp : 0 < |D.det| := heq.symm ▸ div_pos hd hs
    exact ⟨n, D, hn, hD, abs_pos.mp hp, by simp [heq]⟩
  | succ k ih =>
    intro ι _ _ B s hc hb hs hd hdim
    obtain ⟨b, p, Q, hq, hblock, hpos, hpow⟩ := exists_block (Fintype.card ι)
    obtain ⟨B', hc', hb', heq⟩ := glue p hc hb hq hblock
    have hd' : 0 < B'.det := heq.symm ▸ mul_pos (pow_pos hpos _) hd
    have hdim' : 2 ≤ Fintype.card (ι × Fin b) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact hdim.trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt p.isLt))
    obtain ⟨n, D, hn, hD, hne, hbound⟩ := ih hc' hb' (mul_pos (by norm_num) hs) hd' hdim'
    have hratio : B'.det / (3 / 2 * s) ≤ 3 / 4 * (B.det / s) := calc
      _ = (Q.det ^ Fintype.card ι / (3 / 2)) * (B.det / s) := by rw [heq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (div_pos hd hs).le
    refine ⟨n, D, hn, hD, hne, hbound.trans ?_⟩
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)

/-- There are nonsingular rational slab lattices with arbitrarily small determinant. -/
theorem smallSlab (k : ℕ) : ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℚ),
    0 < n ∧ Slab D ∧ D.det ≠ 0 ∧ |D.det| ≤ (3/4 : ℚ) ^ k := by
  let B : Matrix (Fin 2) (Fin 2) ℚ := 1
  have hc : ColSum B 1 := by intro j; simp [B, one_apply]
  have hb : CutsCube B := by
    intro z _ h
    funext i
    have hi : |(z i : ℚ)| < 1 := by simpa [B] using h i
    have hi' : |z i| < (1 : ℤ) := by exact_mod_cast hi
    change z i = 0
    obtain ⟨_, _⟩ := abs_lt.mp hi'
    omega
  simpa [B] using iterateBlocks k hc hb (by norm_num) (by simp [B]) (by simp)

end DSS
