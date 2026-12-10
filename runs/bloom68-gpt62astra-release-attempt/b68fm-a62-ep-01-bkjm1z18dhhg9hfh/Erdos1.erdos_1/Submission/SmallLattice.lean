import Submission.HaarDet
import Submission.HaarHeight
import Submission.HaarDensity
import Submission.Amplify

/-! # Slab-free lattices of arbitrarily small normalized determinant -/

namespace HaarCube

open Matrix

/-- Combine the positive density of active leaves with the exact determinant identity. -/
private theorem haar_blocks (d : ℕ) : ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
    M.det ≠ 0 ∧ (M.det.natAbs : ℝ) ≤ (47/48 : ℝ) * 2 ^ n ∧
    ∀ v : Fin n → ℤ, (∀ i, |(M *ᵥ v) i| ≤ 1) → M *ᵥ v ≠ 0 →
      (d : ℤ) ≤ |∑ i, (M *ᵥ v) i| := by
  obtain ⟨b, hb⟩ := active_density d
  let k := Fintype.card (Ix b)
  let a := (active b d).card
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨root b⟩
  have ha : a ≤ k := Finset.card_le_univ _
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have har : (a : ℝ) ≤ k := by exact_mod_cast ha
  change (k : ℝ) ≤ 24 * a at hb
  have hden : (0 : ℝ) < 2 * k := by positivity
  have hfrac : (1/48 : ℝ) ≤ a / (2 * (k : ℝ)) := by
    apply (le_div_iff₀ hden).2
    linarith only [hb]
  have hpos : (a : ℝ) / (2 * k) < 1 := by
    apply (div_lt_iff₀ hden).2
    linarith only [har, hkr]
  have hval := block_det b d
  change _ = 1 - (a : ℝ) / (2 * k) at hval
  apply fin_block (blockMat b d) d _ _ (block_height b d)
  · intro hzero
    rw [hzero] at hval
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_div] at hval
    linarith only [hpos, hval]
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ Fintype.card (Ix b ⊕ Ix b))).1
    rw [hval]
    linarith only [hfrac]

/-- The raw lattice has no nonzero ternary point of height at most one,
yet its determinant divided by `2 ^ n` can be arbitrarily small. -/
theorem small_lattice (ε : ℝ) (hε : 0 < ε) : ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
    M.det ≠ 0 ∧ (M.det.natAbs : ℝ) ≤ ε * 2 ^ n ∧ SlabFree M :=
  amplify_blocks haar_blocks ε hε

end HaarCube
