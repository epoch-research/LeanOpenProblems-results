import Submission.ABBAData

/-! # Squared radii and Hamming distance for affine digit pairs -/

namespace Erdos66.ABBA

private theorem digit_square {u v x y z w : ℤ} (hs : x + y = z + w)
    (hd : u * (x - y) = -(v * (z - w))) :
    2 * v ^ 2 * (x ^ 2 + y ^ 2 - z ^ 2 - w ^ 2) = (v ^ 2 - u ^ 2) * (x - y) ^ 2 := by
  linear_combination v ^ 2 * (x + y + z + w) * hs + (u * (x - y) - v * (z - w)) * hd

/-- Summing the digit square identities relates the four radii to the squared distance. -/
theorem radius_square_identity {B L u v : ℕ} {X Y Z W : Fin L → Fin B}
    (h : ∀ j, ((X j).val : ℤ) + (Y j).val = ((Z j).val : ℤ) + (W j).val ∧
      (u : ℤ) * (((X j).val : ℤ) - (Y j).val) = -((v : ℤ) * (((Z j).val : ℤ) - (W j).val))) :
    2 * (v : ℝ) ^ 2 * (radius X + radius Y - radius Z - radius W) =
      ((v : ℝ) ^ 2 - (u : ℝ) ^ 2) * ∑ j, (((X j).val : ℝ) - (Y j).val) ^ 2 := by
  simp only [radius, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact_mod_cast digit_square (h j).1 (h j).2

/-- Every unequal pair of integral digits contributes at least one to the squared distance. -/
theorem hammingDist_le_sum_sq {B L : ℕ} (X Y : Fin L → Fin B) :
    (hammingDist X Y : ℝ) ≤ ∑ j, (((X j).val : ℝ) - (Y j).val) ^ 2 := by
  rw [hammingDist, ← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hj
  · have hne : ((X j).val : ℤ) - (Y j).val ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (mt Fin.val_inj.mp hj))
    exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hne)
  · exact sq_nonneg _

/-- Affine digit pairs in a common shell have small Hamming distance. The division in the
conclusion is natural-number division. Only `v ≤ K` is needed for the `X,Y` side. -/
theorem shell_hamming_le {B L K u v : ℕ} {X Y Z W : Fin L → Fin B} {μ : ℝ}
    (hB : 0 < B) (hvK : v ≤ K) (huv : u ≠ v)
    (h : ∀ j, ((X j).val : ℤ) + (Y j).val = ((Z j).val : ℤ) + (W j).val ∧
      (u : ℤ) * (((X j).val : ℤ) - (Y j).val) = -((v : ℤ) * (((Z j).val : ℤ) - (W j).val)))
    (hX : |radius X - μ| ≤ (L : ℝ) / B) (hY : |radius Y - μ| ≤ (L : ℝ) / B)
    (hZ : |radius Z - μ| ≤ (L : ℝ) / B) (hW : |radius W - μ| ≤ (L : ℝ) / B) :
    hammingDist X Y ≤ 8 * K ^ 2 * L / B := by
  let Δ := radius X + radius Y - radius Z - radius W
  let D := ∑ j, (((X j).val : ℝ) - (Y j).val) ^ 2
  have hid : 2 * (v : ℝ) ^ 2 * Δ = ((v : ℝ) ^ 2 - (u : ℝ) ^ 2) * D := radius_square_identity h
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hne : (v : ℤ) ^ 2 ≠ (u : ℤ) ^ 2 := by
    exact_mod_cast (Nat.pow_left_injective (n := 2) (by decide)).ne huv.symm
  have hgap : 1 ≤ |(v : ℝ) ^ 2 - (u : ℝ) ^ 2| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have hΔ : |Δ| ≤ 4 * ((L : ℝ) / B) := by
    dsimp only [Δ]
    rw [abs_le] at hX hY hZ hW ⊢
    exact ⟨by linarith only [hX.1, hY.1, hZ.2, hW.2], by linarith only [hX.2, hY.2, hZ.1, hW.1]⟩
  have hdist : (hammingDist X Y : ℝ) ≤ 8 * (K : ℝ) ^ 2 * L / B := calc
    (hammingDist X Y : ℝ) ≤ D := hammingDist_le_sum_sq X Y
    _ ≤ |(v : ℝ) ^ 2 - (u : ℝ) ^ 2| * D := le_mul_of_one_le_left hD hgap
    _ = |((v : ℝ) ^ 2 - (u : ℝ) ^ 2) * D| := by rw [abs_mul, abs_of_nonneg hD]
    _ = 2 * (v : ℝ) ^ 2 * |Δ| := by
      rw [← hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (v : ℝ) ^ 2)]
    _ ≤ 2 * (K : ℝ) ^ 2 * (4 * ((L : ℝ) / B)) := by gcongr
    _ = _ := by ring
  apply (Nat.le_div_iff_mul_le hB).2
  exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hB)).1 hdist

end Erdos66.ABBA
