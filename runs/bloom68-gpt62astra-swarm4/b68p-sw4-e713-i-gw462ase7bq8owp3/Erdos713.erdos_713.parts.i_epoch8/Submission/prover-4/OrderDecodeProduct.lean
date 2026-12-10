import Submission.OrderDecodeRows

/-! # Decoding products from the column permutations

At the basepoint `x`, decode `a i * a j` by the row with index
`(c x)⁻¹ (c (a j x) i)`. For every fixed `x,j` this index is *exactly*
a permutation of `i`. A disagreement between either column completion and
the corresponding row costs at most one hole in the error count.
-/

namespace Cap713.OrderDecode
open Finset Equiv
open scoped Classical
noncomputable section
variable {w : ℕ}

private theorem bit_cover6 {q p₁ p₂ p₃ p₄ p₅ p₆ : Prop}
    (h : ¬p₁ → ¬p₂ → ¬p₃ → ¬p₄ → ¬p₅ → ¬p₆ → ¬q) :
    bit q ≤ bit p₁ + bit p₂ + bit p₃ + bit p₄ + bit p₅ + bit p₆ := by
  have hi : q → p₁ ∨ p₂ ∨ p₃ ∨ p₄ ∨ p₅ ∨ p₆ := by tauto
  linarith only [bit_mono hi, bit_or p₁ (p₂ ∨ p₃ ∨ p₄ ∨ p₅ ∨ p₆),
    bit_or p₂ (p₃ ∨ p₄ ∨ p₅ ∨ p₆), bit_or p₃ (p₄ ∨ p₅ ∨ p₆),
    bit_or p₄ (p₅ ∨ p₆), bit_or p₅ p₆]

/-- Sample a uniform point and then move it by an independently chosen row. -/
theorem mean_scan (hw : 0 < w) (a : Fin w → P w) (f : Fin w → ℚ) :
    (𝕄 x, 𝕄 j, f (a j x)) = mean f := by
  rw [mean_comm]
  simp only [mean_perm, mean_const hw]

/-- A single basepoint works on average over products. For each second row
`j` the map from the first row to the decoded row is a permutation. -/
theorem decode_products (hw : 0 < w) (R : Rows w) : ∃ k : Fin w → P w,
    (𝕄 i, 𝕄 j, hd (R.a i * R.a j) (R.a (k j i))) ≤ 12*β := by
  let a := R.a
  let c := R.c
  let H (i x : Fin w) := bit (a i x ≠ c x i)
  let C (i s x : Fin w) := bit (a i (a s x) ≠ a s (a i x))
  let holes (x : Fin w) := 𝕄 i, H i x
  let crosses (x : Fin w) := 𝕄 i, 𝕄 s, C i s x
  have hh : mean holes ≤ β := by
    change (𝕄 x, 𝕄 i, H i x) ≤ β
    rw [mean_comm]; exact R.holes
  have hc : mean crosses ≤ 3*β := by
    change (𝕄 x, 𝕄 i, 𝕄 s, C i s x) ≤ 3*β
    rw [mean_comm]
    calc
      _ = 𝕄 i, 𝕄 s, 𝕄 x, C i s x := by
        apply mean_congr; intro i; exact mean_comm (fun x s => C i s x)
      _ ≤ _ := R.comm
  let k (x j : Fin w) := (c x)⁻¹ * c (a j x)
  have dec (x j i : Fin w) : c x (k x j i) = c (a j x) i := by
    simp only [k, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply]
  let cost (x j i : Fin w) := hd (a i * a j) (a (k x j i))
  -- Commute the probing row `s` past the two factors, compare at the
  -- basepoint, and commute it back past the decoded row.
  have point (x j i s : Fin w) : bit ((a i * a j) (c x s) ≠ a (k x j i) (c x s)) ≤
      H s x + C j s x + C i s (a j x) + H i (a j x) + H (k x j i) x + C (k x j i) s x := by
    apply bit_cover6
    simp only [ne_eq, not_not, Perm.mul_apply]
    intro hs hjs his hi hk hks
    rw [← hs, hjs, his, hi, ← dec, ← hk, hks]
  have line (x j i : Fin w) : cost x j i ≤
      holes x + (𝕄 s, C j s x) + (𝕄 s, C i s (a j x)) + H i (a j x) +
      H (k x j i) x + (𝕄 s, C (k x j i) s x) := by
    have e := mean_mono (point x j i)
    rw [mean_perm (c x) (fun y => bit ((a i * a j) y ≠ a (k x j i) y))] at e
    simp only [mean_add, mean_const hw] at e
    exact e
  have col (x j : Fin w) : (𝕄 i, cost x j i) ≤
      holes x + (𝕄 s, C j s x) + crosses (a j x) + holes (a j x) + holes x + crosses x := by
    have e := mean_mono (line x j)
    simp only [mean_add, mean_const hw] at e
    rw [mean_perm (k x j) (fun t => H t x), mean_perm (k x j) (fun t => 𝕄 s, C t s x)] at e
    exact e
  have total : (𝕄 x, 𝕄 j, 𝕄 i, cost x j i) ≤ 12*β := by
    have e := mean_mono (fun x => mean_mono (col x))
    simp only [mean_add, mean_const hw, mean_scan hw] at e
    change _ ≤ mean holes + mean crosses + mean crosses + mean holes + mean holes + mean crosses at e
    linarith only [e, hh, hc]
  obtain ⟨x, hx⟩ := exists_le_mean hw (fun x => 𝕄 j, 𝕄 i, cost x j i)
  refine ⟨k x, ?_⟩
  rw [mean_comm]
  exact hx.trans total

end
end Cap713.OrderDecode
