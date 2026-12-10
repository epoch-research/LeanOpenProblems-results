import Submission.LatticeDefs

namespace Erdos1.Construction

open Matrix

/-- For a chain starting at a nonnegative head, successive signs alternate
weakly. A zero head forces the whole chain to vanish. If the head is at most
one, the integer tail sums to either zero or minus one. -/
private theorem chain_profile {n : ℕ} (v : Fin (n + 1) → ℚ)
    (hint : ∀ j : Fin n, ∃ z : ℤ, v j.succ = (z : ℚ))
    (hedge : ∀ j : Fin n, |v j.succ + (1 / 2) * v j.castSucc| < 1)
    (hhead : 0 ≤ v 0) :
    0 ≤ (-1 : ℚ) ^ n * v (Fin.last n) ∧
    (v 0 = 0 → v = 0) ∧
    (v 0 ≤ 1 → (∑ j, v j) = v 0 ∨ (∑ j, v j) = v 0 - 1) := by
  induction n with
  | zero =>
    refine ⟨by simpa using hhead, ?_, fun _ => Or.inl (Fin.sum_univ_one v)⟩
    intro h0
    funext i
    fin_cases i
    exact h0
  | succ n ih =>
    -- Peel off the head and negate the tail so its head is nonnegative again.
    let w : Fin (n + 1) → ℚ := fun j => -v j.succ
    obtain ⟨z, hz⟩ := hint 0
    have hwz : w 0 = -(z : ℚ) := congrArg Neg.neg hz
    have hb := abs_lt.mp (hedge 0)
    rw [Fin.castSucc_zero, hz] at hb
    have hzlt : (z : ℚ) < 1 := by linarith [hb.2]
    have hzlt' : z < 1 := by exact_mod_cast hzlt
    have hwhead : 0 ≤ w 0 := by
      rw [hwz, neg_nonneg, Int.cast_nonpos]
      omega
    have hwint (j : Fin n) : ∃ a : ℤ, w j.succ = (a : ℚ) := by
      obtain ⟨a, ha⟩ := hint j.succ
      exact ⟨-a, by simp [w, ha]⟩
    have hwedge (j : Fin n) : |w j.succ + (1 / 2) * w j.castSucc| < 1 := by
      simpa only [w, Fin.castSucc_succ, mul_neg, ← neg_add, abs_neg] using hedge j.succ
    obtain ⟨hlast, hzero, hsum⟩ := ih w hwint hwedge hwhead
    have hsum_tail : (∑ j, v j) = v 0 - ∑ j, w j := by
      rw [Fin.sum_univ_succ v]
      simp [w]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [pow_succ, mul_assoc, neg_one_mul, w, Fin.succ_last] using hlast
    · intro h0
      have hb' : (-1 : ℚ) < z := by linarith [hb.1]
      have hb'' : (-1 : ℤ) < z := by exact_mod_cast hb'
      have hz0 : z = 0 := by omega
      have hwzero := hzero (by simp [hwz, hz0])
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      simpa [w] using congrFun hwzero j
    · intro hsmall
      have hb' : (-2 : ℚ) < z := by linarith [hb.1]
      have hb'' : (-2 : ℤ) < z := by exact_mod_cast hb'
      have hz_cases : z = 0 ∨ z = -1 := by omega
      rcases hz_cases with hz0 | hz1
      · have hwzero := hzero (by simp [hwz, hz0])
        left
        simp [hsum_tail, hwzero]
      · have hw1 : w 0 = 1 := by simp [hwz, hz1]
        rcases hsum hw1.le with hs | hs
        · right
          rw [hsum_tail, hs, hw1]
        · left
          rw [hsum_tail, hs, hw1, sub_self, sub_zero]

private theorem cyc_cube_of_nonneg (r : ℕ) (v : Fin (2*r+1) → ℚ)
    (hint : ∀ j : Fin (2*r), ∃ z : ℤ, v j.succ = (z : ℚ))
    (h : ∀ i, |(cyc (2*r+1) *ᵥ v) i| < 1) (hhead : 0 ≤ v 0) :
    |∑ j, v j| < 1 ∧ ((∑ j, v j) = 0 → v = 0) := by
  -- Read the row at the rotation of `i`, so `i` itself is its predecessor.
  have hrot (i : Fin (2*r+1)) : |v (finRotate _ i) + (1 / 2) * v i| < 1 := by
    simpa only [cyc, add_mulVec, one_mulVec, smul_mulVec, permMatrix_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply] using h (finRotate _ i)
  have hedge (j : Fin (2*r)) : |v j.succ + (1 / 2) * v j.castSucc| < 1 := by
    have hj : finRotate _ j.castSucc = j.succ := finRotate_of_lt j.isLt
    simpa only [hj] using hrot j.castSucc
  obtain ⟨hlast, hzero, hsum⟩ := chain_profile v hint hedge hhead
  -- There are an even number of steps from the head to the last entry.
  -- Thus the closing edge bounds the head, including when `r = 0`.
  have hl : 0 ≤ v (Fin.last (2*r)) := by simpa [pow_mul] using hlast
  have hclose := (abs_lt.mp (hrot (Fin.last (2*r)))).2
  rw [finRotate_last] at hclose
  have hlt : v 0 < 1 := by linarith
  by_cases h0 : v 0 = 0
  · simp [hzero h0]
  · have hp : 0 < v 0 := lt_of_le_of_ne hhead (Ne.symm h0)
    rcases hsum hlt.le with hs | hs <;> rw [hs, abs_lt] <;>
      exact ⟨⟨by linarith, by linarith⟩, fun he => False.elim (by linarith)⟩

/-- The odd cyclic block on a vector integral away from its head bounds the
coordinate sum strictly inside the unit interval; a zero sum forces zero. -/
theorem cyc_cube (r : ℕ) (v : Fin (2*r+1) → ℚ)
    (hint : ∀ j : Fin (2*r), ∃ z : ℤ, v j.succ = (z : ℚ))
    (h : ∀ i, |(cyc (2*r+1) *ᵥ v) i| < 1) :
    |∑ j, v j| < 1 ∧ ((∑ j, v j) = 0 → v = 0) := by
  rcases le_total 0 (v 0) with hp | hn
  · exact cyc_cube_of_nonneg r v hint h hp
  · have hint' (j : Fin (2*r)) : ∃ z : ℤ, (-v) j.succ = (z : ℚ) := by
      obtain ⟨z, hz⟩ := hint j
      exact ⟨-z, by simp [hz]⟩
    have h' (i : Fin (2*r+1)) : |(cyc (2*r+1) *ᵥ (-v)) i| < 1 := by
      simpa only [mulVec_neg, Pi.neg_apply, abs_neg] using h i
    obtain ⟨hs, hz⟩ := cyc_cube_of_nonneg r (-v) hint' h' (by simpa using hn)
    refine ⟨by simpa using hs, fun he => ?_⟩
    simpa using hz (by simp [he])

end Erdos1.Construction
