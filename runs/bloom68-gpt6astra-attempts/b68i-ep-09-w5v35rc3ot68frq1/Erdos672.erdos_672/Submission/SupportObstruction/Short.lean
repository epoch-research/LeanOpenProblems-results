import Submission.SupportObstruction
import Submission.SupportObstruction.ShortIndices

/-!
# No common prime-support anchor for progressions of length at least eleven

For every positive primitive arithmetic progression of length `k ≥ 11`,
there is no index `h` such that every prime divisor of the square kernel
of term `i` divides `Nat.dist i h`.

An endpoint anchor is excluded by the five-index obstruction. An internal
anchor has a neighbor on each side and at least four terms on one side,
so it is excluded by the internal-anchor obstruction.

There is no hypothesis on the product of the progression. This is only a
structural support obstruction, not a proof of the Erdős 672 conjecture:
deriving a common anchor from a hypothetical perfect-power product remains
an additional, unproved step.
-/

namespace Erdos672.SupportObstruction

/-- Arbitrary divisor coefficients cannot have a common anchor in a positive
primitive progression of length at least eleven. Squarefreeness of the
coefficients is not required. -/
theorem no_divisor_support_anchor_of_length_ge_eleven {n d k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d) (hk : 11 ≤ k) :
    ¬ ∃ h < k, ∀ i < k, ∃ a x : ℕ,
      a ∣ Nat.dist i h ∧ n + i * d = a * x ^ 2 := by
  rintro ⟨h, hh, hcoeff⟩
  let N : ℤ := (n + h * d : ℕ)
  have hpos (i : ℕ) : (0 : ℤ) < (n + i * d : ℕ) := by
    exact_mod_cast (show 0 < n + i * d by omega)
  have hN : 0 < N := hpos h
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcop : Int.gcd N (d : ℤ) = 1 := by
    simpa only [N, Int.gcd_natCast_natCast] using (apTerm_coprime hnd h).gcd_eq_one
  have hforward (r : ℕ) : N + (r : ℤ) * d = (n + (h + r) * d : ℕ) := by
    dsimp [N]
    ring
  have hbackward (r : ℕ) (hrh : r ≤ h) :
      N + (r : ℤ) * -(d : ℤ) = (n + (h - r) * d : ℕ) := by
    dsimp [N]
    push_cast [Nat.cast_sub hrh]
    ring
  have hforward_pos (r : ℕ) : 0 < N + (r : ℤ) * d := by
    rw [hforward r]
    exact hpos _
  have hbackward_pos (r : ℕ) (hrh : r ≤ h) : 0 < N + (r : ℤ) * -(d : ℤ) := by
    rw [hbackward r hrh]
    exact hpos _
  have hforward_coeff (r : ℕ) (hrk : h + r < k) :
      ∃ a x : ℕ, a ∣ r ∧ N + (r : ℤ) * d = (a : ℤ) * (x : ℤ) ^ 2 := by
    obtain ⟨a, x, ha, heq⟩ := hcoeff (h + r) hrk
    refine ⟨a, x, ?_, ?_⟩
    · have hdist : Nat.dist (h + r) h = r := by unfold Nat.dist; omega
      simpa only [hdist] using ha
    · rw [hforward r]
      exact_mod_cast heq
  have hbackward_coeff (r : ℕ) (hrh : r ≤ h) :
      ∃ a x : ℕ, a ∣ r ∧ N + (r : ℤ) * -(d : ℤ) = (a : ℤ) * (x : ℤ) ^ 2 := by
    obtain ⟨a, x, ha, heq⟩ := hcoeff (h - r) (by omega)
    refine ⟨a, x, ?_, ?_⟩
    · have hdist : Nat.dist (h - r) h = r := by unfold Nat.dist; omega
      simpa only [hdist] using ha
    · rw [hbackward r hrh]
      exact_mod_cast heq
  -- The two endpoints have ten available distances into the progression.
  by_cases hzero : h = 0
  · apply five_index_obstruction hN hdZ hcop
    · intro r _
      exact hforward_pos r
    · intro r hr
      exact hforward_coeff r (by have := shortSupportIndices_le_ten hr; omega)
  by_cases hend : h + 1 = k
  · apply five_index_obstruction hN (neg_ne_zero.mpr hdZ) (by simpa using hcop)
    · intro r hr
      exact hbackward_pos r (by have := shortSupportIndices_le_ten hr; omega)
    · intro r hr
      exact hbackward_coeff r (by have := shortSupportIndices_le_ten hr; omega)
  -- For an internal anchor, both immediate neighbors are squares.
  have hleft : 1 ≤ h := by omega
  have hnext : h + 1 < k := by omega
  obtain ⟨w, hw⟩ : ∃ w : ℤ, N - (d : ℤ) = w ^ 2 := by
    obtain ⟨a, x, ha, hx⟩ := hbackward_coeff 1 hleft
    have ha' : a = 1 := Nat.dvd_one.mp ha
    exact ⟨(x : ℤ), by simpa [ha', sub_eq_add_neg] using hx⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ, N + (d : ℤ) = x ^ 2 := by
    obtain ⟨a, x, ha, hx⟩ := hforward_coeff 1 hnext
    have ha' : a = 1 := Nat.dvd_one.mp ha
    exact ⟨(x : ℤ), by simpa [ha'] using hx⟩
  -- At least one side has the four distances needed by the internal lemma.
  by_cases hright : h + 4 < k
  · apply internal_anchor_obstruction hN hdZ hcop
      (by simpa [sub_eq_add_neg] using hbackward_pos 1 hleft)
      (by simpa using hforward_pos 4) hw hx
    intro r hr
    exact hforward_coeff r (by have := internalSupportIndices_le_four hr; omega)
  · have hl4 : 4 ≤ h := by omega
    apply internal_anchor_obstruction (D := -(d : ℤ)) hN (neg_ne_zero.mpr hdZ)
      (by simpa using hcop)
      (by simpa using hforward_pos 1)
      (by simpa using hbackward_pos 4 hl4)
      (by simpa using hx) (by simpa [sub_eq_add_neg] using hw)
    intro r hr
    exact hbackward_coeff r (le_trans (internalSupportIndices_le_four hr) hl4)

/-- No common prime-support anchor exists for any positive primitive AP of
length at least eleven. No square-product or perfect-power assumption is used. -/
theorem no_prime_support_anchor_of_length_ge_eleven {n d k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d) (hk : 11 ≤ k) :
    ¬ ∃ h < k, ∀ i < k, ∀ p : ℕ, p.Prime →
      p ∣ powerFreePart 2 (n + i * d) → p ∣ Nat.dist i h := by
  rintro ⟨h, hh, hsupp⟩
  apply no_divisor_support_anchor_of_length_ge_eleven hn hd hnd hk
  refine ⟨h, hh, ?_⟩
  intro i hi
  exact ⟨powerFreePart 2 (n + i * d), Nat.floorRoot 2 (n + i * d),
    powerFreePart_two_dvd_of_prime_support (by omega) (hsupp i hi),
    eq_powerFreePart_mul_floorRoot_pow 2 (n + i * d)⟩

end Erdos672.SupportObstruction
