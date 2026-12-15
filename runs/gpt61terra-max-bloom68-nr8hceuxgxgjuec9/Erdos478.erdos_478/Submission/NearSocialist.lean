import Mathlib

/-!
# A parity lemma for near-socialist factorial fibres

This is a finite abstract consequence of the Wilson reflection law. It is not
an asymptotic support theorem, and no hypothesis asserts one. In a discrete-log
factorial word, `e` is the logarithm of `-1`, `r` is the index reflection, and
`odd` records index parity.
-/

namespace Erdos478NearSocialist

variable {I G : Type*} [AddCommGroup G]

/-- Opposite index parity and values differing by the involution `e` give
identical reflected values. The two parities are represented by a boolean. -/
theorem reflected_values_equal_of_opposite_parity
    (f : I → G) (r : I → I) (odd : I → Bool) (e : G)
    (he : e + e = 0)
    (hr : ∀ i, f (r i) = -f i + (if odd i then 0 else e))
    {i j : I} (hpar : odd i ≠ odd j) (hval : f j = f i + e) :
    f (r i) = f (r j) := by
  have hneg : -e = e := by
    calc
      -e = -e + (e + e) := by simp [he]
      _ = e := by abel
  rw [hr i, hr j, hval]
  cases hi : odd i <;> cases hj : odd j <;> simp_all <;> abel_nf at *
  all_goals simp_all

/-- If the reflected value is a singleton, the negation match must have the
same index parity. The index reflection is assumed involutive, not injectivity
of the entire word. -/
theorem negation_match_same_parity_of_singleton
    (f : I → G) (r : I → I) (odd : I → Bool) (e : G)
    (he : e + e = 0) (hinv : Function.Involutive r)
    (hr : ∀ i, f (r i) = -f i + (if odd i then 0 else e))
    {i j : I} (hval : f j = f i + e)
    (hsingle : ∀ k, f k = f (r i) → k = r i) : odd i = odd j := by
  by_contra hpar
  have heq : f (r i) = f (r j) :=
    reflected_values_equal_of_opposite_parity f r odd e he hr hpar hval
  have hri : r j = r i := hsingle (r j) heq.symm
  have hji : j = i := hinv.injective hri
  exact hpar (congrArg odd hji).symm

/-- A Wilson four-orbit whose multiplicities satisfy the sign-pair balance
cannot have exactly one multiplicity different from one. -/
def badCount4 (a b c d : ℕ) : ℕ :=
  (if a = 1 then 0 else 1) + (if b = 1 then 0 else 1) +
  (if c = 1 then 0 else 1) + (if d = 1 then 0 else 1)

theorem at_least_two_bad_in_balanced_four_orbit (a b c d : ℕ)
    (hsum : a + b = c + d) (hbad : a ≠ 1 ∨ b ≠ 1 ∨ c ≠ 1 ∨ d ≠ 1) :
    2 ≤ badCount4 a b c d := by
  unfold badCount4
  split_ifs <;> omega

/-- The quadratic two-term rigidity used for parallel length-two matchings. -/
theorem shifted_two_product_rigidity {F : Type*} [Field F] (x y : F)
    (h : x * (x + 1) = y * (y + 1)) :
    x = y ∨ x + y + 1 = 0 := by
  have hz : (x - y) * (x + y + 1) = 0 := by
    calc
      (x - y) * (x + y + 1) = x * (x + 1) - y * (y + 1) := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hz with hxy | hsum
  · exact Or.inl (sub_eq_zero.mp hxy)
  · exact Or.inr hsum

end Erdos478NearSocialist
