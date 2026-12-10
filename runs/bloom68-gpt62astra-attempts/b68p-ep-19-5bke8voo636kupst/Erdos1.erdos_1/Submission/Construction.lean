import Submission.Iteration
import Submission.GoodRect
import Submission.Primitive
import Submission.ApproxSep
import Submission.ApproxSize
import Submission.Binary

/-!
# Sum-distinct sets with arbitrarily small normalized maximum

The odd-cycle iteration (`small_good`) gives a rational lattice in a
sum-zero hyperplane with small maximal minors, but no nonzero lattice vector
in the open unit cube (`good_rect`). To transfer this to subset sums, dilate
the lattice by approximately `2^k`. A fixed integral perturbation on clearing
denominators makes the resulting integer columns primitive; they generate
the whole integral kernel of their cofactor normal. A fixed additive offset
in the dilation suffices to keep that kernel disjoint from the open cube of
radius `2^k`, except at zero. Finally, using `k` binary digits for each
coordinate of a relation translates this exclusion into distinctness of all
subset sums.
-/

namespace E1

open Matrix Filter

/-- Counterexamples at any positive proposed value of the absolute constant. -/
theorem exists_bad {C : ℝ} (hC : 0 < C) :
    ∃ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) ∧
      N ≠ 0 ∧ (N : ℝ) ≤ C * 2^A.card := by
  obtain ⟨d, Q, s, hg, hr⟩ := small_good hC
  obtain ⟨T, hn, hsep, L, hL⟩ := good_rect hg
  have hq : 0 < T.den := Nat.pos_of_ne_zero T.den_ne_zero
  have hA (i j) : (T.num i j : ℚ) = (T.den : ℚ) * T i j := by
    rw [mul_comm]
    exact (div_eq_iff (Nat.cast_ne_zero.mpr T.den_ne_zero)).mp (T.num_div_den i j)
  obtain ⟨F, hF⟩ := exists_primitive_perturb T.num
  obtain ⟨H, hshort⟩ := approx_sep T hsep L hL T.num F T.den hq hA hF
  have hnormal (i : Fin (d+1)) : |(normal (R := ℚ) T i : ℝ)| < C := by
    rw [hn i, abs_of_pos]
    · exact hr
    · exact_mod_cast div_pos hg.dpos hg.spos
  have hs := approx_size T T.num F T.den H hq hA hnormal
  obtain ⟨k, hk, ha⟩ := ((eventually_gt_atTop (0 : ℕ)).and hs).exists
  exact binary_bad hk _ (hshort k) hC ha

end E1
