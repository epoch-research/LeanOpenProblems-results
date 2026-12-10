import Submission.Tree

/-!
# A gap for small Haar coefficients

A nonnegative integer mass split into two masses differing by at most one
has two nonnegative children. Applying this down the tree, and using the
leaf heights to sum the Haar coefficients, gives the gap estimate.
-/

namespace DSS
namespace HaarGap

private def haarHom (d : ℕ) : (Leaf d → ℤ) →+ (Node d → ℤ) :=
  AddMonoidHom.mk' (haar d) (by
    induction d with
    | zero => exact fun _ _ => funext fun i => nomatch i
    | succ d ih =>
      intro a b
      funext i
      rcases i with u | (i | i)
      · simp [haar, Finset.sum_add_distrib]; abel
      · exact congrFun (ih (a ∘ Sum.inl) (b ∘ Sum.inl)) i
      · exact congrFun (ih (a ∘ Sum.inr) (b ∘ Sum.inr)) i)

/-- With small Haar coefficients, a nonnegative total mass forces every
leaf count to be nonnegative. Integrality matters at the child split. -/
private theorem nonneg_of_small (d : ℕ) (c : Leaf d → ℤ) (hs : Small (haar d c))
    (hm : 0 ≤ ∑ p, c p) : ∀ p, 0 ≤ c p := by
  induction d with
  | zero =>
    rintro ⟨⟩
    change 0 ≤ ∑ p : Unit, c p at hm
    simpa using hm
  | succ d ih =>
    let L : Leaf d → ℤ := c ∘ Sum.inl
    let R : Leaf d → ℤ := c ∘ Sum.inr
    have hsum : 0 ≤ (∑ p, L p) + ∑ p, R p := by
      change 0 ≤ ∑ p : Leaf d ⊕ Leaf d, c p at hm
      rwa [Fintype.sum_sum_type] at hm
    have hlo : -1 ≤ (∑ p, L p) - ∑ p, R p := (hs (.inl ())).1
    have hhi : (∑ p, L p) - (∑ p, R p) ≤ 1 := (hs (.inl ())).2
    rintro (p | p)
    · exact ih L (fun i => hs (.inr (.inl i))) (by omega) p
    · exact ih R (fun i => hs (.inr (.inr i))) (by omega) p

private theorem leaf_sign (d : ℕ) (c : Leaf d → ℤ) (hs : Small (haar d c)) :
    0 ≤ c ∨ 0 ≤ -c := by
  by_cases hm : 0 ≤ ∑ p, c p
  · exact Or.inl (nonneg_of_small d c hs hm)
  · refine Or.inr (nonneg_of_small d (-c) ?_ ?_)
    · have hneg : haar d (-c) = -(haar d c) := map_neg (haarHom d) c
      rw [hneg]
      intro i
      have hi := hs i
      change -1 ≤ -(haar d c i) ∧ -(haar d c i) ≤ 1
      omega
    · simpa only [Pi.neg_apply, Finset.sum_neg_distrib, neg_nonneg] using le_of_not_ge hm

/-- Each leaf contributes its count once with the sign of each branch
on its path. The sum of these signs is its height. -/
private theorem sum_haar (d : ℕ) (c : Leaf d → ℤ) :
    (∑ i, haar d c i) = ∑ p, height d p * c p := by
  induction d with
  | zero =>
    change (∑ i : Empty, haar 0 c i) = ∑ p : Unit, height 0 p * c p
    simp [height]
  | succ d ih =>
    change (∑ i : Unit ⊕ (Node d ⊕ Node d), haar (d + 1) c i) =
      ∑ p : Leaf d ⊕ Leaf d, height (d + 1) p * c p
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, haar, height, Sum.elim_inl,
      Sum.elim_inr, ih, Function.comp_apply, add_mul, sub_mul, one_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel

/-- A nonzero nonnegative count of mass zero on `F` is supported on leaves
of height at least `t` and has integer mass at least one. -/
private theorem height_lower {d t : ℕ} {F : Finset (Leaf d)} {c : Leaf d → ℤ}
    (he : ∀ p, p ∉ F → (t : ℤ) ≤ height d p) (hc : 0 ≤ c)
    (hF : (∑ p ∈ F, c p) = 0) (hne : c ≠ 0) : (t : ℤ) ≤ ∑ p, height d p * c p := by
  have hzero : ∀ p ∈ F, c p = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hc p).mp hF
  have hm : 1 ≤ ∑ p, c p := Int.add_one_le_of_lt (Fintype.sum_pos (lt_of_le_of_ne hc hne.symm))
  calc
    (t : ℤ) ≤ (t : ℤ) * ∑ p, c p := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg t)
    _ = ∑ p, (t : ℤ) * c p := Finset.mul_sum _ _ _
    _ ≤ ∑ p, height d p * c p := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p ∈ F
      · simp [hzero p hp]
      · exact mul_le_mul_of_nonneg_right (he p hp) (hc p)

end HaarGap

open HaarGap in
/-- A small nonzero kernel element has coordinate sum of absolute value at least `t`. -/
theorem haar_gap (d : ℕ) (F : Finset (Leaf d)) (t : ℕ)
    (he : ∀ p, p ∉ F → (t : ℤ) ≤ height d p) (e : Enc (Node d))
    (hk : ∀ w : Node d → ℤ, e.eval w = 0 →
      ∃ c : Leaf d → ℤ, (∑ p ∈ F, c p) = 0 ∧ haar d c = w) : Gap e t := by
  intro w hs hw hn
  obtain ⟨c, hF, rfl⟩ := hk w hw
  have hc : c ≠ 0 := by
    rintro rfl
    exact hn (map_zero (haarHom d))
  rw [sum_haar]
  rcases leaf_sign d c hs with h | h
  · exact (height_lower he h hF hc).trans (le_abs_self _)
  · have hF' : (∑ p ∈ F, (-c) p) = 0 := by simp [Finset.sum_neg_distrib, hF]
    have hb := height_lower he h hF' (neg_ne_zero.mpr hc)
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hb
    exact hb.trans (neg_le_abs _)

end DSS
