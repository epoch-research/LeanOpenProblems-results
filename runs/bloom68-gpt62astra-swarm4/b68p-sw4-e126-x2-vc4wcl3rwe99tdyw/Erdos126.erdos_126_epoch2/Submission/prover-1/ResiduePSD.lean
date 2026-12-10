import FormalConjecturesUtil

/-! # Counting equal and opposite residues -/

open scoped BigOperators

namespace Erdos126

noncomputable def coll (m x y : ℕ) : ℝ :=
  (if (x : ZMod m) = (y : ZMod m) then 1 else 0) -
    (if (x : ZMod m) = -(y : ZMod m) then 1 else 0)

theorem sum_coll_nonneg (B : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    0 ≤ ∑ x ∈ B, ∑ y ∈ B, coll m x y := by
  classical
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let c (r : ZMod m) : ℝ := ∑ y ∈ B, if r = (y : ZMod m) then 1 else 0
  -- Regroup a sum over B by the residue of its index.
  have regroup (g : ZMod m → ℝ) :
      (∑ x ∈ B, g (x : ZMod m)) = ∑ r : ZMod m, c r * g r := by
    simp only [c, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have row_sum (x : ℕ) :
      (∑ y ∈ B, coll m x y) = c x - c (-(x : ZMod m)) := by
    simp only [coll, c, Finset.sum_sub_distrib, neg_eq_iff_eq_neg]
  simp_rw [row_sum]
  rw [regroup (fun r => c r - c (-r))]
  -- Adding the reindexing r ↦ -r gives a sum of squares.
  have reindex : (∑ r : ZMod m, c (-r) * (c (-r) - c r)) =
      ∑ r : ZMod m, c r * (c r - c (-r)) := by
    simpa only [Equiv.neg_apply, neg_neg] using
      Equiv.sum_comp (Equiv.neg (ZMod m)) (fun r => c r * (c r - c (-r)))
  have h : 0 ≤ ∑ r : ZMod m,
      (c r * (c r - c (-r)) + c (-r) * (c (-r) - c r)) := by
    exact Finset.sum_nonneg (fun r _ => by nlinarith only [sq_nonneg (c r - c (-r))])
  rw [Finset.sum_add_distrib, reindex] at h
  linarith only [h]

end Erdos126
