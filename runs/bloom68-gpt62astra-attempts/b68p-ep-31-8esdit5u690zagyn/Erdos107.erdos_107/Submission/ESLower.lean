import Submission.ESLowerGeometry
import Submission.ESLowerJoin
import Submission.ESLowerTranslate
import Mathlib.Data.Nat.Choose.Sum

/-!
# The general Erdős–Szekeres lower construction

`exists_lower` constructs `2^d` points in general position with no convex
`(d+2)`-gon. First we recursively realize Pascal blocks, controlling both
cup and cap budgets. Then we high-join one whole row, in increasing order
of the block's cup budget. In a crossing polygon only the *left* cup budget
and the *right* cap budget enter, and their sum is at most `d+1`.
-/

open EuclideanGeometry

namespace ES107Lower

/-- Existence with prescribed size and simultaneous cup, cap and polygon bounds. -/
def Realizes (n u v m : ℕ) : Prop := ∃ P : Finset ℝ², P.card = n ∧ Profile P u v m

private theorem Realizes.singleton {u v m : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : 1 ≤ m) :
    Realizes 1 u v m := by
  have bound (f : Finset ℝ² → Prop) (k : ℕ) (hk : 1 ≤ k) : Bound {0} f k := by
    intro S hS _
    exact (Finset.card_le_card hS).trans (by simpa using hk)
  refine ⟨{0}, by simp, ⟨?_, ?_, bound _ _ hu, bound _ _ hv, bound _ _ hm⟩⟩
  · intro a ha b hb _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  · intro a b c ha hb _ hab _
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
    exact (lt_irrefl _ hab).elim

/-- Addition of cardinalities under a high join, with the one-sided budgets. -/
theorem Realizes.join {nl ul vl ml nr ur vr mr u v m : ℕ}
    (left : Realizes nl ul vl ml) (right : Realizes nr ur vr mr)
    (huL : ul+1 ≤ u) (huR : ur ≤ u) (hvL : vl ≤ v) (hvR : vr+1 ≤ v)
    (hmL : ml ≤ m) (hmR : mr ≤ m) (hmix : ul+vr ≤ m) : Realizes (nl+nr) u v m := by
  obtain ⟨L,hLc,hL⟩ := left
  obtain ⟨R,hRc,hR⟩ := right
  obtain ⟨t,j⟩ := exists_highJoin_shift L R
  refine ⟨L ∪ shift R t, ?_, j.profile hL (hR.shift t) huL huR hvL hvR hmL hmR hmix⟩
  rw [Finset.card_union_of_disjoint j.disjoint, card_shift, hLc, hRc]

/-- Pascal block with `choose (a+b) a` points, cup bound `a+1`, and cap bound `b+1`. -/
theorem pascal_block (a b : ℕ) : Realizes ((a+b).choose a) (a+1) (b+1) (a+b+1) := by
  induction a generalizing b with
  | zero =>
    simpa using (Realizes.singleton (u := 1) (v := b+1) (m := b+1) (by omega) (by omega) (by omega))
  | succ a ih =>
    induction b with
    | zero =>
      simpa using (Realizes.singleton (u := a+2) (v := 1) (m := a+2) (by omega) (by omega) (by omega))
    | succ b ihb =>
      have he : (a+1+(b+1)).choose (a+1) =
          (a+(b+1)).choose a + (a+1+b).choose (a+1) := by
        rw [show a+1+(b+1) = a+(b+1)+1 by omega, Nat.choose_succ_succ',
          show a+1+b = a+(b+1) by omega]
      rw [he]
      apply (ih (b+1)).join ihb <;> omega

/-- Join the blocks of row `d` through block `k`. On adding block `k+1`,
the crossing polygon bound is `(k+1) + ((d-(k+1))+1) = d+1`. -/
theorem row_prefix (d k : ℕ) (hk : k ≤ d) :
    Realizes (∑ i ∈ Finset.range (k+1), d.choose i) (k+1) (d+1) (d+1) := by
  induction k with
  | zero =>
    simpa using (Realizes.singleton (u := 1) (v := d+1) (m := d+1) (by omega) (by omega) (by omega))
  | succ k ih =>
    have left := ih (show k ≤ d by omega)
    have right := pascal_block (k+1) (d-(k+1))
    rw [show k+1+(d-(k+1)) = d by omega] at right
    rw [Finset.sum_range_succ]
    apply left.join right <;> omega

/-- The known lower example, including the degenerate base case `d = 0`. -/
theorem exists_lower (d : ℕ) : ∃ P : Finset ℝ²,
    P.card = 2^d ∧ NonTrilinear (P : Set ℝ²) ∧ ¬ HasConvexNGon (d+2) (P : Set ℝ²) := by
  obtain ⟨P,hc,h⟩ := row_prefix d d le_rfl
  refine ⟨P, hc.trans (Nat.sum_range_choose d), h.nonTrilinear, ?_⟩
  rintro ⟨S,hSc,hS,hcv⟩
  have hle := h.polys S (Finset.coe_subset.mp hS) (admissible_of_convexIndep hcv)
  omega

end ES107Lower
