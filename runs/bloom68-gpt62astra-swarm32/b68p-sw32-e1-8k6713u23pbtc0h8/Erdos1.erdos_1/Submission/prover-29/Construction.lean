import Submission.HitTree
import Submission.TreeDet
import Submission.TreeEval
import Submission.ProtectedBlock
import Submission.TreeFlow
import Submission.Slab
import Submission.Triang
import Submission.EApprox
import Submission.Saturation
import Submission.Stable
import Submission.CofactorGrowth
import Submission.LiftGlue
import Submission.Digits

/-!
# Small-height rows from balanced splitting trees

A finite tree, stopped at a prescribed signed height, yields an integer matrix
whose large-charge ternary outputs allow a fixed saving in its determinant.
The direct sums, saturated lattice approximation and binary encoding then give
a counterexample for each positive proposed lower-bound constant.
-/
namespace ErdosOne

open Matrix Filter

private theorem open_flow (t : HitTree) (k : ℤ) (z : treeIdx t → ℤ)
    (he : ∀ i, |openVec t k z i| ≤ 1) :
    Flow t k (retVal t z) (∑ i, openVec t k z i) (z = 0) := by
  induction t generalizing k with
  | good =>
    rw [retVal_good, sum_openVec_good]
    apply Flow.good (by rw [← openVec_good k z ()]; exact he ())
    intro hz
    funext i; cases i; exact hz
  | bad =>
    rw [retVal_bad, sum_openVec_bad]
    exact Flow.bad k (funext fun i => Empty.elim i)
  | fork l r ihl ihr =>
    rw [retVal_fork, sum_openVec_fork]
    have hl := ihl (rootVal z) (leftVec z) (fun i => by
      simpa only [openVec_fork_left] using he (.inr (.inl i)))
    have hr := ihr (k-rootVal z) (rightVec z) (fun i => by
      simpa only [openVec_fork_right] using he (.inr (.inr i)))
    apply Flow.fork (by simpa only [openVec_fork_root] using he (.inl ())) hl hr
    intro h₀ h₁ h₂
    funext i
    rcases i with u | i; cases u; exact h₀
    rcases i with i | i
    · exact congrFun h₁ i
    · exact congrFun h₂ i

private theorem tree_closed_gap (t : HitTree) (d : ℕ) (hv : t.valid d)
    (z : treeIdx t → ℤ) (hz : ∀ i, |(closeMat t *ᵥ z) i| ≤ 1) :
    z = 0 ∨ (d+1:ℤ) ≤ |∑ i, (closeMat t *ᵥ z) i| := by
  rw [closeMat_mulVec_eq] at hz ⊢
  exact flow_protect_closed (open_flow t (retVal t z) z hz) d hv

/-- Integer weight rows with arbitrarily small normalized height, and no short
nontrivial relations. -/
theorem smallRows_construction : SmallRows := by
  have hblock := gapBlock_of_tree_facts exists_valid_mass closeMat_det tree_closed_gap
  apply slab_to_weights_aux ?_ ?_ ?_ (slab_assembly hblock)
  · intro d P
    obtain ⟨U,hU,htr⟩ := exists_upper_row_echelon (Nat.le_succ d) P
    obtain ⟨E,hE⟩ := exists_unimod_bottom_pert P U hU htr
    exact ⟨E, fun s z => saturate_cof _ U hU (hE s) z⟩
  · intro d M E hpos hgap
    obtain ⟨T, hT⟩ := stable_snoc M hpos.ne' hgap E
    refine ⟨T, Eventually.of_forall (fun k => ?_)⟩
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hT k
  · intro d M E T C hpos hM
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using
      eventually_snoc_det_le M E T hpos.le hM

end ErdosOne
