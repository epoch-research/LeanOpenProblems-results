import Submission.FrontDesign
import Submission.PinnedBankModel
import Submission.PocketTest

/-! End-to-end native use of the sparse generic component and its curve obstruction on
one fixed cofinal family of proper snapshots of one robust pocket. -/
namespace Erdos104.FrontDesign
open ScalarTemplate StablePocket Filter ScoreCatalog
noncomputable section

/-- The constants in the function-field obstruction are fixed before even the proper
pattern is chosen. The ambient dimension that actually counts is twice the seed count,
not the number of sites or the number of coordinates in a collection of centers. -/
theorem barrier (bank : PinnedBank.Law.{0,0,0,0}) (blocks : PocketTest.Law) (J M:ℕ) (hJ:0<J) :
    ∃ K:ℕ, ModelBarrier J M K := by
  classical
  let B := 384*(12*J)
  let Q := (B+1)*(max templateWidth 640*M)
  obtain ⟨K,hK⟩ := blocks (12*J) Q (by positivity)
  refine ⟨K,?_⟩
  intro _ _ _ A hp P e s i chart U hu hm room
  have hsp : P.inc i e := P.tri_inc e 0
  obtain ⟨q,hq,o⟩ := PinnedBank.from_split_scores (@bank) P.family i i e hsp P.tri
    P.tri_injective P.tri_inc chart (raw P.tri) B templateWidth (raw_width P.tri) U hu hm
    (Eventually.of_forall (P.raw_zero i i e hsp)) (Eventually.of_forall (P.raw_rank i i e hsp))
  letI := hq
  obtain ⟨t,⟨p⟩⟩ := o.paired
  exact hK P.run.sel q P.family i i e t _ P.tri_inc ⟨0,rfl⟩ p o.pinned o.moving o.owns o.box room

/-- Complete conditional barrier for original dense coalescent patterns. Only geometric
laws from other components are used; no actual rank, field-family or filter-law over
curves is passed in from outside a finite pattern. -/
theorem excludes (bank : PinnedBank.Law.{0,0,0,0}) (blocks : PocketTest.Law) (fold : FoldLaw)
    {V : Type*} [Fintype V] (N D : Bool→MvPolynomial V ℂ) (cov : Frames N D) (J:ℕ) (hJ:0<J) :
    ∃ n₀:ℕ, ∀ {n m:ℕ} (A:Collapse.Pattern n m) (_:Collapse.Populated A),
      n₀ ≤ A.1.val → A.1.val^2 ≤ J*m → ¬Collapse.HasLimit A :=
  pattern_bound fold N D cov (fun _ h => barrier bank blocks _ _ h) J hJ

end
end Erdos104.FrontDesign
