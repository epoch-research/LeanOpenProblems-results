import Submission.Chains
import Submission.Separation

/-! The geometric bridge from the abstract cap/cup theorem to convex independence. -/

open EuclideanGeometry
namespace ESExistence

lemma convexIndep_chain {α : Type*} [LinearOrder α] (p : α → ℝ²)
    (x y : ℝ² → ℝ) (hxlin : IsLinearMap ℝ x) (hylin : IsLinearMap ℝ y)
    (hx : StrictMono (fun a => x (p a)))
    {l : List α} (hs : l.IsChain (· < ·))
    (hc : l.Chain3' (fun a b c => 0 < turn x y (p a) (p b) (p c))) :
    ConvexIndep (Set.range (fun i : Fin l.length => p (l.get i))) := by
  have htw : l.Triplewise (fun a b c => 0 < turn x y (p a) (p b) (p c)) := by
    apply triplewise_of_chain3 _ hs.pairwise hc
    intro a b c d hab hbc hcd ht1 ht2
    exact turn_trans x y (hx hab) (hx hbc) (hx hcd) ht1 ht2
  apply convexIndep_range_of_turn _ x y hxlin hylin
  · intro i j hij
    exact hx (List.pairwise_iff_get.mp hs.pairwise i j hij)
  · intro i j k hij hjk
    simpa only [List.get_eq_getElem] using
      List.triplewise_iff_getElem.mp htw i.val j.val k.val hij hjk k.isLt

lemma convexIndep_subset {S T : Set ℝ²} (hST : S ⊆ T) (hT : ConvexIndep T) :
    ConvexIndep S := by
  intro a ha hmem
  exact hT a (hST ha) (convexHull_mono (Set.sdiff_subset_sdiff_left hST) hmem)

lemma turn_neg_y (x y : ℝ² → ℝ) (a b c : ℝ²) :
    turn x (fun p => - y p) a b c = -turn x y a b c := by
  unfold turn
  ring

end ESExistence
