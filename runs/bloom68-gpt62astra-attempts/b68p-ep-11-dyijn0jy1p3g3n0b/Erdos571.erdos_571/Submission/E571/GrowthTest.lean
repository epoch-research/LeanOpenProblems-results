import Submission.E571.GrowthGeometry

/-! # The tests in a strict-growth step

The ordinary tests live on the side before it is mapped into the extension.
The successor tests live on the extension and read their own decorated tuples.
Neither collection depends on a tile selected later.
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.Kernel

/-- Ordinary regions for which the entire child test fits on the side of the cut. -/
abbrev GrowthChild (K : Kernel) (S : Finset K.A) (v : K.A) :=
  {J : Finset K.A // K.Region J ∧ J ⊆ S ∧ v ∉ J}

namespace Growth
variable {K : Kernel} {k : ℕ} {I S : Finset K.A} {v u : K.A} {σ : K.A → K.A}
variable (g : K.Growth I S v u)

/-- Restriction to an ordinary child frame is literal inclusion: the first cell is absent. -/
def childFrameCopy (k : ℕ) (J : K.GrowthChild S v) :
    (K.GraphOn k (K.frame k J.val id)).Copy (K.GraphOn k (K.side k S)) :=
  ((K.phys k).induceHomOfLE (show K.frame k J.val id ⊆ K.side k S from
    fun _ ha => g.body_subset_side k J.prop.2.1 J.prop.2.2 ha.1)).toCopy

/-- Some ordinary child fires at its own threshold. -/
def ChildEvent {V : Type*} (n : K.GrowthChild S v → ℕ) (G : SimpleGraph V)
    (q : ↥(K.side k S) → V) : Prop :=
  ∃ J : K.GrowthChild S v, K.FlagEvent k J.val id G (n J) (q ∘ g.childFrameCopy k J)

/-- Side maps kept for the first fiber count. `pathOK` may depend on the deletion error. -/
def SideKept {V : Type*} (n : K.GrowthChild S v → ℕ) (G : SimpleGraph V)
    (pathOK : (↥(K.side k S) → V) → Prop) (q : ↥(K.side k S) → V) : Prop :=
  pathOK q ∧ ¬g.ChildEvent n G q

/-- Some larger flag is ample at the successor tuple read from this map. -/
def SuccessorEvent {V : Type*} (hk : 2 ≤ k) (hσ : K.Decoration I σ) (m : K.GrowthPart S v → ℕ)
    (G : SimpleGraph V) (q : ↥(K.extended k I σ S v u) → V) : Prop :=
  ∃ J : K.GrowthPart S v, K.FlagAmple k (I ∪ J.val) G (m J)
    (q ∘ g.successorRoot hk hσ J.prop.2.1 J.prop.2.2)

/-- The retained part of the lifted old event. Successors are excluded *before* selection. -/
structure ExtKept {V : Type*} (hk : 2 ≤ k) (hσ : K.Decoration I σ) (m : K.GrowthPart S v → ℕ)
    (L : ℕ) (G : SimpleGraph V) (sideOK : (↥(K.side k S) → V) → Prop)
    (q : ↥(K.extended k I σ S v u) → V) : Prop where
  old : K.FlagEvent k I σ G L (q ∘ K.oldFrameCopy k I σ S v u)
  inj : Injective q
  side : sideOK (q ∘ g.sideCopy hk σ)
  noSuccessor : ¬g.SuccessorEvent hk hσ m G q

/-- Advance pruning on the ordinary side, by a finite union of genuine subtree tests. -/
theorem rare_any_child {β : ℝ} (H : HostSeq β) (hk : 0 < k) (n : K.GrowthChild S v → ℕ)
    (tests : ∀ J : K.GrowthChild S v, H.Rare (K.GraphOn k (K.frame k J.val id))
      (fun i => K.FlagEvent k J.val id (H.G i) (n J))) :
    H.Rare (K.GraphOn k (K.side k S)) (fun i => g.ChildEvent n (H.G i)) := by
  apply H.rare_exists
  intro J
  exact H.rare_lift (K.frame_isTree hk J.prop.1 id) (K.side_isTree hk g.boundary)
    (g.childFrameCopy k J) (tests J)

end Growth
end Erdos571.Upper.Kernel
