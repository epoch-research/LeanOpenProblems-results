import Submission.UnitFrontierFanPacking
import Submission.UnitFrontierStemLaw

/-!
# Actual homogeneous fan source and protected parent outputs

`fanPattern F I` and `fanSource Q x I` are intentionally different graphs.
The whole old source block, including internal outputs and old folds, is
copied literally. Only the designated nonoutput anchor is shared. The new
parent output is a genuine source leaf with a protected nonoutput neighbor.
-/

noncomputable section
open scoped Classical
attribute [local instance 2000] Erdos571.BlockEntropy.Source.withoutFintype
attribute [local instance 2000] Erdos571.BlockEntropy.Source.assignmentFintype
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

variable {W I M N : Type*}

/-- Old port at the source leaf, all other roots at their exact Q positions. -/
def stemOutput (out : M → W) : Option M → Option (Option W)
  | none => none
  | some r => some (some (out r))

theorem stemOutput_injective {out : M → W} (ho : Function.Injective out) :
    Function.Injective (stemOutput out) := by
  rintro (_ | r) (_ | s) he
  · rfl
  · cases he
  · cases he
  · exact congrArg some (ho (Option.some.inj (Option.some.inj he)))

/-- The parent retains `X--U`, omitting the selected source leaf Y. -/
abbrev fanSource (Q : SimpleGraph W) (x : W) (I : Type*) := addLeaf (bouquet Q x I) none

/-- Full source, prior to the singleton selected cut at Y. -/
abbrev fanFullSource (Q : SimpleGraph W) (x : W) (I : Type*) := stem (bouquet Q x I) none

abbrev fanSourceColor (σ : W → Bool) (x : W) (I : Type*) :=
  addLeafColor (bouquetColor (I := I) σ x) none

abbrev fanFullColor (σ : W → Bool) (x : W) (I : Type*) :=
  stemColor (bouquetColor (I := I) σ x) none

/-- The new root is at U; private output blocks stay in their literal Q copies. -/
def fanOutput (x : W) (out : M → W) : FanRoot I M → Option (BouquetVertex I x)
  | none => none
  | some (i,r) => some (bouquetVertex x i (out r))

@[simp] theorem fanOutput_new (x : W) (out : M → W) : fanOutput (I := I) x out none = none := rfl
@[simp] theorem fanOutput_old (x : W) (out : M → W) (i : I) (r : M) :
    fanOutput x out (some (i,r)) = some (bouquetVertex x i (out r)) := rfl

theorem fanOutput_injective (x : W) {out : M → W} (ho : Function.Injective out)
    (hx : ∀ r, x ≠ out r) : Function.Injective (fanOutput (I := I) x out) := by
  rintro (_ | ⟨i,r⟩) (_ | ⟨j,s⟩) he
  · rfl
  · cases he
  · cases he
  · have hh := (bouquetVertex_overlap x i j (out r) (out s)).mp (Option.some.inj he)
    have hrs := ho hh.1
    have hij := hh.2.resolve_right (Ne.symm (hx r))
    exact congrArg some (Prod.ext hij hrs)

/-- The parent's actual source leaf, with X outside the ENTIRE output image. -/
def fanLeafSource (Q : SimpleGraph W) (x : W) {out : M → W}
    (ho : Function.Injective out) (hx : ∀ r, x ≠ out r) :
    LeafSource (fanSource Q x I) (fanOutput x out) where
  injective := fanOutput_injective x ho hx
  anchor := some none
  leaf := addLeaf_leaf _ _
  avoids := by
    rintro (_ | ⟨i,r⟩) he
    · cases he
    · have hh : none = bouquetVertex x i (out r) := Option.some.inj he
      simp [bouquetVertex, Ne.symm (hx r)] at hh

theorem fanSource_tree [Fintype W] [Fintype I] {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) : (fanSource Q x I).IsTree :=
  addLeaf_tree (bouquet_tree hQ x) none

theorem fanFullSource_tree [Fintype W] [Fintype I] {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) : (fanFullSource Q x I).IsTree := stem_tree (bouquet_tree hQ x) none

theorem fanSourceColor_proper {Q : SimpleGraph W} {σ : W → Bool}
    (hσ : ProperColor Q σ) (x : W) : ProperColor (fanSource Q x I) (fanSourceColor σ x I) :=
  addLeafColor_proper (bouquetColor_proper hσ x) none

theorem fanFullColor_proper {Q : SimpleGraph W} {σ : W → Bool}
    (hσ : ProperColor Q σ) (x : W) : ProperColor (fanFullSource Q x I) (fanFullColor σ x I) :=
  stemColor_proper (bouquetColor_proper hσ x) none

/-- Actual connected-subtree inclusion after dropping Y. -/
def fanParentCopy (Q : SimpleGraph W) (x : W) (I : Type*) :
    Copy (fanSource Q x I) (fanFullSource Q x I) := addLeafOld _ _

/-- Source coordinates of input roots, not of restored input interiors. -/
theorem fan_input_output (Q : SimpleGraph W) (x : W) (out : M → W) (i : I) (r : M) :
    stemCopy Q x i (stemOutput out (some r)) =
      fanParentCopy Q x I (fanOutput x out (some (i,r))) := rfl

theorem fan_input_color (σ : W → Bool) (Q : SimpleGraph W) (x : W) (i : I) :
    fanFullColor σ x I ∘ stemCopy Q x i = stemColor σ x := by
  funext z
  rcases z with _ | (_ | w)
  · rfl
  · rfl
  · change bouquetColor σ x (bouquetVertex x i w) = σ w
    exact bouquetColor_copy σ x i w

/-- The source orientation of the new port flips. -/
theorem fan_port_color (σ : W → Bool) (x : W) :
    fanSourceColor σ x I none = !(σ x) := rfl

/-- Literal inherited pattern colors, on a graph constructed from F, not Q. -/
def fanPatternColor (c : Option M ⊕ N → Bool) (I : Type*) :
    FanRoot I M ⊕ FanInterior I N → Bool :=
  addLeafColor (bouquetColor c (.inl none)) none ∘ fanEquiv

theorem fanPatternColor_proper {F : SimpleGraph (Option M ⊕ N)} {c : Option M ⊕ N → Bool}
    (hc : ProperColor F c) : ProperColor (fanPattern F I) (fanPatternColor c I) := by
  intro a b hab
  exact addLeafColor_proper (bouquetColor_proper hc (.inl none)) none
    ((fanIso F I).toHom.map_rel hab)

theorem fan_output_color (c : Option M ⊕ N → Bool) (σ : W → Bool) (x : W) (out : M → W)
    (hp : σ x = c (.inl none)) (hr : ∀ r, σ (out r) = c (.inl (some r))) (r : FanRoot I M) :
    fanSourceColor σ x I (fanOutput x out r) = fanPatternColor c I (.inl r) := by
  rcases r with _ | ⟨i,r⟩
  · exact congrArg Bool.not hp
  · change bouquetColor σ x (bouquetVertex x i (out r)) = c (.inl (some r))
    rw [bouquetColor_copy, hr]

/-- Exact full-source order, including all three shared stem positions. -/
theorem fanFullSource_order [Fintype W] [Fintype I] (x : W) :
    Fintype.card (Option (Option (BouquetVertex I x))) =
      Fintype.card I * (Fintype.card W - 1) + 3 := by
  have hx := card_without_add_one x
  simp only [BouquetVertex, Fintype.card_option, Fintype.card_prod]
  have he : Fintype.card (Without x) = Fintype.card W - 1 := by omega
  rw [he]

/-- The requested `K=b(|S|-3)+3`, since the actual input source is `Q+2`. -/
theorem fanFullSource_order_input [Fintype W] [Fintype I] (x : W) :
    Fintype.card (Option (Option (BouquetVertex I x))) =
      Fintype.card I * (Fintype.card (Option (Option W)) - 3) + 3 := by
  rw [fanFullSource_order]
  simp only [Fintype.card_option]
  congr 2

/-- There is exactly one selected position and one incident source edge. -/
theorem fan_singleton_cut [Fintype W] [Fintype I] (Q : SimpleGraph W) (x : W) :
    Fintype.card {v : Option (Option (BouquetVertex I x)) // v = none} = 1 ∧
      (fanFullSource Q x I).degree none = 1 :=
  ⟨Fintype.card_unique, (addLeaf_leaf _ _).degree⟩

end Erdos571.UnitFrontier
