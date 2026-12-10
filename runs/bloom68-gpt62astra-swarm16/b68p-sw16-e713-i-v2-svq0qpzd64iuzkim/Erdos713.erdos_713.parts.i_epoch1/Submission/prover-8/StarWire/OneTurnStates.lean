import Submission.StarBip
import Submission.RectToStars
import Submission.StarWire.OneTurn
import Submission.WireRouteConcat

/-! # Private routes on ordinary vertices from robust four-star atoms

`StarBip` records conflicts using one label type, the tagged sum of the two
shores. A supported star has four distinct leaves, so its five *ordered* slots
embed into that type. If the shores are disjoint subsets of one graph, erasing
the tags preserves injectivity. For sublinks of `WireRect.lowLinks`, each
traversed atom supplies both host stars and the four matching adjacencies.
-/

noncomputable section

namespace Erdos713.OneTurnStates

open StarAtom StarBip Function

/-- The outer `none` is the center; `some none` is the distinguished leaf. -/
abbrev Slot (m : ℕ) := Option (Option (Fin m))

/-- Leaf `none` has index zero, and the numbered leaves have successor indices. -/
abbrev leaf (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) := (finSuccEquiv m).symm

section Tagged
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The actual supported states of the atom bipartition. -/
abbrev StageL (L : Links X Y) := Left L
abbrev StageR (L : Links X Y) := Right L

private def encode {m : ℕ} (s : State X Y (m + 1)) (h : Injective s.2) : Slot m ↪ X ⊕ Y where
  toFun
    | none => .inl s.1
    | some a => .inr (s.2 (leaf m a))
  inj' := by
    rintro (_ | a) (_ | b) e
    · rfl
    · cases e
    · cases e
    · exact congrArg some ((leaf m).injective (h (Sum.inr.inj e)))

/-- A witness in the support certifies injectivity of the raw leaf tuple. -/
private theorem leaves_inj {L : Links X Y} (x : StageL L) : Injective x.val.2 := by
  obtain ⟨y, hy⟩ := x.property
  exact (mem_targets.mp hy).1

variable {L : Links X Y}

/-- Center on the left, leaves on the right. -/
def tagL (x : StageL L) : Slot 3 ↪ X ⊕ Y := encode x.val (leaves_inj x)

/-- Right-hand states use the same shore tags, not a new copy of the label type. -/
def tagR (y : StageR L) : Slot 3 ↪ X ⊕ Y :=
  (encode y.val (leaves_inj y)).trans (Equiv.sumComm Y X).toEmbedding

theorem tagL_mem (x : StageL L) (i : Slot 3) : tagL x i ∈ vx L x := by
  cases i with
  | none => exact (inl_mem_stateX ..).mpr rfl
  | some a => exact (inr_mem_stateX ..).mpr ⟨leaf 3 a, rfl⟩

theorem tagR_mem (y : StageR L) (i : Slot 3) : tagR y i ∈ vy L y := by
  cases i with
  | none => exact (inr_mem_stateY ..).mpr rfl
  | some a => exact (inl_mem_stateY ..).mpr ⟨leaf 3 a, rfl⟩

end Tagged

variable {P : Type*} {A B : Finset P} {L : Links (↥A) (↥B)}

/-- Erase the tags using disjointness in the *ordinary* vertex type. -/
def shores (hAB : Disjoint A B) : (↥A ⊕ ↥B) ↪ P :=
  Embedding.sumSet (Finset.disjoint_coe.mpr hAB)

/-- Ordinary left-state labels, independent of a choice of disjointness proof. -/
def labL (x : StageL L) : Slot 3 → P := Sum.elim Subtype.val Subtype.val ∘ tagL x

/-- Ordinary right-state labels in the same slot order. -/
def labR (y : StageR L) : Slot 3 → P := Sum.elim Subtype.val Subtype.val ∘ tagR y

@[simp] theorem labL_none (x : StageL L) : labL x none = x.val.1.val := rfl
@[simp] theorem labL_some (x : StageL L) (a : Option (Fin 3)) :
    labL x (some a) = (x.val.2 (leaf 3 a)).val := rfl
@[simp] theorem labR_none (y : StageR L) : labR y none = y.val.1.val := rfl
@[simp] theorem labR_some (y : StageR L) (a : Option (Fin 3)) :
    labR y (some a) = (y.val.2 (leaf 3 a)).val := rfl

/-- A full turn: both sets of spokes and the four same-index matching edges. -/
def T (G : SimpleGraph P) (i j : Slot 3 → P) : Prop :=
  (∀ a : Option (Fin 3), G.Adj (i none) (i (some a))) ∧
  (∀ a : Option (Fin 3), G.Adj (j none) (j (some a))) ∧
  (∀ a : Option (Fin 3), G.Adj (i (some a)) (j (some a)))

variable {G : SimpleGraph P} {s r : ℝ}

theorem T_symm ⦃i j : Slot 3 → P⦄ (h : T G i j) : T G j i :=
  ⟨h.2.1, h.1, fun a => (h.2.2 a).symm⟩

/-- No host-graph incidence is assumed on a supported state: the three edges
of each retained rectangular arm furnish exactly the required incidences. -/
theorem turn_of_sublinks (hL : L ≤ WireRect.lowLinks G.Adj A B s r) (m : F L) :
    T G (labL ((bip L).left m)) (labR ((bip L).right m)) := by
  have flag (a : Option (Fin 3)) := WireRect.flags_of_rel hL m.property (leaf 3 a)
  exact ⟨fun a => (flag a).1, fun a => (flag a).2.2.1.symm, fun a => (flag a).2.1.symm⟩

/-- Every robust atom has a private route of the *same* length and capacity on
ordinary host vertices. The input footprint can in particular be constantly
empty, as in the one-turn cheapness application. -/
theorem private_of_robust (hAB : Disjoint A B) (hL : L ≤ WireRect.lowLinks G.Adj A B s r)
    {f : F L → Finset (↥A ⊕ ↥B)} {len K : ℕ} {m : F L}
    (hr : (bip L).Robust (vx L) (vy L) f len K m) :
    WireRouteConcat.Private (T G) len K (labL ((bip L).left m)) (labR ((bip L).right m)) := by
  intro D hD _
  obtain ⟨w, h0, hlast, hstep, hinj, havoid⟩ := WireConflict.Bip.Robust.oneTurn (bip L) hr
    (shores hAB) tagL tagR tagL_mem tagR_mem (T G) (turn_of_sublinks hL) T_symm D hD
  exact ⟨⟨w, h0, hlast, hstep, hinj⟩, havoid⟩

end Erdos713.OneTurnStates
