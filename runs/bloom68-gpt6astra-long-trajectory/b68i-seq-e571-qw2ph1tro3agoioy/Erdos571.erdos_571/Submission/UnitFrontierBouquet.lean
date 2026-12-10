import Submission.UnitFrontierTail
import Submission.BlockEntropySourceFactor

/-!
# Literal shared-root sources

`bouquet Q x I` consists of disjoint copies of the whole actual tree `Q`,
identifying only `x`.  `stem Q x` then adjoins the actual two-edge prefix.
These are source constructions, not restored-pattern identifications.
-/

noncomputable section
open scoped Classical
attribute [local instance 2000] Erdos571.BlockEntropy.Source.withoutFintype
attribute [local instance 2000] Erdos571.BlockEntropy.Source.assignmentFintype
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

variable {W I V : Type*}

abbrev BouquetVertex (I : Type*) (x : W) := Option (I × Without x)

/-- Exactly one shared coordinate and no cross-branch edges. -/
def bouquet (Q : SimpleGraph W) (x : W) (I : Type*) : SimpleGraph (BouquetVertex I x) where
  Adj a b := match a, b with
    | none, none => False
    | none, some b => Q.Adj x b.2.val
    | some a, none => Q.Adj a.2.val x
    | some a, some b => a.1 = b.1 ∧ Q.Adj a.2.val b.2.val
  symm := ⟨by
    rintro (_ | ⟨i,a⟩) (_ | ⟨j,b⟩) h
    · exact h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by rintro (_ | ⟨i,a⟩) <;> simp⟩

/-- The whole ith source block, including its common `x` coordinate. -/
def bouquetVertex (x : W) (i : I) (w : W) : BouquetVertex I x :=
  if h : w = x then none else some (i, ⟨w,h⟩)

@[simp] theorem bouquetVertex_root (x : W) (i : I) : bouquetVertex x i x = none := by
  simp [bouquetVertex]
@[simp] theorem bouquetVertex_other (x : W) (i : I) (w : Without x) :
    bouquetVertex x i w.val = some (i,w) := by simp [bouquetVertex, w.property]

theorem bouquetVertex_injective (x : W) (i : I) : Function.Injective (bouquetVertex x i) := by
  intro a b he
  by_cases ha : a = x <;> by_cases hb : b = x
  · exact ha.trans hb.symm
  · simp [bouquetVertex, ha, hb] at he
  · simp [bouquetVertex, ha, hb] at he
  · simpa [bouquetVertex, ha, hb, Subtype.ext_iff] using he

theorem bouquetVertex_overlap (x : W) (i j : I) (a b : W) :
    bouquetVertex x i a = bouquetVertex x j b ↔ a = b ∧ (i = j ∨ a = x) := by
  by_cases ha : a = x <;> by_cases hb : b = x <;>
    simp_all [bouquetVertex, Subtype.ext_iff, and_comm, eq_comm]

theorem bouquet_adj_copy (Q : SimpleGraph W) (x : W) (i : I) (a b : W) :
    (bouquet Q x I).Adj (bouquetVertex x i a) (bouquetVertex x i b) ↔ Q.Adj a b := by
  by_cases ha : a = x <;> by_cases hb : b = x <;>
    simp [bouquetVertex, ha, hb, bouquet]

def bouquetCopy (Q : SimpleGraph W) (x : W) (i : I) : Copy Q (bouquet Q x I) :=
  ⟨⟨bouquetVertex x i, fun {_ _} h => (bouquet_adj_copy Q x i _ _).mpr h⟩,
    bouquetVertex_injective x i⟩

/-- Root degree is the sum over all the source blocks. -/
theorem bouquet_degree_root [Fintype W] [Fintype I] (Q : SimpleGraph W) (x : W) :
    (bouquet Q x I).degree none = Fintype.card I * Q.degree x := by
  rw [degree_eq_sum, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [bouquet, if_false, zero_add]
  have hx : (∑ w : Without x, if Q.Adj x w.val then 1 else 0) = Q.degree x := by
    rw [degree_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ x]
    simp
  simp [hx]

theorem bouquet_degree_other [Fintype W] [Fintype I] (Q : SimpleGraph W) (x : W)
    (i : I) (w : Without x) : (bouquet Q x I).degree (some (i,w)) = Q.degree w.val := by
  rw [degree_eq_sum, Fintype.sum_option, Fintype.sum_prod_type, degree_eq_sum,
    Fintype.sum_eq_add_sum_subtype_ne (fun z => if Q.Adj w.val z then 1 else 0) x]
  simp only [bouquet]
  congr 1
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases hz : Q.Adj w.val z.val <;> simp [hz]

/-- A bouquet is a tree even at zero branches (then it is the singleton `X`). -/
theorem bouquet_tree [Fintype W] [Fintype I] {Q : SimpleGraph W}
    (hQ : Q.IsTree) (x : W) : (bouquet Q x I).IsTree := by
  have hc : (bouquet Q x I).Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨none, ?_⟩
    rintro (_ | ⟨i,w⟩)
    · exact ⟨SimpleGraph.Walk.nil⟩
    · have hh := (hQ.connected x w.val).map (bouquetCopy Q x i).toHom
      change (bouquet Q x I).Reachable (bouquetVertex x i x) (bouquetVertex x i w.val) at hh
      simpa only [bouquetVertex_root, bouquetVertex_other] using hh
  have hd : (∑ z, (bouquet Q x I).degree z) = Fintype.card I * (∑ w, Q.degree w) := by
    rw [Fintype.sum_option, bouquet_degree_root, Fintype.sum_prod_type]
    simp_rw [bouquet_degree_other]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun w => Q.degree w) x]
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
    ring
  rw [(bouquet Q x I).sum_degrees_eq_twice_card_edges,
    Q.sum_degrees_eq_twice_card_edges] at hd
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  simp only [Fintype.card_option, Fintype.card_prod]
  have hh := hQ.card_edgeFinset
  have hx := card_without_add_one x
  nlinarith

def bouquetColor (σ : W → Bool) (x : W) : BouquetVertex I x → Bool
  | none => σ x
  | some z => σ z.2.val

@[simp] theorem bouquetColor_copy (σ : W → Bool) (x : W) (i : I) (w : W) :
    bouquetColor σ x (bouquetVertex x i w) = σ w := by
  by_cases hw : w = x <;> simp [bouquetVertex, hw, bouquetColor]

theorem bouquetColor_proper {Q : SimpleGraph W} {σ : W → Bool}
    (hσ : ProperColor Q σ) (x : W) : ProperColor (bouquet Q x I) (bouquetColor σ x) := by
  rintro (_ | a) (_ | b) h
  · exact h.elim
  · exact hσ h
  · exact hσ h
  · exact hσ h.2

/-- Inherited colors on an actual leaf extension. -/
def addLeafColor (σ : W → Bool) (x : W) : Option W → Bool := Option.elim' (!(σ x)) σ

theorem addLeafColor_proper {Q : SimpleGraph W} {σ : W → Bool}
    (hσ : ProperColor Q σ) (x : W) : ProperColor (addLeaf Q x) (addLeafColor σ x) := by
  rintro (_ | a) (_ | b) h
  · exact h.elim
  · change b = x at h
    subst b
    cases hh : σ x <;> simp [addLeafColor, hh]
  · change a = x at h
    subst a
    cases hh : σ x <;> simp [addLeafColor, hh]
  · exact hσ h

/-- The actual prefix `Y--U--X`, with all of `Q` retained. -/
abbrev stem (Q : SimpleGraph W) (x : W) := addLeaf (addLeaf Q x) none

abbrev stemColor (σ : W → Bool) (x : W) := addLeafColor (addLeafColor σ x) none

theorem stem_tree [Fintype W] {Q : SimpleGraph W} (hQ : Q.IsTree) (x : W) :
    (stem Q x).IsTree := addLeaf_tree (addLeaf_tree hQ x) none

theorem stemColor_proper {Q : SimpleGraph W} {σ : W → Bool}
    (hσ : ProperColor Q σ) (x : W) : ProperColor (stem Q x) (stemColor σ x) :=
  addLeafColor_proper (addLeafColor_proper hσ x) none

/-- Relabel a pruned leaf source back to its literal old coordinates. -/
def leafIso {S : SimpleGraph W} {v h : W} (hl : Leaf S v h) :
    addLeaf (prune S v) ⟨h, hl.ne.symm⟩ ≃g S where
  toEquiv := Equiv.optionSubtypeNe v
  map_rel_iff' := by
    rintro (_ | a) (_ | b)
    · simp [addLeaf]
    · change S.Adj v b.val ↔ b = ⟨h, hl.ne.symm⟩
      rw [hl b.val]
      exact ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
    · change S.Adj a.val v ↔ a = ⟨h, hl.ne.symm⟩
      rw [S.adj_comm, hl a.val]
      exact ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
    · rfl

/-- Copy maps lift through an actual added source leaf. -/
def addLeafMap {A B : Type*} {Q : SimpleGraph A} {T : SimpleGraph B}
    (f : Copy Q T) (x : A) : Copy (addLeaf Q x) (addLeaf T (f x)) where
  toHom := {
    toFun := Option.map f
    map_rel' := by
      rintro (_ | a) (_ | b) h
      · exact h.elim
      · exact congrArg f h
      · exact congrArg f h
      · exact f.toHom.map_rel h }
  injective' := by
    rintro (_ | a) (_ | b) he
    · rfl
    · cases he
    · cases he
    · exact congrArg some (f.injective (Option.some.inj he))

/-- A root-aligned variant, with a computational vertex map and no transports. -/
def addLeafMapAt {A B : Type*} {Q : SimpleGraph A} {T : SimpleGraph B}
    (f : Copy Q T) (x : A) (y : B) (hy : f x = y) : Copy (addLeaf Q x) (addLeaf T y) where
  toHom := {
    toFun := Option.map f
    map_rel' := by
      rintro (_ | a) (_ | b) h
      · exact h.elim
      · change f b = y
        exact (congrArg f h).trans hy
      · change f a = y
        exact (congrArg f h).trans hy
      · exact f.toHom.map_rel h }
  injective' := (addLeafMap f x).injective

/-- The input source map, not the restored input-pattern map:
`(o,h,x) ↦ (Y,U,X)`. -/
def stemCopy (Q : SimpleGraph W) (x : W) (i : I) :
    Copy (stem Q x) (stem (bouquet Q x I) none) :=
  addLeafMapAt (addLeafMapAt (bouquetCopy Q x i) x none (bouquetVertex_root x i)) none none rfl

@[simp] theorem stemCopy_port (Q : SimpleGraph W) (x : W) (i : I) :
    stemCopy Q x i none = none := rfl
@[simp] theorem stemCopy_middle (Q : SimpleGraph W) (x : W) (i : I) :
    stemCopy Q x i (some none) = some none := rfl
@[simp] theorem stemCopy_block (Q : SimpleGraph W) (x : W) (i : I) (w : W) :
    stemCopy Q x i (some (some w)) = some (some (bouquetVertex x i w)) := rfl

end Erdos571.UnitFrontier
