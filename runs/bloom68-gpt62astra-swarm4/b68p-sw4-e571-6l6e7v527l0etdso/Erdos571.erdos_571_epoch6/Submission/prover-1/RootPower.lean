import Mathlib.Combinatorics.SimpleGraph.Copy

namespace Erdos571
variable {R U : Type*}
abbrev PowVert (R U I : Type*) := R ⊕ I × U
def powFold {I : Type*} : PowVert R U I → R ⊕ U := Sum.map id Prod.snd
def powIn {I : Type*} (i : I) : R ⊕ U → PowVert R U I := Sum.map id (i, ·)
@[simp] lemma powFold_powIn {I : Type*} (i : I) (x : R ⊕ U) : powFold (powIn i x) = x := by
  cases x <;> rfl
def compatibleCopies {I : Type*} : PowVert R U I → PowVert R U I → Prop
  | .inr x, .inr y => x.1 = y.1
  | _, _ => True
def rootPower (H : SimpleGraph (R ⊕ U)) (I : Type*) : SimpleGraph (PowVert R U I) where
  Adj x y := H.Adj (powFold x) (powFold y) ∧ compatibleCopies x y
  symm := ⟨by rintro (r | i) (s | j) ⟨h, hc⟩ <;> refine ⟨h.symm, ?_⟩
              all_goals first | trivial | exact hc.symm⟩
  loopless := ⟨fun x h => H.loopless.irrefl _ h.1⟩
@[simp] theorem rootPower_adj_powIn (H : SimpleGraph (R ⊕ U)) {I : Type*} (i : I) (x y : R ⊕ U) :
    (rootPower H I).Adj (powIn i x) (powIn i y) ↔ H.Adj x y := by
  cases x <;> cases y <;> simp [rootPower, compatibleCopies, powIn, powFold]
def rootPowerSub (H : SimpleGraph (R ⊕ U)) {I J : Type*} (j : J ↪ I) :
    (rootPower H J).Copy (rootPower H I) where
  toHom := {
    toFun := Sum.map id (Prod.map j id)
    map_rel' := by
      rintro (x | ⟨k, x⟩) (y | ⟨l, y⟩) ⟨h, hc⟩ <;> refine ⟨h, ?_⟩
      all_goals first | trivial | exact congrArg j hc }
  injective' := (Function.Embedding.sumMap (.refl R) (.prodMap j (.refl U))).injective
end Erdos571
