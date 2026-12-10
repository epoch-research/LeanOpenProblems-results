import Mathlib.Combinatorics.SimpleGraph.Copy

/-! # Gluing labelled copies of a rooted graph along the roots -/

namespace Erdos571

variable {R U : Type*}

/-- Vertices of a disjoint rooted power, with arbitrary index type `I` for the copies. -/
abbrev PowVert (R U I : Type*) := R ⊕ I × U

/-- Forget the index of the copy. -/
def powFold {I : Type*} : PowVert R U I → R ⊕ U := Sum.map id Prod.snd

/-- Place a vertex in the specified copy of the base graph. -/
def powIn {I : Type*} (i : I) : R ⊕ U → PowVert R U I := Sum.map id (i, ·)

@[simp] lemma powFold_powIn {I : Type*} (i : I) (x : R ⊕ U) : powFold (powIn i x) = x := by
  cases x <;> rfl

/-- Two nonroots in different copies cannot be adjacent. -/
def compatibleCopies {I : Type*} : PowVert R U I → PowVert R U I → Prop
  | .inr x, .inr y => x.1 = y.1
  | _, _ => True

/-- The graph made by taking `I` copies of `H` and identifying the roots (vertices in `R`). -/
def rootPower (H : SimpleGraph (R ⊕ U)) (I : Type*) : SimpleGraph (PowVert R U I) where
  Adj x y := H.Adj (powFold x) (powFold y) ∧ compatibleCopies x y
  symm := ⟨by rintro (r | i) (s | j) ⟨h, hc⟩ <;> refine ⟨h.symm, ?_⟩
              all_goals first | trivial | exact hc.symm⟩
  loopless := ⟨fun x h => H.loopless.irrefl _ h.1⟩

@[simp] theorem rootPower_adj_powIn (H : SimpleGraph (R ⊕ U)) {I : Type*} (i : I) (x y : R ⊕ U) :
    (rootPower H I).Adj (powIn i x) (powIn i y) ↔ H.Adj x y := by
  cases x <;> cases y <;> simp [rootPower, compatibleCopies, powIn, powFold]

/-- Every choice of `J` distinct copies from an `I`-power yields a copy of the `J`-power. -/
def rootPowerSub (H : SimpleGraph (R ⊕ U)) {I J : Type*} (j : J ↪ I) :
    (rootPower H J).Copy (rootPower H I) where
  toHom := {
    toFun := Sum.map id (Prod.map j id)
    map_rel' := by
      rintro (x | ⟨k, x⟩) (y | ⟨l, y⟩) ⟨h, hc⟩ <;> refine ⟨h, ?_⟩
      all_goals first | trivial | exact congrArg j hc }
  injective' := (Function.Embedding.sumMap (.refl R) (.prodMap j (.refl U))).injective

end Erdos571
