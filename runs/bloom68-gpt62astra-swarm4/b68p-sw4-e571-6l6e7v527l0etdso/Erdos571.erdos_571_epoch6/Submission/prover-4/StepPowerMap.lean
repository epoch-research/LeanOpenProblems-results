import Submission.StepDefs

/-! # Embedding a power of the rooted step into the apex step of the power

The new apices are shared across all copies, like the old roots. A private leg
vertex keeps its position, but its edge is now an edge of the powered base.
Independence of the old roots ensures that this edge remembers its copy index.
-/

open SimpleGraph

namespace Erdos571

variable {R U I : Type*}

/-- The copy of the base at index `i`, sharing the roots with every other index. -/
def powInCopy (B : SimpleGraph (R ⊕ U)) (i : I) : B.Copy (rootPower B I) where
  toHom := ⟨powIn i, fun {x y} h => (rootPower_adj_powIn B i x y).2 h⟩
  injective' := (show Function.LeftInverse powFold (powIn i) from powFold_powIn i).injective

theorem powInCopy_color (B : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (i : I) (v : R ⊕ U) :
    (c ∘ powFold) (powInCopy B i v) = c v := congrArg c (powFold_powIn i v)

variable {B : SimpleGraph (R ⊕ U)} {c : R ⊕ U → Bool}

/-- Lift an oriented edge into a particular copy of the base. -/
def powOE (i : I) (e : OE B c) : OE (rootPower B I) (c ∘ powFold) :=
  OE.map (powInCopy B i) (powInCopy_color B c i) e

@[simp] theorem powOE_val (i : I) (e : OE B c) :
    (powOE i e).val = (powIn i e.val.1, powIn i e.val.2) := rfl

/-- Folding recovers the edge; at least one endpoint is a nonroot, so it also
records the unique index at which that edge was lifted. -/
theorem powOE_injective (hind : ∀ x y : R, ¬ B.Adj (.inl x) (.inl y)) :
    Function.Injective (fun p : I × OE B c => powOE p.1 p.2) := by
  rintro ⟨i, e⟩ ⟨l, f⟩ h
  have hx : powIn i e.val.1 = powIn l f.val.1 :=
    congrArg (fun d : OE (rootPower B I) (c ∘ powFold) => d.val.1) h
  have hy : powIn i e.val.2 = powIn l f.val.2 :=
    congrArg (fun d : OE (rootPower B I) (c ∘ powFold) => d.val.2) h
  obtain rfl : e = f := Subtype.ext (Prod.ext
    (by simpa only [powFold_powIn] using congrArg powFold hx)
    (by simpa only [powFold_powIn] using congrArg powFold hy))
  refine Prod.ext ?_ rfl
  change i = l
  rcases e with ⟨⟨r | u, y⟩, he⟩
  · cases y with
    | inl s => exact (hind r s he.2.2).elim
    | inr v => exact congrArg Prod.fst (Sum.inr.inj hy)
  · exact congrArg Prod.fst (Sum.inr.inj hx)

variable (B c) (j : ℕ)

/-- Shared roots and used tips have one image each. The remaining vertices
belong to one copy, which supplies the index of the old vertex or edge. -/
def stepPowerMap : PowVert (StepR c) (StepU B c j) I → AV (rootPower B I) (c ∘ powFold) j
  | .inl (.inl r) => .inr (.inl (.inl r))
  | .inl (.inr b) => .inl b.val
  | .inr (i, .inl u) => .inr (.inl (.inr (i, u)))
  | .inr (i, .inr (e, k)) => .inr (.inr (powOE i e, k))

theorem stepPowerMap_injective (hind : ∀ x y : R, ¬ B.Adj (.inl x) (.inl y)) :
    Function.Injective (stepPowerMap (I := I) B c j) := by
  rintro ((r | b) | ⟨i, u | ⟨e, k⟩⟩) ((s | d) | ⟨l, v | ⟨f, n⟩⟩) h <;>
    simp only [stepPowerMap, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢ <;>
    try exact h
  · exact Subtype.ext h
  · have hef : (i, e) = (l, f) := powOE_injective hind h.1
    exact ⟨congrArg Prod.fst hef, congrArg Prod.snd hef, h.2⟩

/-- On any one copy, the placement is just `stepIncl` followed by the usual
apex-vertex map for that copy of the base. In particular this identity also
holds at both endpoints of a leg. -/
theorem stepPowerMap_powIn (i : I) (v : StepV B c j) :
    stepPowerMap B c j (powIn i v) =
      avMap (powInCopy B i) (powInCopy_color B c i) j (stepIncl B c j v) := by
  rcases v with ((r | b) | (u | ⟨e, k⟩)) <;> rfl

@[simp] theorem stepPowerMap_powIn_along (i : I) (e : OE B c) (k : ℕ) :
    stepPowerMap B c j (powIn i (stepAlong B c j e k)) = along (powOE i e) j k := by
  simp only [stepPowerMap_powIn, stepIncl_along, avMap_along, powOE]

/-- A powered edge lies in one copy. For a pair of shared roots any index is
suitable, so we only need an index when such a pair is adjacent. In particular,
`hroot` is automatic for nonempty `I` or for an independent root set. -/
theorem rootPower_adj_exists_powIn_of_root {G : SimpleGraph (R ⊕ U)} {x y : PowVert R U I}
    (h : (rootPower G I).Adj x y) (hroot : ∀ r s : R, G.Adj (.inl r) (.inl s) → Nonempty I) :
    ∃ (i : I) (v w : R ⊕ U), G.Adj v w ∧ x = powIn i v ∧ y = powIn i w := by
  rcases x with r | ⟨i, u⟩ <;> rcases y with s | ⟨l, v⟩
  · obtain ⟨i⟩ := hroot r s h.1
    exact ⟨i, .inl r, .inl s, h.1, rfl, rfl⟩
  · exact ⟨l, .inl r, .inr v, h.1, rfl, rfl⟩
  · exact ⟨i, .inr u, .inl s, h.1, rfl, rfl⟩
  · obtain rfl : i = l := h.2
    exact ⟨i, .inr u, .inr v, h.1, rfl, rfl⟩

theorem rootPower_adj_exists_powIn [Nonempty I] {G : SimpleGraph (R ⊕ U)} {x y : PowVert R U I}
    (h : (rootPower G I).Adj x y) :
    ∃ (i : I) (v w : R ⊕ U), G.Adj v w ∧ x = powIn i v ∧ y = powIn i w :=
  rootPower_adj_exists_powIn_of_root h fun _ _ _ => ‹Nonempty I›

/-- Both orientations of a step edge are preserved: `StepArc.maps` includes its
spoke or leg in the apex graph and `apexGraphMap` takes it to the powered copy. -/
theorem stepPowerMap_adj_powIn (i : I) {v w : StepV B c j} (h : (stepGraph B c j).Adj v w) :
    (apexGraph (rootPower B I) (c ∘ powFold) j).Adj
      (stepPowerMap B c j (powIn i v)) (stepPowerMap B c j (powIn i w)) := by
  have ha : (apexGraph B c j).Adj (stepIncl B c j v) (stepIncl B c j w) :=
    h.elim (fun h₁ => Or.inl (h₁.maps B c j)) (fun h₂ => Or.inr (h₂.maps B c j))
  rw [stepPowerMap_powIn, stepPowerMap_powIn]
  exact (apexGraphMap (powInCopy B i) (powInCopy_color B c i) j).toHom.map_adj ha

/-- The rooted step has a common copy index for every powered edge even when
`I` might be empty: two shared roots cannot form a step edge. -/
theorem rootPower_stepGraph_adj_exists_powIn (hj : 0 < j)
    (hind : ∀ x y : R, ¬ B.Adj (.inl x) (.inl y)) {x y : PowVert (StepR c) (StepU B c j) I}
    (h : (rootPower (stepGraph B c j) I).Adj x y) :
    ∃ (i : I) (v w : StepV B c j), (stepGraph B c j).Adj v w ∧ x = powIn i v ∧ y = powIn i w := by
  apply rootPower_adj_exists_powIn_of_root h
  have noArc (r s : StepR c) (ha : StepArc B c j (.inl r) (.inl s)) : False := by
    rcases ha with ⟨u, _, hy⟩ | ⟨⟨⟨a, b⟩, he⟩, k, hk, hx, hy⟩
    · exact Sum.inl_ne_inr hy
    · rcases (show 1 ≤ j from hj).eq_or_lt with rfl | hj'
      · obtain rfl : k = 0 := by omega
        cases a <;> cases b <;> first
          | exact hind _ _ he.2.2
          | exact Sum.inl_ne_inr hx
          | exact Sum.inl_ne_inr hy
      · -- A leg of length at least two has a private vertex in every consecutive pair.
        grind [stepAlong]
  exact fun r s hrs => (hrs.elim (noArc r s) (noArc s r)).elim

/-- The explicit copy, with tips shared and each private vertex lifted along
its own powered edge. -/
def stepPowerCopy (I : Type*) (hj : 0 < j) (hind : ∀ x y : R, ¬ B.Adj (.inl x) (.inl y)) :
    (rootPower (stepGraph B c j) I).Copy (apexGraph (rootPower B I) (c ∘ powFold) j) where
  toHom := ⟨stepPowerMap B c j, by
    intro x y h
    obtain ⟨i, v, w, hvw, rfl, rfl⟩ := rootPower_stepGraph_adj_exists_powIn B c j hj hind h
    exact stepPowerMap_adj_powIn B c j i hvw⟩
  injective' := stepPowerMap_injective B c j hind

theorem rootPower_stepGraph_isContained (I : Type*) (hj : 0 < j)
    (hind : ∀ x y : R, ¬ B.Adj (.inl x) (.inl y)) :
    rootPower (stepGraph B c j) I ⊑ apexGraph (rootPower B I) (c ∘ powFold) j :=
  (stepPowerCopy B c j I hj hind).isContained

end Erdos571
