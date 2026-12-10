import Submission.ApexDefs
import Submission.RootPower

/-! # The rooted version of the apex step

Only colors of old nonroots need apices; old roots do not get spokes. Thus the new
root set stays independent, and unused apices create no isolated vertices.
-/

open SimpleGraph
namespace Erdos571

variable {R U : Type*}

abbrev UsedColor (c : R ⊕ U → Bool) := {b : Bool // ∃ u : U, c (.inr u) = b}
abbrev StepR (c : R ⊕ U → Bool) := R ⊕ UsedColor c
abbrev StepU (B : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (j : ℕ) :=
  U ⊕ OE B c × Fin (j-1)
abbrev StepV (B : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (j : ℕ) := StepR c ⊕ StepU B c j

variable (B : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (j : ℕ)

def stepOld : R ⊕ U → StepV B c j
  | .inl r => .inl (.inl r)
  | .inr u => .inr (.inl u)

def colorOfNonroot (u : U) : UsedColor c := ⟨c (.inr u), u, rfl⟩

def stepTip (b : UsedColor c) : StepV B c j := .inl (.inr b)

def stepAlong (e : OE B c) (i : ℕ) : StepV B c j :=
  if hi : i = 0 then stepOld B c j e.val.1
  else if hj : j ≤ i then stepOld B c j e.val.2
  else .inr (.inr (e, ⟨i-1, by omega⟩))

@[simp] theorem stepAlong_zero (e : OE B c) : stepAlong B c j e 0 = stepOld B c j e.val.1 := rfl

@[simp] theorem stepAlong_last (e : OE B c) (hj : 0 < j) :
    stepAlong B c j e j = stepOld B c j e.val.2 := by simp [stepAlong, hj.ne']

theorem stepAlong_interior (e : OE B c) {i : ℕ} (hi : 0 < i) (hj : i < j) :
    stepAlong B c j e i = .inr (.inr (e, ⟨i-1, by omega⟩)) := by
  simp [stepAlong, hi.ne', hj.not_ge]

/-- The underlying vertex inclusion into the unrooted transformation. -/
def stepIncl : StepV B c j → AV B c j
  | .inl (.inl r) => .inr (.inl (.inl r))
  | .inl (.inr b) => .inl b.val
  | .inr (.inl u) => .inr (.inl (.inr u))
  | .inr (.inr t) => .inr (.inr t)

@[simp] theorem stepIncl_old (v : R ⊕ U) : stepIncl B c j (stepOld B c j v) = .inr (.inl v) := by
  cases v <;> rfl

@[simp] theorem stepIncl_tip (b : UsedColor c) : stepIncl B c j (stepTip B c j b) = .inl b.val := rfl

@[simp] theorem stepIncl_along (e : OE B c) (i : ℕ) : stepIncl B c j (stepAlong B c j e i) = along e j i := by
  by_cases hi : i = 0
  · subst i; simp
  · by_cases hj : j ≤ i <;> simp only [stepAlong, along, hi, hj, dite_true, dite_false, stepIncl_old]; rfl

def StepArc (x y : StepV B c j) : Prop :=
  (∃ u : U, x = stepTip B c j (colorOfNonroot c u) ∧ y = stepOld B c j (.inr u)) ∨
    ∃ (e : OE B c) (i : ℕ), i < j ∧ x = stepAlong B c j e i ∧ y = stepAlong B c j e (i+1)

theorem StepArc.maps {x y : StepV B c j} (h : StepArc B c j x y) :
    ApexArc B c j (stepIncl B c j x) (stepIncl B c j y) := by
  rcases h with ⟨u, rfl, rfl⟩ | ⟨e, i, hi, rfl, rfl⟩
  · exact .inl ⟨.inr u, rfl, rfl⟩
  · exact .inr ⟨e, i, hi, by simp, by simp⟩

def stepGraph : SimpleGraph (StepV B c j) where
  Adj x y := StepArc B c j x y ∨ StepArc B c j y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => ((h.elim id id).maps B c j).ne rfl⟩

theorem stepGraph_spoke (u : U) :
    (stepGraph B c j).Adj (stepTip B c j (colorOfNonroot c u)) (stepOld B c j (.inr u)) :=
  .inl (.inl ⟨u, rfl, rfl⟩)

theorem stepGraph_leg (e : OE B c) (i : ℕ) (hi : i < j) :
    (stepGraph B c j).Adj (stepAlong B c j e i) (stepAlong B c j e (i+1)) :=
  .inl (.inr ⟨e, i, hi, rfl, rfl⟩)

/-- One index per old nonroot for spokes; one per old edge and position for all leg edges. -/
def stepEdgeEmbedding : U ⊕ OE B c × Fin j ↪ (stepGraph B c j).edgeSet := by
  let f : U ⊕ OE B c × Fin j → (stepGraph B c j).edgeSet :=
    Sum.elim (fun u => ⟨s(stepTip B c j (colorOfNonroot c u), stepOld B c j (.inr u)), stepGraph_spoke ..⟩)
      (fun t => ⟨s(stepAlong B c j t.1 t.2.val, stepAlong B c j t.1 (t.2.val+1)), stepGraph_leg _ _ _ _ _ t.2.isLt⟩)
  refine ⟨f, ?_⟩
  let i : U ⊕ OE B c × Fin j ↪ (R ⊕ U) ⊕ OE B c × Fin j :=
    .sumMap Function.Embedding.inr (.refl _)
  have ht (u) : Sym2.map (stepIncl B c j) (f u).val = (apexEdgeEmbedding B c j (i u)).val := by
    rcases u with u | ⟨e, k⟩
    · rfl
    · change s(stepIncl B c j (stepAlong B c j e k), stepIncl B c j (stepAlong B c j e (k.val+1))) = _
      rw [stepIncl_along, stepIncl_along]; rfl
  intro u v h
  apply i.injective ((apexEdgeEmbedding B c j).injective (Subtype.ext ?_))
  rw [← ht, ← ht, h]

theorem stepEdgeEmbedding_surjective : Function.Surjective (stepEdgeEmbedding B c j) := by
  rintro ⟨s, hs⟩
  obtain ⟨⟨x,y⟩, rfl⟩ := Sym2.mk_surjective s
  change StepArc B c j x y ∨ StepArc B c j y x at hs
  rcases hs with (⟨u,rfl,rfl⟩ | ⟨e,i,hi,rfl,rfl⟩) | (⟨u,rfl,rfl⟩ | ⟨e,i,hi,rfl,rfl⟩)
  · exact ⟨.inl u, rfl⟩
  · exact ⟨.inr (e,⟨i,hi⟩), rfl⟩
  · exact ⟨.inl u, Subtype.ext Sym2.eq_swap⟩
  · exact ⟨.inr (e,⟨i,hi⟩), Subtype.ext Sym2.eq_swap⟩

noncomputable def stepEdgeEquiv : U ⊕ OE B c × Fin j ≃ (stepGraph B c j).edgeSet :=
  Equiv.ofBijective _ ⟨(stepEdgeEmbedding B c j).injective, stepEdgeEmbedding_surjective B c j⟩

theorem natCard_stepU [Finite R] [Finite U] (hc : ∀ {x y}, B.Adj x y → c x ≠ c y) :
    Nat.card (StepU B c j) = Nat.card U + (j-1)*Nat.card B.edgeSet := by
  simp only [StepU, Nat.card_sum, Nat.card_prod, Nat.card_fin, natCard_OE B c hc, mul_comm]

theorem natCard_stepEdge [Finite R] [Finite U] (hc : ∀ {x y}, B.Adj x y → c x ≠ c y) :
    Nat.card (stepGraph B c j).edgeSet = j * Nat.card B.edgeSet + Nat.card U := by
  rw [← Nat.card_congr (stepEdgeEquiv B c j), Nat.card_sum, Nat.card_prod, natCard_OE B c hc, Nat.card_fin]
  ring

end Erdos571
