import Submission.StepDefs

/-! # Invariants of the rooted apex step and root powers -/

open SimpleGraph

namespace Erdos571

variable {R U : Type*}

section Step

variable (B : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (j : ℕ)

/-- Color a leg by the parity of its position from its false-colored endpoint.
Each used tip gets the opposite color from the old nonroots on its spokes. -/
def stepColor : StepV B c j → Bool
  | .inl (.inl r) => c (.inl r) && j.testBit 0
  | .inl (.inr b) => !(b.val && j.testBit 0)
  | .inr (.inl u) => c (.inr u) && j.testBit 0
  | .inr (.inr (_, k)) => (k.val + 1).testBit 0

@[simp] theorem stepColor_old (v : R ⊕ U) :
    stepColor B c j (stepOld B c j v) = (c v && j.testBit 0) := by
  cases v <;> rfl

@[simp] theorem stepColor_tip (b : UsedColor c) :
    stepColor B c j (stepTip B c j b) = !(b.val && j.testBit 0) := rfl

/-- The color formula includes both endpoints of a positive-length leg. -/
theorem stepColor_along (e : OE B c) (hj : 0 < j) {i : ℕ} (hi : i ≤ j) :
    stepColor B c j (stepAlong B c j e i) = i.testBit 0 := by
  rcases hi.eq_or_lt with rfl | hlt
  · rw [stepAlong_last B c _ e hj, stepColor_old, e.prop.2.1, Bool.true_and]
  · cases i with
    | zero => simp [e.prop.1]
    | succ i =>
      rw [stepAlong_interior B c j e (Nat.zero_lt_succ i) hlt]
      rfl

theorem stepColor_proper (hj : 0 < j) {x y : StepV B c j}
    (h : (stepGraph B c j).Adj x y) : stepColor B c j x ≠ stepColor B c j y := by
  have arc {a b} (hab : StepArc B c j a b) : stepColor B c j a ≠ stepColor B c j b := by
    rcases hab with ⟨u, rfl, rfl⟩ | ⟨e, i, hi, rfl, rfl⟩
    · exact Bool.not_ne_self _
    · rw [stepColor_along B c j e hj hi.le, stepColor_along B c j e hj hi]
      simp only [ne_eq, Nat.testBit_zero, decide_eq_decide]
      omega
  exact h.elim arc fun h' => (arc h').symm

/-- A leg with both ends of one of its edges in the new root set must have
length one and come from an original root-root edge. Spokes end at nonroots. -/
theorem stepGraph_no_rootEdges (hind : ∀ x y : R, ¬ B.Adj (.inl x) (.inl y)) (hj : 0 < j) :
    ∀ x y : StepR c, ¬ (stepGraph B c j).Adj (.inl x) (.inl y) := by
  have oldRoot {v : R ⊕ U} {x : StepR c} (h : Sum.inl x = stepOld B c j v) :
      ∃ r : R, v = .inl r := by
    cases v with
    | inl r => exact ⟨r, rfl⟩
    | inr u => exact (Sum.inl_ne_inr h).elim
  have noArc (x y : StepR c) : ¬ StepArc B c j (.inl x) (.inl y) := by
    rintro (⟨u, _, hy⟩ | ⟨e, i, hi, hx, hy⟩)
    · exact Sum.inl_ne_inr hy
    · rcases Nat.eq_zero_or_pos i with rfl | hp
      · rcases (show 1 ≤ j from hj).eq_or_lt with rfl | hlt
        · obtain ⟨r, hr⟩ := oldRoot hx
          obtain ⟨s, hs⟩ := oldRoot hy
          exact hind r s (by simpa only [hr, hs] using e.prop.2.2)
        · rw [stepAlong_interior B c j e Nat.zero_lt_one hlt] at hy
          exact Sum.inl_ne_inr hy
      · rw [stepAlong_interior B c j e hp hi] at hx
        exact Sum.inl_ne_inr hx
  exact fun x y h => h.elim (noArc x y) (noArc y x)

/-- From the first old endpoint one can reach every position along its leg. -/
theorem stepGraph_reachable_along (e : OE B c) {i : ℕ} (hi : i ≤ j) :
    (stepGraph B c j).Reachable (stepOld B c j e.val.1) (stepAlong B c j e i) := by
  induction i with
  | zero => exact .rfl
  | succ i ih => exact (ih (Nat.le_of_lt hi)).trans (stepGraph_leg B c j e i hi).reachable

theorem stepGraph_connected (hB : B.Connected) (hc : ∀ {x y}, B.Adj x y → c x ≠ c y)
    (hj : 0 < j) : (stepGraph B c j).Connected := by
  have endpoints (e : OE B c) :
      (stepGraph B c j).Reachable (stepOld B c j e.val.1) (stepOld B c j e.val.2) := by
    simpa only [stepAlong_last B c j e hj] using stepGraph_reachable_along B c j e (le_refl j)
  have edge {x y} (h : B.Adj x y) :
      (stepGraph B c j).Reachable (stepOld B c j x) (stepOld B c j y) := by
    cases hx : c x <;> cases hy : c y
    · exact (hc h (hx.trans hy.symm)).elim
    · exact endpoints ⟨(x, y), hx, hy, h⟩
    · exact (endpoints ⟨(y, x), hy, hx, h.symm⟩).symm
    · exact (hc h (hx.trans hy.symm)).elim
  have old (v w : R ⊕ U) : (stepGraph B c j).Reachable (stepOld B c j v) (stepOld B c j w) := by
    obtain ⟨p⟩ := hB v w
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (edge h).trans ih
  obtain ⟨v⟩ := hB.nonempty
  refine (connected_iff_exists_forall_reachable _).mpr ⟨stepOld B c j v, ?_⟩
  rintro ((r | ⟨b, u, rfl⟩) | (u | ⟨e, k⟩))
  · exact old v (.inl r)
  · exact (old v (.inr u)).trans (stepGraph_spoke B c j u).symm.reachable
  · exact old v (.inr u)
  · have hk : k.val + 1 < j := by have := k.isLt; omega
    have h := stepGraph_reachable_along B c j e hk.le
    rw [stepAlong_interior B c j e (Nat.zero_lt_succ _) hk] at h
    exact (old v e.val.1).trans h

end Step

section Power

variable {I : Type*}

/-- All copies are connected to the same root. -/
theorem rootPower_connected [Nonempty I] [Nonempty R] (B : SimpleGraph (R ⊕ U)) (hB : B.Connected) :
    (rootPower B I).Connected := by
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have reach (i : I) (v : R ⊕ U) : (rootPower B I).Reachable (.inl r) (powIn i v) := by
    let f : B →g rootPower B I := ⟨powIn i, fun {x y} h => (rootPower_adj_powIn B i x y).2 h⟩
    exact (hB (.inl r) v).map f
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl r, ?_⟩
  rintro (s | ⟨i, u⟩)
  · exact reach i₀ (.inl s)
  · exact reach i (.inr u)

/-- Folding preserves edges, so pulling back a proper coloring needs no
nonemptiness or connectivity assumptions. -/
theorem rootPower_color (B : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool)
    (hc : ∀ {x y}, B.Adj x y → c x ≠ c y) {x y : PowVert R U I} (h : (rootPower B I).Adj x y) :
    (c ∘ powFold) x ≠ (c ∘ powFold) y := hc h.1

end Power

end Erdos571
