import Submission.Protocol

/-!
# A branch clock for the ticket protocol

A round consists of a phase and a branch, ordered lexicographically. Thus every
phase offers every branch for testing; no coding of branches into ordinals is
needed. Heights form the initial ordinal of `θ = 𝔠⁺`, while phases form the
initial ordinal of `θ⁺`. Only the latter's cofinality is needed for the timing
bounds. Both orders and all the function spaces live in `Type 0`.
-/

namespace Erdos595.Protocol
open Cardinal Set
noncomputable section

private abbrev θ : Cardinal.{0} := Order.succ 𝔠
private abbrev Height : Type := θ.ord.ToType
private abbrev Phase : Type := (Order.succ θ).ord.ToType

private theorem card_height : #Height = θ := mk_ord_toType _

private theorem card_earlier (i : Height) : #(Iio i) ≤ 𝔠 := by
  apply Order.lt_succ_iff.mp
  exact (mk_Iio_lt i (by simp [Height])).trans_eq card_height

private theorem phase_cof : θ < Order.cof Phase := by
  have hr := isRegular_succ (aleph0_le_continuum.trans (Order.le_succ 𝔠) : ℵ₀ ≤ θ)
  change θ < Order.cof (Order.succ θ).ord.ToType
  rw [Ordinal.cof_toType, hr.cof_ord]
  exact Order.lt_succ _

/-- Any family of at most `θ` phases has a strict upper bound, including the empty family. -/
private theorem exists_higher {X : Type} (small : #X ≤ θ) (f : X → Phase) :
    ∃ p : Phase, ∀ x, f x < p := by
  have h : ¬ IsCofinal (range f) := fun hc =>
    (small.trans_lt phase_cof).not_ge ((Order.cof_le hc).trans mk_range_le)
  obtain ⟨p, hp⟩ := not_isCofinal_iff.mp h
  exact ⟨p, fun x => hp _ (mem_range_self x)⟩

private structure Branch where
  entry : Height → Phase

/-- The role at height `i` records its branch up to and including `i`. -/
private structure Node where
  height : Height
  history : Iic height → Phase

private def nodeAt (b : Branch) (i : Height) : Node :=
  ⟨i, fun k => b.entry k.1⟩

private def birthPhase (v : Node) : Phase := v.history ⟨v.height, mem_Iic.mpr le_rfl⟩

private def ancestor (v : Node) (i : Iio v.height) : Node :=
  ⟨i.1, fun k => v.history ⟨k.1, mem_Iic.mpr ((mem_Iic.mp k.2).trans (mem_Iio.mp i.2).le)⟩⟩

private def precedes (u v : Node) : Prop := u ∈ range (ancestor v)

private theorem precedes_wf : WellFounded precedes := by
  apply (InvImage.wf Node.height wellFounded_lt).mono
  rintro _ v ⟨i, rfl⟩
  exact mem_Iio.mp i.2

private theorem small_predecessors (v : Node) : # {u // precedes u v} ≤ 𝔠 :=
  (mk_range_le (f := ancestor v)).trans (card_earlier v.height)

private theorem precedes_nodeAt (b : Branch) {i j : Height} (h : i < j) :
    precedes (nodeAt b i) (nodeAt b j) := ⟨⟨i, h⟩, rfl⟩

private abbrev Round : Type := Phase ×ₗ Branch

private def born (v : Node) : Round :=
  toLex (birthPhase v, ⟨fun _ => birthPhase v⟩)

private def scheduled (a : Round) : Set Node := range (nodeAt (ofLex a).2)

private theorem large_schedule (a : Round) : 𝔠 < #(scheduled a) := by
  have hi : Function.Injective (nodeAt (ofLex a).2) := fun _ _ h => congrArg Node.height h
  rw [scheduled, mk_range_eq _ hi, card_height]
  exact Order.lt_succ _

/-- Extend the branch at `j` past the bounds of all its strictly earlier nodes.
At a limit height this step uses only entries at indices strictly below `j`. -/
private theorem exists_spaced (g : Node → Phase) :
    ∃ b : Branch, ∀ i j, i < j → g (nodeAt b i) < b.entry j := by
  let earlierNode (j : Height) (past : Iio j → Phase) (i : Iio j) : Node :=
    ⟨i.1, fun k => past ⟨k.1, mem_Iio.mpr ((mem_Iic.mp k.2).trans_lt (mem_Iio.mp i.2))⟩⟩
  have step (j : Height) (past : Iio j → Phase) :
      ∃ p : Phase, ∀ i : Iio j, g (earlierNode j past i) < p :=
    exists_higher ((card_earlier j).trans (Order.le_succ 𝔠)) _
  let f : Height → Phase := wellFounded_lt.fix (C := fun _ : Height => Phase)
    (fun j ih => (step j (fun i => ih i.1 (mem_Iio.mp i.2))).choose)
  have unfold_f (j : Height) : f j = (step j (fun i => f i.1)).choose :=
    wellFounded_lt.fix_eq _ _
  refine ⟨⟨f⟩, ?_⟩
  intro i j hij
  change g (nodeAt ⟨f⟩ i) < f j
  rw [unfold_f j]
  exact (step j (fun k => f k.1)).choose_spec ⟨i, mem_Iio.mpr hij⟩

private def makeFrame [LinearOrder Branch] : Frame Round Node where
  birth := born
  schedule := scheduled
  pref := precedes
  wf := precedes_wf
  smallPred := small_predecessors
  late := by
    intro w hw
    have bounded (v : Node) :
        ∃ p : Phase, ∀ j : {i // w i = some v}, (ofLex j.1).1 < p :=
      exists_higher ((hw v).trans (Order.le_succ 𝔠)) _
    let g (v : Node) := max (birthPhase v) (bounded v).choose
    have win_lt {v : Node} {j : Round} (hj : w j = some v) : (ofLex j).1 < g v :=
      lt_max_of_lt_right ((bounded v).choose_spec ⟨j, hj⟩)
    obtain ⟨b, hb⟩ := exists_spaced g
    obtain ⟨p, hp⟩ := exists_higher card_height.le (fun i => g (nodeAt b i))
    let a : Round := toLex (p, b)
    refine ⟨a, large_schedule a, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      constructor
      · exact Prod.Lex.le_iff.mpr (.inl ((le_max_left _ _).trans_lt (hp i)))
      · intro hv
        exact (lt_irrefl p) ((win_lt hv).trans (hp i))
    · have pair (i j : Height) (h : i < j) :
          precedes (nodeAt b i) (nodeAt b j) ∧
          ∀ k, w k = some (nodeAt b i) → k < born (nodeAt b j) :=
        ⟨precedes_nodeAt b h, fun k hk => Prod.Lex.lt_iff.mpr
          (.inl ((win_lt hk).trans (hb i j h)))⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
      rcases lt_trichotomy i j with hij | hij | hji
      · exact Or.inl (pair i j hij)
      · exact (ne (congrArg (nodeAt b) hij)).elim
      · exact Or.inr (pair j i hji)

/-- A well-ordered clock with continuum-small predecessor sets and a late
separated schedule for every play with continuum-small win fibers. -/
theorem exists_frame : ∃ (I R : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
    Nonempty (Frame I R) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT Branch
  exact ⟨Round, Node, inferInstance, inferInstance, ⟨makeFrame⟩⟩

end
end Erdos595.Protocol
