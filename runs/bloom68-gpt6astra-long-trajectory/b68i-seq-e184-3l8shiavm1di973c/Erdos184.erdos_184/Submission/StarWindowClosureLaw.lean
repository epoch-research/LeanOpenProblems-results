import Submission.StarWindowClosureLawPhysical

/-!
# Unconditional corrected local S* existence

No bridge, adaptive kernel, HP law, marginal, or cycle conclusion is an input.
The finite law is constructed from the original-reference local contract and
actual outside paths. Empty terminal/path systems consume nothing.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowClosureLaw
open SimpleGraph StarWindowRouting StarWindowLocal StarWindowBridge FiniteLaw
variable {V A I : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable [Fintype I] [DecidableEq I]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {G : SimpleGraph A} [DecidableRel G.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}
variable (C : GraphCopy R G) (P : PathSystem G I)

/-- The nonempty construction starts with graph/mask/numeric data only. -/
def nonemptyLaw [Nonempty I] (h : LocalData R J T D N d gamma g k)
    (O : Outside (T := T) (D := D) C P) : LocalLawAPI (J := J) C P T D N d g k := by
  let Q := reservoirs h
  let L := hpLaw Q (endpointEquiv C P O) P.matching h
  refine {
    law := (L.physicalLaw h).map (outcome C P O L h)
    supported := ?_
    marginal := ?_ }
  · intro o ho
    obtain ⟨z, rfl, _⟩ := (L.physicalLaw h).map_pos_iff (outcome C P O L h) o |>.mp ho
    exact outcome_valid C P O L h z
  · intro a b _
    rw [prob_map]
    exact L.physical_marginal h a b

/-- No terminal, no bridge, no connector, no cycle. -/
def emptyLaw [IsEmpty I] : LocalLawAPI (J := J) C P T D N d g k where
  law := Distribution.pointMass (⊥,⊥)
  supported := by
    intro o ho
    have he : o = (⊥,⊥) := by
      by_contra hn
      simp only [Distribution.pointMass, if_neg hn] at ho
      exact (lt_irrefl _ ho)
    subst o
    refine ⟨?_, fun _ => rfl, ?_, bot_le, ?_, ?_⟩
    · intro hi
      exact (isEmptyElim (Classical.choice hi) : False).elim
    · intro edge
      simp
    · intro a b hab
      exact hab.elim
    · intro a
      simp
  marginal := by
    intro a b _
    simpa only [Distribution.prob_pointMass, SimpleGraph.bot_adj, if_false] using
      edgeRate_nonneg R T N d g k a b

/-- Stable consumer kernel, with the empty case handled before any HP draw. -/
def localLaw (h : LocalData R J T D N d gamma g k)
    (O : Outside (T := T) (D := D) C P) : LocalLawAPI (J := J) C P T D N d g k := by
  by_cases hi : Nonempty I
  · letI := hi
    exact nonemptyLaw C P h O
  · letI : IsEmpty I := not_nonempty_iff.mp hi
    exact emptyLaw C P

/-- Corrected local S*: unconditional at its graph/analytic/numeric contract. -/
theorem exists_local_law (h : LocalData R J T D N d gamma g k)
    (O : Outside (T := T) (D := D) C P) :
    Nonempty (LocalLawAPI (J := J) C P T D N d g k) := ⟨localLaw C P h O⟩

/-- Expanded finite-law theorem: physical cycle outcomes, unused active-reference
connectors avoiding the whole D, and exact pre-HP inclusion bounds. -/
theorem exists_actual_cycle_law (h : LocalData R J T D N d gamma g k)
    (O : Outside (T := T) (D := D) C P) :
    ∃ μ : Distribution (ClosureOutcome G V),
      (∀ o, 0 < μ.weight o → ClosureValid (J := J) C P D o) ∧
      ∀ a b, R.Adj a b → μ.prob (fun o => o.2.Adj a b) ≤ edgeRate R T N d g k a b :=
  ⟨(localLaw C P h O).law, (localLaw C P h O).supported, (localLaw C P h O).marginal⟩

end StarWindowClosureLaw
