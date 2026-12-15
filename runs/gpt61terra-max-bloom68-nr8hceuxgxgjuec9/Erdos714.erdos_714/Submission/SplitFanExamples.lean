import Submission.SplitFanPolynomial

/-!
# Split-fan definition: finite sanity checks

The canonical six-by-four `F₃` is `K₄,₄`-free, has exactly 21 edges,
and satisfies the formal induced-fan predicate.  Conversely, the complete
six-by-four relation contains a weak fan but no induced fan, illustrating why
`K₄,₄`-freeness is needed to turn a weak fan into an induced one.
All finite checks use kernel reduction (`decide`), not `native_decide`.
-/

open Finset

namespace Erdos714SplitFan

/-- Three all-incident columns and one column incident to the first three rows. -/
def canonicalF3 (a : Fin 6) (b : Fin 4) : Prop :=
  b.val < 3 ∨ (b.val = 3 ∧ a.val < 3)

/-- The canonical incidence matrix really is an induced `F₃`. -/
theorem canonicalF3_has_inducedF3 : HasInducedF3 canonicalF3 := by
  refine ⟨{0,1,2}, {3,4,5}, {0,1,2}, 3, ?_, ?_⟩
  · unfold FanFlag canonicalF3
    decide
  · unfold canonicalF3
    decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The canonical `F₃` itself does not contain a `K₄,₄`. -/
theorem canonicalF3_noK44 : NoBiclique 4 canonicalF3 := by
  unfold NoBiclique canonicalF3
  decide

/-- Its edge count is the expected `3*6 + 3 = 21`. -/
theorem canonicalF3_edgeCount : edgeCount canonicalF3 = 21 := by
  classical
  have hcnt : ((univ : Finset (Fin 6)).filter fun a ↦ a.val < 3).card = 3 := by
    have he : ((univ : Finset (Fin 6)).filter fun a ↦ a.val < 3) = {0,1,2} := by
      ext a
      fin_cases a <;> norm_num [Fin.ext_iff]
    rw [he]
    decide
  norm_num [edgeCount, columnDegree, commonRows, canonicalF3, Fin.sum_univ_succ, hcnt]

/-- The complete six-by-four relation. -/
def completeExample (_a : Fin 6) (_b : Fin 4) : Prop := True

/-- It contains a weak `F₃`. -/
theorem completeExample_has_fan : HasFan 3 completeExample := by
  refine ⟨{0,1,2}, {3,4,5}, {0,1,2}, 3, ?_⟩
  unfold FanFlag completeExample
  decide

/-- But it contains no induced `F₃`: no row misses the marked column. -/
theorem completeExample_no_inducedF3 : ¬ HasInducedF3 completeExample := by
  rintro ⟨R,S,J,z,hflag,hnon⟩
  have hS : S.card = 3 := hflag.2.1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact hnon a ha trivial

/-- The same complete relation does contain a `K₄,₄`. -/
theorem completeExample_has_K44 : ¬ NoBiclique 4 completeExample := by
  intro h
  apply h ({0,1,2,3} : Finset (Fin 6)) ({0,1,2,3} : Finset (Fin 4))
  · decide
  · decide
  · intro a ha b hb
    trivial

#print axioms canonicalF3_has_inducedF3
#print axioms canonicalF3_noK44
#print axioms canonicalF3_edgeCount
#print axioms completeExample_has_fan
#print axioms completeExample_no_inducedF3
#print axioms completeExample_has_K44

end Erdos714SplitFan
