import Submission.Balls
import Submission.Layers
import Submission.Repair

/-! # A slow budget forcing finite chromatic number -/

open Filter

namespace E74

/-- The inverse-threshold budget stays at most `k` up through `B k`, even when
`B` grows arbitrarily fast. Only finitely many thresholds can keep it below any
fixed value, so it tends to infinity. -/
private theorem exists_slow_budget (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ k n, n ≤ B k → f n ≤ k := by
  let M (k : ℕ) := max k (B k)
  have hex (n : ℕ) : ∃ k, n ≤ M k := ⟨n, le_max_left _ _⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro q
    let m := (Finset.range q).sup M
    refine ⟨m + 1, fun n hn => ?_⟩
    by_contra! hh
    have hz : M (f n) ≤ m := Finset.le_sup (f := M) (Finset.mem_range.mpr hh)
    have hs : n ≤ M (f n) := Nat.find_spec (hex n)
    omega
  · intro k n hn
    exact Nat.find_min' (hex n) (hn.trans (le_max_right _ _))

universe u

/-- For this one divergent budget, all graphs satisfying the local repair
condition are finitely colorable. At threshold `k`, a finite witness tree gives
a single repair, tested on walks long enough to color a shell at this scale. -/
theorem exists_obstructing_budget :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ {V : Type u} (G : SimpleGraph V),
      (∀ t : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f t.card ∧
        BipOn (G.deleteEdges (E : Set (Sym2 V))) (t : Set V)) → G.chromaticNumber ≠ ⊤ := by
  obtain ⟨f, hf, hslow⟩ := exists_slow_budget (fun k => repairBound k (layerLimit ballBound k))
  refine ⟨f, hf, ?_⟩
  intro V G h
  apply SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
  apply colorable_of_scales G ballBound bipOn_near
  intro k
  apply repair_to_shortEven
  intro t ht
  obtain ⟨E, hE, hc⟩ := h t
  exact ⟨E, hE.trans (hslow k t.card ht), hc⟩

end E74
