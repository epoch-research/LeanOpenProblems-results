import Submission.E101.Field.PeriodsColumns

/-! # Short walks and the converse period test

Only the spokes to a radius-two fan must be short, and they may lie in
the *uncut input*. We do not assume that an arbitrary comparison graph
has a short cycle basis.
-/
namespace E101.Periods
open Critical Gauge
noncomputable section
variable {W S : Type*} {K : Subfield ℝ} {E : Edges W} {u v : W → ℝ}

/-- Telescope the **same wire** scales at successive visits. -/
theorem Normalized.closedIn (h : Normalized K E v u) (hu : ∀ i, u i ≠ 0) : ClosedIn K E v := by
  intro n c H
  have hc := K.prod_mem (t := Finset.univ) (fun e _ => h (H e))
  have hrotate : (∏ e, u (c.target e)) = ∏ e, u (c.wire e) := Equiv.prod_comp (finRotate n) (u ∘ c.wire)
  have ne : (∏ e, u (c.wire e)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hu _
  change (∏ e, gain v (c.wire e) (c.target e) (c.third e)) ∈ K
  simpa only [coeff,Finset.prod_div_distrib,Finset.prod_mul_distrib,hrotate,mul_div_cancel_right₀ _ ne] using hc

theorem critical_iff_scale [Countable W] (D : Drawing W S) :
    (∀ {n} (c : ComparisonCycle W n), D.CycleOn c → IsAlgebraic ℚ (c.period D.v)) ↔ Nonempty (Scale k₀ D) := by
  obtain ⟨r,hr⟩ := Countable.exists_injective_nat W
  exact ⟨fun h => ⟨Scale.ofCritical D ⟨r,hr⟩ h⟩, fun ⟨N⟩ => (closedIn_iff D).1 (N.normalized.closedIn fun i => (N.pos i).ne')⟩

/-- Paths from one hub in the parent to each *used* fan wire, not an
algebraicity or path-coherence assumption on individual spokes. The unit
of an unused wire defaults to one. -/
theorem radius_two_fan (D : Drawing W S) (keep : Set S) (a : W)
    (fan : ∀ p ∈ keep, ∀ j, ∃ q : Path W, Path.On (drawingEdges D) a q (D.wire p j) ∧ q.length ≤ 2)
    (short : ∀ {n}, n ≤ 5 → ∀ c : ComparisonCycle W n, D.CycleOn c → c.period D.v ∈ K) :
    Nonempty (Scale K (D.restrict keep)) ∧ ClosedIn K (drawingEdges (D.restrict keep)) D.v := by
  classical
  let spoke (i : W) (p : Path W) := Path.On (drawingEdges D) a p i ∧ p.length ≤ 2
  let P (i : W) := if h : ∃ p, spoke i p then h.choose else []
  have good {i : W} (h : ∃ p, spoke i p) : spoke i (P i) := by simpa only [P,dif_pos h] using h.choose_spec
  let U (i : W) := |(P i).weight D.v|
  have pos (i) : 0 < U i := by
    by_cases h : ∃ p, spoke i p
    · exact abs_pos.mpr ((good h).1.weight_ne (rowEdges_regular D.transverse))
    · simp [U,P,h]
  have norm : Normalized K (drawingEdges (D.restrict keep)) D.v U := by
    rintro i j k ⟨p,b,c,d,hbc,hbd,hcd,rfl,rfl,rfl⟩
    have hb := good (i := D.wire p.val b) (fan p p.property b)
    have hc := good (i := D.wire p.val c) (fan p p.property c)
    apply normalized_of_paths hb.1 hc.1 (Scale.rowEdge p.val hbc hbd hcd) (rowEdges_symm _)
    intro n hn
    exact short (hn.trans (by have := hb.2; have := hc.2; omega))
  exact ⟨⟨⟨U,pos,norm⟩⟩,norm.closedIn fun i => (pos i).ne'⟩

end
end E101.Periods
