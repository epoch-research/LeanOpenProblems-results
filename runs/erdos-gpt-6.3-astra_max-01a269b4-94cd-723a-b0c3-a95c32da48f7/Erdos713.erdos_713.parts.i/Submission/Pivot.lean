import Submission.Tracks

namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V} {r : Route V} {k : ℕ}

/-- If the boundary is independent after conditioning on `T`, some interior
position or box must already have rank zero over the boundary. -/
lemma find_pivot (R : Room G d) (hz : d {L,M} = 0) (hLM : L ≠ M)
    (hk : 0 < k) (hn : r.Neat G L M k) (T : Finset V) (hg : NoGrid G (relD d T))
    (hx : 0 < relD d T {r.p 0}) (hy : 0 < relD d T {r.p k})
    (hc : ∀ c ∈ r.colors k, 0 < relD d T {c})
    (he : relD d T (r.boundary k) = relD d T {r.p 0} + relD d T {r.p k} + relD d T (r.colors k)) :
    r.Pivot d k := by
  by_contra hp
  have D := R.rel T
  have hz' : relD d T {L,M} = 0 := by dcalc [R.null_union hz T]
  obtain ⟨f, hf, hL, hM⟩ := R.copyLM (r.boundary k) T hz
  have fx : (r.map f).p 0 = r.p 0 := hf.fix _ (by simp [Route.boundary])
  have fy : (r.map f).p k = r.p k := hf.fix _ (by simp [Route.boundary])
  have cs : r.colors k ⊆ r.boundary k := by unfold Route.boundary; dsub
  have fc : (r.map f).colors k = r.colors k := (r.map_colors k f).trans (hf.fix_image cs)
  -- Without a pivot, freshness keeps every non-endpoint free over T
  -- together with any part of the boundary.
  have free (w : V) (hw : w ∈ (r.map f).body k) :
      w = r.p 0 ∨ w = r.p k ∨
      ∀ A ⊆ r.boundary k, relD d T A < relD d T (insert w A) := by
    rw [Route.map_body] at hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    rcases ((R.rel (r.boundary k)).nn {v}).eq_or_lt with e | pos
    · rcases Route.mem_body.mp hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact .inl fx
        rcases hi.eq_or_lt with rfl | hik
        · exact .inr (.inl fy)
        · exact (hp (.inl ⟨i, hi0, hik, e.symm⟩)).elim
      · exact (hp (.inr ⟨i, hi, e.symm⟩)).elim
    · refine .inr (.inr ?_)
      intro A hA
      dcalc [pos, hf.fresh1 v, D.dr1 (f v) hA]
  refine hg L M hLM hz' k hk (r.map f) (hn.map hf.toReplica hL hM) ?_ ?_
  · unfold Route.boundary at he
    have pair := D.sub {r.p 0, r.p k} (r.colors k)
    constructor
    · rwa [fc]
    · rw [fc]
      intro w hw
      rcases free w hw with rfl | rfl | h
      · dcalc [hx, he, D.add1 (r.p k) (insert (r.p 0) (r.colors k))]
      · dcalc [hy, he, D.add1 (r.p 0) (insert (r.p k) (r.colors k))]
      · exact h _ cs
    · rw [fx]
      intro w hw hne
      rcases free w hw with e | rfl | h
      · exact (hne e).elim
      · dcalc [hy, he, pair]
      · exact h _ (by unfold Route.boundary; dsub)
    · rw [fy]
      intro w hw hne
      rcases free w hw with rfl | e | h
      · dcalc [hx, he, pair]
      · exact (hne e).elim
      · exact h _ (by unfold Route.boundary; dsub)
  · simpa only [Route.boundary, fx, fy, fc] using he

end EP713
