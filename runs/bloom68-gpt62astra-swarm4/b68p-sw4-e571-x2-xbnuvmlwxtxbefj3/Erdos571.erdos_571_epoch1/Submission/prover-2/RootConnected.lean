import Submission.RootTemplate

/-! Connectivity of the rooted powers after replacing edges by corridors and adding guards. -/

namespace Erdos571.RootTemplate

open SimpleGraph

variable (P : RootTemplate)

/-- The copy of an old power vertex in the grown power, preserving the wing of each nonroot. -/
private def oldInPower (k : ℕ) {t : ℕ} : P.V t → P.NextR ⊕ Fin t × P.NextU k
  | .inl r => .inl (.inr r)
  | .inr (i, u) => .inr (i, .inl u)

private theorem oldInPower_wing {k t : ℕ} (i : Fin t) (v : P.R ⊕ P.U) :
    oldInPower P k (wing i v) = wing i (P.old v) := by
  cases v <;> rfl

private theorem labelled_adj {t : ℕ} (i : Fin t) (e : P.E) :
    (P.graph t).Adj (wing i (P.l e)) (wing i (P.h e)) := by
  refine ⟨?_, Or.inl ⟨i, e, rfl, rfl⟩⟩
  intro heq
  simpa [P.side_l, P.side_h] using congrArg (P.color (t := t)) heq

/-- The unoriented ends are adjacent, whichever way the new side function orients them. -/
private theorem ends_adj {k t : ℕ} (law : P.NextLaws k) (i : Fin t) (d : P.NextE k) :
    ((P.grow k law).graph t).Adj (wing i (P.fstEnd d)) (wing i (P.sndEnd d)) := by
  have h := labelled_adj (P.grow k law) i d
  change ((P.grow k law).graph t).Adj (wing i (P.nextL k d)) (wing i (P.nextH k d)) at h
  cases hs : P.nextSide k (P.fstEnd d) with
  | false => simpa [nextL, nextH, hs] using h
  | true => simpa [nextL, nextH, hs] using h.symm

/-- Each prefix of a corridor reaches its last vertex from the old low endpoint. -/
private theorem segment_reachable {k t : ℕ} (law : P.NextLaws k) (i : Fin t) (e : P.E)
    (j : Fin (k + 1)) : ((P.grow k law).graph t).Reachable
      (oldInPower P k (wing i (P.l e))) (wing i (P.segVert e j)) := by
  rw [oldInPower_wing]
  induction j using Fin.induction with
  | zero => exact Reachable.rfl
  | succ j ih => exact ih.trans (ends_adj P law i (.inr (e, j))).reachable

private theorem endpoints_reachable {k t : ℕ} (hk : 1 ≤ k) (law : P.NextLaws k) (i : Fin t)
    (e : P.E) : ((P.grow k law).graph t).Reachable
      (oldInPower P k (wing i (P.l e))) (oldInPower P k (wing i (P.h e))) := by
  have h := segment_reachable P law i e (Fin.last k)
  simp [segVert, Nat.ne_of_gt hk] at h
  rw [oldInPower_wing P i (P.h e)]
  exact h

/-- Replace every edge of an old walk by its corridor (reversed when necessary). -/
private theorem lift_reachable {k t : ℕ} (hk : 1 ≤ k) (law : P.NextLaws k) {v w : P.V t}
    (h : (P.graph t).Reachable v w) :
    ((P.grow k law).graph t).Reachable (oldInPower P k v) (oldInPower P k w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons h _ ih =>
    refine Reachable.trans ?_ ih
    rcases h.2 with ⟨i, e, rfl, rfl⟩ | ⟨i, e, rfl, rfl⟩
    · exact endpoints_reachable P hk law i e
    · exact (endpoints_reachable P hk law i e).symm

/-- Guards have an old neighbor and corridor interiors are reached by a corridor prefix. -/
private theorem reachable_from_old {k t : ℕ} (law : P.NextLaws k) (ht : 1 ≤ t) (both : P.Both)
    (z : (P.grow k law).V t) :
    ∃ v : P.V t, ((P.grow k law).graph t).Reachable (oldInPower P k v) z := by
  rcases z with (s | r) | ⟨i, u | ⟨e, m⟩⟩
  · obtain ⟨u, hu⟩ := both s
    let i : Fin t := ⟨0, ht⟩
    refine ⟨.inr (i, u), ?_⟩
    have h := ends_adj P law i (.inl u)
    change ((P.grow k law).graph t).Adj (.inl (.inl (P.side (.inr u))))
      (oldInPower P k (.inr (i, u))) at h
    rw [hu] at h
    exact h.symm.reachable
  · exact ⟨.inl r, .rfl⟩
  · exact ⟨.inr (i, u), .rfl⟩
  · refine ⟨wing i (P.l e), ?_⟩
    have hm : m.val + 1 < k := by have := m.isLt; omega
    let j : Fin (k + 1) := ⟨m.val + 1, by omega⟩
    have hj : P.segVert e j = P.mid e m := by simp [segVert, j, Nat.ne_of_lt hm]
    have h := segment_reachable P law i e j
    rw [hj] at h
    exact h

/-- For positive corridor length and at least one wing, growth preserves connectivity. -/
theorem grow_connected (P : RootTemplate) (k : ℕ) (hk : 1 ≤ k) (law : P.NextLaws k)
    (t : ℕ) (ht : 1 ≤ t) (both : P.Both) (conn : (P.graph t).Connected) :
    ((P.grow k law).graph t).Connected := by
  obtain ⟨b, hb⟩ := (connected_iff_exists_forall_reachable _).1 conn
  refine (connected_iff_exists_forall_reachable _).2 ⟨oldInPower P k b, fun z => ?_⟩
  obtain ⟨v, hv⟩ := reachable_from_old P law ht both z
  exact (lift_reachable P hk law (hb v)).trans hv

end Erdos571.RootTemplate
