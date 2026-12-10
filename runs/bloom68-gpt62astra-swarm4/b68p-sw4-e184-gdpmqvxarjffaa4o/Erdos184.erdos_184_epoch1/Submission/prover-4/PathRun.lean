import Submission.PathIF

/-! # Simple paths between successive cuts -/

namespace EG184

open SimpleGraph Equiv

universe u
variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

/-- At a good turn the next interval stays inside the current one, but omits the
current source. The shared endpoint is allowed in both intervals. -/
private theorem goodTurn_interval (D : RunData G) {e : D.E} (he : e ∉ D.cut) {x : V}
    (hx : x ∈ Set.uIcc (D.src (D.f e)) (D.dst (D.f e))) :
    x ∈ Set.uIcc (D.src e) (D.dst e) ∧ D.src e ≠ x := by
  have ho := D.orient e
  have hn := D.orient (D.f e)
  have hg := D.good e he
  rw [D.flip, D.flow] at hn
  rw [D.flow] at hx
  cases h : D.hi e <;> simp [h] at ho hn hg
  · rw [Set.uIcc_of_gt hn] at hx
    rw [Set.uIcc_of_lt ho]
    exact ⟨⟨hg.le.trans hx.1, hx.2⟩, (hg.trans_le hx.1).ne⟩
  · rw [Set.uIcc_of_lt hn] at hx
    rw [Set.uIcc_of_gt ho]
    exact ⟨⟨hx.1, hx.2.trans hg.le⟩, (hx.2.trans_lt hg).ne'⟩

/-- A path using edges `first` through `last`, including both. The support bound
is the induction invariant that lets us prepend another edge without revisiting a vertex. -/
private def BoundedRun (D : RunData G) (e : ℕ → D.E) (last first : ℕ) : Prop :=
  ∃ p : G.Walk (D.src (e first)) (D.dst (e last)),
    p.IsPath ∧ D.src (e first) ≠ D.dst (e last) ∧
      (∀ x ∈ p.support, x ∈ Set.uIcc (D.src (e first)) (D.dst (e first))) ∧
      ∀ z, z ∈ p.edgeSet ↔ ∃ j, first ≤ j ∧ j ≤ last ∧ s(D.src (e j), D.dst (e j)) = z

private theorem boundedRun_of_good (D : RunData G) (e : ℕ → D.E)
    (step : ∀ j, e (j + 1) = D.f (e j)) {first last : ℕ} (hle : first ≤ last)
    (good : ∀ j, first ≤ j → j < last → e j ∉ D.cut) : BoundedRun D e last first := by
  refine Nat.decreasingInduction' (P := BoundedRun D e last) ?_ hle ?_
  · intro k hkl hfk ih
    obtain ⟨p, hp, _, hb, hE⟩ := ih
    have bound {x : V} (hx : x ∈ p.support) :
        x ∈ Set.uIcc (D.src (e k)) (D.dst (e k)) ∧ D.src (e k) ≠ x := by
      apply goodTurn_interval D (good k hfk hkl)
      rw [← step k]
      exact hb x hx
    have link : D.src (e (k + 1)) = D.dst (e k) := (congrArg D.src (step k)).trans (D.flow _)
    have adj : G.Adj (D.src (e k)) (D.src (e (k + 1))) := by
      rw [link]
      exact D.adj _
    refine ⟨.cons adj p, (Walk.cons_isPath_iff _ _).2 ⟨hp, fun hx => (bound hx).2 rfl⟩,
      (bound p.end_mem_support).2, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Set.left_mem_uIcc
      · exact (bound hx).1
    · intro z
      rw [Walk.edgeSet_cons, Set.mem_insert_iff, hE, link]
      constructor
      · rintro (hz | ⟨j, hkj, hjl, hz⟩)
        · exact ⟨k, le_rfl, hkl.le, hz.symm⟩
        · exact ⟨j, Nat.le_trans (Nat.le_succ k) hkj, hjl, hz⟩
      · rintro ⟨j, hkj, hjl, hz⟩
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · exact Or.inl hz.symm
        · exact Or.inr ⟨j, hlt, hjl, hz⟩
  · refine ⟨(D.adj (e last)).toWalk, (D.adj _).isPath_toWalk, (D.adj _).ne, ?_, ?_⟩
    · intro x hx
      rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Set.left_mem_uIcc
      · exact Set.right_mem_uIcc
    · intro z
      rw [Walk.mem_edgeSet, Adj.edges_toWalk, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨last, le_rfl, le_rfl, rfl⟩
      · rintro ⟨j, hlj, hjl, hz⟩
        simpa only [le_antisymm hjl hlj] using hz.symm

/-- The run after cut `b` is a nonempty simple path, containing exactly the
edges at offsets `1, …, A.len b`. In particular the next cut edge is included. -/
theorem exists_runPath (D : RunData G) (A : Segs D.f D.cut) (b : D.cut) :
    ∃ p : G.Walk (D.dst b) (D.dst (A.nextCut b)),
      p.IsPath ∧ D.dst b ≠ D.dst (A.nextCut b) ∧
        ∀ z, z ∈ p.edgeSet ↔ ∃ j, 0 < j ∧ j ≤ A.len b ∧
          s(D.src ((D.f ^ j) (b : D.E)), D.dst ((D.f ^ j) (b : D.E))) = z := by
  let e (j : ℕ) : D.E := (D.f ^ j) (b : D.E)
  have step (j : ℕ) : e (j + 1) = D.f (e j) := by simp only [e, pow_succ', Perm.mul_apply]
  obtain ⟨p, hp, hne, _, hE⟩ := boundedRun_of_good D e step (first := 1) (A.pos b) (A.nocut b)
  have hs : D.src (e 1) = D.dst b := by simpa only [e, pow_one] using D.flow (b : D.E)
  have hf : D.dst (e (A.len b)) = D.dst (A.nextCut b) := congrArg D.dst (A.finish b)
  refine ⟨p.copy hs hf, (Walk.isPath_copy _ _ _).2 hp, ?_, ?_⟩
  · simpa only [hs, hf] using hne
  · intro z
    rw [Walk.edgeSet_copy]
    exact hE z

end EG184
