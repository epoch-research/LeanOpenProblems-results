import FormalConjecturesUtil

/-! Rooted odd-walk layers. Level zero marks components admitting no odd closed walk. -/
namespace Erdos74
variable {V : Type*} {G : SimpleGraph V} {u v : V}

noncomputable def rootLevel (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact if h : ∃ n, ∃ p : G.Walk v v, Odd p.length ∧ p.length = n then Nat.find h else 0

theorem rootLevel_le_length (p : G.Walk v v) (hp : Odd p.length) :
    rootLevel G v ≤ p.length := by
  classical
  have h : ∃ n, ∃ q : G.Walk v v, Odd q.length ∧ q.length = n := ⟨_, p, hp, rfl⟩
  rw [rootLevel, dif_pos h]
  exact Nat.find_min' h ⟨p, hp, rfl⟩

theorem exists_loop_of_rootLevel_ne_zero (hv : rootLevel G v ≠ 0) :
    ∃ p : G.Walk v v, Odd p.length ∧ p.length = rootLevel G v := by
  classical
  unfold rootLevel at *
  split at hv
  · rename_i h
    rw [dif_pos h]
    exact Nat.find_spec h
  · contradiction

theorem rootLevel_eq_zero_iff : rootLevel G v = 0 ↔ ∀ p : G.Walk v v, ¬Odd p.length := by
  classical
  unfold rootLevel
  split
  · rename_i h
    obtain ⟨p, ho, hp⟩ := Nat.find_spec h
    constructor
    · intro hz
      rw [hz] at hp
      simp [hp] at ho
    · intro hall
      exact False.elim (hall p ho)
  · rename_i h
    refine ⟨fun _ p hp ↦ h ⟨_, p, hp, rfl⟩, fun _ ↦ rfl⟩

private lemma lift_odd_loop_across_adj (h : G.Adj u v) (p : G.Walk v v) (hp : Odd p.length) :
    ∃ q : G.Walk u u, Odd q.length ∧ q.length = p.length + 2 := by
  let q : G.Walk u u := (p.concat h.symm).cons h
  have hl : q.length = p.length + 2 := by simp [q, Nat.add_assoc]
  refine ⟨q, ?_, hl⟩
  obtain ⟨k, hk⟩ := hp
  exact ⟨k + 1, by omega⟩

theorem rootLevel_zero_iff_of_adj (h : G.Adj u v) :
    rootLevel G u = 0 ↔ rootLevel G v = 0 := by
  have oneWay {x y : V} (hxy : G.Adj x y) (hx : rootLevel G x = 0) : rootLevel G y = 0 := by
    refine rootLevel_eq_zero_iff.mpr fun p hp ↦ ?_
    obtain ⟨q, hq, _⟩ := lift_odd_loop_across_adj hxy p hp
    exact rootLevel_eq_zero_iff.mp hx q hq
  exact ⟨oneWay h, oneWay h.symm⟩

theorem rootLevel_le_of_adj (h : G.Adj u v) : rootLevel G u ≤ rootLevel G v + 2 := by
  by_cases hv : rootLevel G v = 0
  · simp [(rootLevel_zero_iff_of_adj h).mpr hv]
  obtain ⟨p, hp, hl⟩ := exists_loop_of_rootLevel_ne_zero hv
  obtain ⟨q, hq, hql⟩ := lift_odd_loop_across_adj h p hp
  simpa [hql, hl] using rootLevel_le_length q hq
end Erdos74
