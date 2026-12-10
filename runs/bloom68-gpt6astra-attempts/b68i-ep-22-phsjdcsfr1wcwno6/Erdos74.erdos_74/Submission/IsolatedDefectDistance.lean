import Submission.FiniteBipartite

/-!
# Capped distance labels for isolated defects

`level G S cap v` is the length of a shortest walk from `S` to `v`, capped at
`cap`. In particular unreachable vertices have label `cap`, not zero. The
construction uses natural-number minimization, so does not need a connectedness
hypothesis or extended-natural arithmetic.
-/

namespace E74.DefectDistance
open SimpleGraph
universe u
variable {V : Type u}

private theorem label_exists (G : SimpleGraph V) (S : Set V) (cap : ℕ) (v : V) :
    ∃ n : ℕ, n = cap ∨ ∃ s ∈ S, ∃ p : G.Walk s v, p.length = n :=
  ⟨cap, Or.inl rfl⟩

noncomputable def level (G : SimpleGraph V) (S : Set V) (cap : ℕ) (v : V) : ℕ := by
  classical
  exact Nat.find (label_exists G S cap v)

variable (G : SimpleGraph V) (S : Set V) (cap : ℕ)

theorem level_spec (v : V) :
    level G S cap v = cap ∨
      ∃ s ∈ S, ∃ p : G.Walk s v, p.length = level G S cap v := by
  classical
  exact Nat.find_spec (label_exists G S cap v)

theorem level_le_cap (v : V) : level G S cap v ≤ cap := by
  classical
  exact Nat.find_min' (label_exists G S cap v) (Or.inl rfl)

theorem level_le_length {s v : V} (hs : s ∈ S) (p : G.Walk s v) :
    level G S cap v ≤ p.length := by
  classical
  exact Nat.find_min' (label_exists G S cap v) (Or.inr ⟨s, hs, p, rfl⟩)

theorem level_eq_zero {s : V} (hs : s ∈ S) : level G S cap s = 0 :=
  Nat.eq_zero_of_le_zero (level_le_length G S cap hs Walk.nil)

theorem exists_shortest {v : V} (hv : level G S cap v < cap) :
    ∃ s ∈ S, ∃ p : G.Walk s v, p.length = level G S cap v :=
  (level_spec G S cap v).resolve_left (Nat.ne_of_lt hv)

theorem mem_of_level_zero {v : V} (hcap : 0 < cap)
    (hv : level G S cap v = 0) : v ∈ S := by
  obtain ⟨s, hs, p, hp⟩ := exists_shortest G S cap (v := v) (by omega)
  have h : s = v := p.eq_of_length_eq_zero (hp.trans hv)
  exact h ▸ hs

theorem level_adj {v w : V} (h : G.Adj v w) :
    level G S cap v ≤ level G S cap w + 1 := by
  by_cases hw : level G S cap w < cap
  · obtain ⟨s, hs, p, hp⟩ := exists_shortest G S cap hw
    have := level_le_length G S cap hs (p.concat h.symm)
    simpa [Walk.length_concat, hp] using this
  · have := level_le_cap G S cap v
    omega

theorem level_walk {v w : V} (p : G.Walk v w) :
    level G S cap w ≤ level G S cap v + p.length := by
  induction p with
  | nil => simp
  | @cons v z w h p ih =>
    have hz := level_adj G S cap h.symm
    simp only [Walk.length_cons]
    omega

/-- A nonzero label below the cap has a neighboring label smaller by exactly one. -/
theorem predecessor {v : V} (hpos : 0 < level G S cap v)
    (hcap : level G S cap v < cap) :
    ∃ w, G.Adj v w ∧ level G S cap w + 1 = level G S cap v := by
  obtain ⟨s, hs, p, hp⟩ := exists_shortest G S cap hcap
  have hp' : p.reverse.length = level G S cap v := by simpa using hp
  generalize p.reverse = q at hp'
  cases q with
  | nil => simp only [Walk.length_nil] at hp'; omega
  | @cons _ w _ h q =>
    have hw := level_le_length G S cap hs q.reverse
    have hv := level_adj G S cap h
    simp only [Walk.length_reverse] at hw
    simp only [Walk.length_cons] at hp'
    exact ⟨w, h, by omega⟩

/-- Shortest paths from the root set may avoid *all* edges whose two endpoints
are roots. More generally they use only edges certified by `hA` below. -/
theorem short_walk (A : SimpleGraph V) (r : ℕ) (hr : r < cap)
    (hA : ∀ ⦃v w : V⦄, G.Adj v w → level G S cap v ≤ r →
      level G S cap w ≤ r → 0 < level G S cap v → A.Adj v w)
    {v : V} (hv : level G S cap v ≤ r) :
    ∃ s ∈ S, ∃ p : A.Walk s v, p.length ≤ level G S cap v := by
  suffices ∀ n, ∀ v, level G S cap v = n → n ≤ r →
      ∃ s ∈ S, ∃ p : A.Walk s v, p.length ≤ n from
    this _ v rfl hv
  intro n
  induction n with
  | zero =>
    intro v hv _
    exact ⟨v, mem_of_level_zero G S cap (by omega) hv, Walk.nil, le_rfl⟩
  | succ n ih =>
    intro v hv hnr
    obtain ⟨w, hvw, hw⟩ := predecessor G S cap (v := v) (by omega) (by omega)
    have hwn : level G S cap w = n := by omega
    obtain ⟨s, hs, p, hp⟩ := ih w hwn (by omega)
    have ha : A.Adj w v := (hA hvw (by omega) (by omega) (by omega)).symm
    refine ⟨s, hs, p.concat ha, ?_⟩
    simpa only [Walk.length_concat] using Nat.add_le_add_right hp 1

/-- Closure under a walk, useful when an ambient restriction has isolated
vertices outside the ball. -/
theorem walk_closed (A : SimpleGraph V) (r : ℕ)
    (hA : ∀ ⦃v w : V⦄, A.Adj v w → level G S cap w ≤ r)
    {s v : V} (p : A.Walk s v) (hs : level G S cap s ≤ r) :
    level G S cap v ≤ r := by
  induction p with
  | nil => exact hs
  | cons h p ih => exact ih (hA h)

/-- Among `|E|+1` consecutive blocks of positive levels, one misses `E`.
The level-zero edges need not be counted separately. -/
theorem empty_block {α : Type*} (E : Finset α) (f : α → ℕ) (h r : ℕ)
    (hr : (E.card + 1) * (2 * h + 4) ≤ r) :
    ∃ a : ℕ, 1 ≤ a ∧ a + 2 * h + 3 ≤ r ∧
      ∀ e ∈ E, ¬ (a ≤ f e ∧ f e ≤ a + 2 * h + 3) := by
  classical
  let w := 2 * h + 4
  let occupied := E.image (fun e => (f e - 1) / w)
  have hc : occupied.card < (Finset.range (E.card + 1)).card := by
    simp only [Finset.card_range]
    exact lt_of_le_of_lt (Finset.card_image_le) (Nat.lt_succ_self _)
  obtain ⟨i, hi, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hi' : i + 1 ≤ E.card + 1 := Finset.mem_range.mp hi
  refine ⟨1 + i * w, by omega, ?_, ?_⟩
  · have hle := Nat.mul_le_mul_right w hi'
    have hle' : (i + 1) * w ≤ r := hle.trans hr
    simp only [Nat.add_mul, Nat.one_mul] at hle'
    dsimp [w] at hle' ⊢
    omega
  · intro e he ⟨hlo, hhi⟩
    have hquot : (f e - 1) / w = i := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul, Nat.one_mul]
        dsimp [w] at hlo hhi ⊢
        omega
    exact hmiss (Finset.mem_image.mpr ⟨e, he, hquot⟩)

end E74.DefectDistance
