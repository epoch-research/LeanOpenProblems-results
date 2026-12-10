import FormalConjecturesUtil

/-! # Scan words and schedules for a rooted tree prefix -/

namespace ESS

variable {V : Type*}

abbrev OrderWord (s : List V) := {l : List V // l.Perm s}

abbrev RootNeighbor (G : SimpleGraph V) (s : List V) :=
  {q : List V × V // q.1.Perm s ∧ ∃ x tl, q.1 = x :: tl ∧ q.2 ∈ tl ∧ G.Adj x q.2}

/-- When parsing a block `b` its anchor role `p b` is among the known role labels. -/
def ReachSchedule (p : ℕ → ℕ) (known : List ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (b,v)::rest => p b ∈ known ∧ ReachSchedule p (v::known) rest

/-- Permute the blocker blocks and re-root a prefix tree. `b` refers to the failed comparisons
at step `b` and `v` is the delimiter role placed immediately after those comparisons. -/
structure Schedule (p : ℕ → ℕ) (m : ℕ) where
  steps : List (ℕ × ℕ)
  reach : ReachSchedule p [p m] steps
  blocks : (steps.map Prod.fst).Perm (List.range (m+1))
  verts : (p m :: steps.map Prod.snd).Perm (List.range (m+2))
  edge : ∀ b v, (b,v) ∈ steps → (p b = 0 ∧ v = m+1) ∨ (v = 0 ∧ p b = m+1) ∨
    ∃ t < m, (p b = p t ∧ v = t+1) ∨ (v = p t ∧ p b = t+1)

end ESS
