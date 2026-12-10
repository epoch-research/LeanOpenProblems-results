import Submission.PhaseBase

/-! Finite ownership states on the full eight-vertex graph. Each filled slot records
which endpoint owns that edge and whether to include its angle difference. -/

namespace Erdos97.Counter.PhaseStock

/-- The two possible owners of an edge. -/
def endpoint (e : Edge) : Bool → I
  | false => lo e
  | true => hi e

theorem endpoint_incident (e : Edge) (t : Bool) : Incident (endpoint e t) e := by
  cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem endpoint_injective (e : Edge) : Function.Injective (endpoint e) := by
  have h : lo e ≠ hi e := ne_of_lt e.property
  intro t v heq
  cases t <;> cases v <;> simp_all [endpoint]

/-- `some (t,b)` is owned by endpoint `t` and has flag `b`; `none` is unowned. -/
abbrev Slot := Option (Bool × Bool)
abbrev Board := Edge → Slot

def owner (e : Edge) : Slot → Option I
  | none => none
  | some (t, _) => some (endpoint e t)

def degree (a : Board) (j : I) : ℕ := ∑ e, if owner e (a e) = some j then 1 else 0

theorem card_edge : Fintype.card Edge = 28 := by decide

/-- Increasing gaps 1 to 4 point up, longer increasing gaps point down. Thus the
step-1,2,3 edges point clockwise and each antipodal edge points from low to high. -/
def initial (e : Edge) : Slot := some (decide (4 < (hi e).val - (lo e).val), false)

def base (j : I) : ℕ := degree initial j - if j = 0 then 1 else 0

theorem initial_degree : ∀ j : I, degree initial j = if j.val < 4 then 4 else 3 := by
  decide

theorem base_ge (j : I) : 3 ≤ base j := by
  rw [base, initial_degree]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj]; split <;> decide

/-- The active edge (if any) is exactly the empty slot. Only an active vertex has
one extra edge above its baseline. -/
structure Valid (l : Label) (a : Board) : Prop where
  empty_iff : ∀ e, a e = none ↔ l = .inr e
  deg_eq : ∀ j, degree a j = base j + if l = .inl j then 1 else 0

theorem initial_valid : Valid (.inl 0) initial := by
  constructor
  · intro e; simp [initial]
  · intro j
    by_cases hj : j = 0
    · subst j; simp [base, initial_degree]
    · simp [base, hj, Ne.symm hj]

/-- One summand in the rotation, before doubling. -/
noncomputable def tilt (s : Seed) (e : Edge) : Slot → ℝ
  | some (t, true) => s.ang (.inr e) - s.ang (.inl (endpoint e t))
  | _ => 0

noncomputable def occ (s : Seed) (l : Label) (a : Board) : Occ :=
  (l, s.ang l + 2 * ∑ e, tilt s e (a e))

/-- Image rather than disjoint union: no global injectivity of phases is needed. -/
noncomputable def points (s : Seed) : Finset Occ := by
  classical
  exact ((Set.toFinite {c : Label × Board | Valid c.1 c.2}).image
    (fun c => occ s c.1 c.2)).toFinset

theorem occ_mem {s : Seed} {l : Label} {a : Board} (h : Valid l a) : occ s l a ∈ points s := by
  classical
  simp only [points, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨(l, a), h, rfl⟩

theorem exists_valid {s : Seed} {p : Occ} (h : p ∈ points s) :
    ∃ l a, Valid l a ∧ occ s l a = p := by
  classical
  simp only [points, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_ofPred_eq] at h
  obtain ⟨⟨l, a⟩, hv, he⟩ := h
  exact ⟨l, a, hv, he⟩

end Erdos97.Counter.PhaseStock
