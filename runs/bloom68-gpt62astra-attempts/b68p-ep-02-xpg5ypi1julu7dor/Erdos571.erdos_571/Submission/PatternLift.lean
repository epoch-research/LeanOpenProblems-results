import Submission.PatternPath

/-! The full two-hub lift, its models, and the uniqueness of its bipartition. -/

namespace E571

/-- Replace each old edge by its own length-`k` path and add a spoke to
**every** old vertex from the hub indexed by that vertex's old side. -/
def liftPat (F : Pattern) (k : ℕ) (hk : 0 < k) : Pattern where
  V := HubV F k
  E := F.V ⊕ (F.E × Fin k)
  src := Lift.src F
  dst := Lift.dst F
  side := Lift.side F
  opposite := Lift.opposite F hk
  simple := Lift.simple F

/-- The consecutive edges in the pattern give exactly the chains in a hub model. -/
theorem models_lift_iff (F : Pattern) (k : ℕ) (hk : 0 < k) {V : Type} {G : SimpleGraph V} :
    Models (liftPat F k hk) G ↔ HubModel F k G := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f, fun v ↦ h (.inl v), fun e ↦ (Lift.route_chain_iff F hk f e G.Adj).mpr ?_⟩
    exact fun i ↦ h (.inr (e,i))
  · rintro ⟨f,hSpoke,hPath⟩
    refine ⟨f, ?_⟩
    rintro (v|⟨e,i⟩)
    · exact hSpoke v
    · exact (Lift.route_chain_iff F hk f e G.Adj).mp (hPath e) i

theorem lift_models (F : Pattern) (k : ℕ) (hk : 0 < k) {V : Type} {G : SimpleGraph V} :
    HubModel F k G → Models (liftPat F k hk) G := (models_lift_iff F k hk).mpr

private theorem agree_across {a b s t : Bool} (h : a ≠ b) (h' : s ≠ t) : a = s ↔ b = t := by
  rw [Bool.eq_not_of_ne h, Bool.eq_not_of_ne h']
  simp

private theorem one_of_two_sides (s : Bool) {u v : Bool} (h : u ≠ v) : s = u ∨ s = v := by
  cases s <;> cases u <;> cases v <;> simp_all

/-- The spokes and any one complete route already connect the two old classes.
Agreement with the given parity coloring propagates over these edges, and then
from the start of each route to all its interior positions. -/
theorem lift_rigid_of_edge (F : Pattern) (k : ℕ) (hk : 0 < k) (hne : Nonempty F.E) :
    Rigid (liftPat F k hk) := by
  intro c hc
  let P (v : HubV F k) := c v = (liftPat F k hk).side v
  have edgeP (e : (liftPat F k hk).E) :
      P ((liftPat F k hk).src e) ↔ P ((liftPat F k hk).dst e) :=
    agree_across (hc e) ((liftPat F k hk).opposite e)
  have spoke (v : F.V) : P (.inl (F.side v)) ↔ P (.inr (.inl v)) := edgeP (.inl v)
  have along (e : F.E) (j : Fin (k+1)) : P (Lift.node F e 0) ↔ P (Lift.node F e j) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (edgeP (.inr (e,i)))
  obtain ⟨e₀⟩ := hne
  have route₀ := along e₀ (Fin.last k)
  rw [Lift.node_zero, Lift.node_last F hk] at route₀
  let anchor : HubV F k := .inl (F.side (F.src e₀))
  have hubs (s : Bool) : P anchor ↔ P (.inl s) := by
    rcases one_of_two_sides s (F.opposite e₀) with rfl | rfl
    · rfl
    · exact (spoke _).trans (route₀.trans (spoke _).symm)
  have old (v : F.V) : P anchor ↔ P (.inr (.inl v)) := (hubs _).trans (spoke v)
  have allP (w : HubV F k) : P anchor ↔ P w := by
    rcases w with s | (v | ⟨e,i⟩)
    · exact hubs s
    · exact old v
    · have h := along e ⟨i.val+1, by have := i.isLt; omega⟩
      rw [Lift.node_zero, Lift.node_inner] at h
      exact (old _).trans h
  by_cases ha : P anchor
  · exact Or.inl fun w ↦ (allP w).mp ha
  · exact Or.inr fun w ↦ Bool.eq_not_of_ne (ha ∘ (allP w).mpr)

-- Keep the old-rigidity argument in the induction interface.
set_option linter.unusedVariables false in
theorem lift_rigid (F : Pattern) (k : ℕ) (hk : 0 < k) (hr : Rigid F) (hne : Nonempty F.E) :
    Rigid (liftPat F k hk) := lift_rigid_of_edge F k hk hne

theorem lift_edge (F : Pattern) (k : ℕ) (hk : 0 < k) (hne : Nonempty F.E) :
    Nonempty (liftPat F k hk).E := hne.elim fun e ↦ ⟨.inr (e,⟨0,hk⟩)⟩

end E571
