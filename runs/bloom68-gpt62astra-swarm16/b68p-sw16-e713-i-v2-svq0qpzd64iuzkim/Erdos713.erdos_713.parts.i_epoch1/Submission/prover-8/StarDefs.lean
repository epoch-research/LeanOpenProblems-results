import FormalConjecturesUtil

/-! # Ordered stars and parallel arm matchings in a bipartite host -/

namespace Erdos713.StarAtom
open Finset Function

/-- The first entry is the star center, the remaining entries its ordered leaves. -/
abbrev State (A B : Type*) (k : ℕ) := A × (Fin k → B)

/-- The links at center pair `u,v` contain middle edges `(x,y)` of paths `u-x-y-v`. -/
abbrev Links (A B : Type*) := A → B → Finset (B × A)

variable {A B X Y : Type*}

noncomputable def leftFiber (R : Finset (X × Y)) (x : X) : Finset Y := by
  classical exact (R.filter fun e => e.1 = x).image Prod.snd
noncomputable def rightFiber (R : Finset (X × Y)) (y : Y) : Finset X := by
  classical exact (R.filter fun e => e.2 = y).image Prod.fst

@[simp] theorem mem_leftFiber {R : Finset (X × Y)} {x : X} {y : Y} :
    y ∈ leftFiber R x ↔ (x,y) ∈ R := by classical simp [leftFiber]
@[simp] theorem mem_rightFiber {R : Finset (X × Y)} {x : X} {y : Y} :
    x ∈ rightFiber R y ↔ (x,y) ∈ R := by classical simp [rightFiber]

noncomputable def matchings (R : Finset (X × Y)) (k : ℕ) : Finset (Fin k → X × Y) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => R).filter
    (fun w => Injective (fun j => (w j).1) ∧ Injective (fun j => (w j).2))

@[simp] theorem mem_matches {R : Finset (X × Y)} {k : ℕ} {w : Fin k → X × Y} :
    w ∈ matchings R k ↔ (∀ i, w i ∈ R) ∧ Injective (fun i => (w i).1) ∧
      Injective (fun i => (w i).2) := by classical simp [matchings, Fintype.mem_piFinset]

def Rel (L : Links A B) {k : ℕ} (s : State A B k) (t : State B A k) : Prop :=
  Injective s.2 ∧ Injective t.2 ∧ ∀ i, (s.2 i, t.2 i) ∈ L s.1 t.1

noncomputable def targets [Fintype A] [Fintype B] (L : Links A B) {k : ℕ}
    (s : State A B k) : Finset (State B A k) := by classical exact univ.filter (Rel L s)

@[simp] theorem mem_targets [Fintype A] [Fintype B] {L : Links A B} {k : ℕ}
    {s : State A B k} {t : State B A k} : t ∈ targets L s ↔ Rel L s t := by
  classical simp [targets]

end Erdos713.StarAtom
