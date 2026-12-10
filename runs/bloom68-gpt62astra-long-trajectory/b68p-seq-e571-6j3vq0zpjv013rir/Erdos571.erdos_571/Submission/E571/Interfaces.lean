import Submission.E571.Basic

/-! # Forcing properties and rooted patterns -/

namespace E571
open Finset SimpleGraph Function

/-- A quantitative heavy-path implication, with reciprocal integer error tolerance. -/
def HeavyStep (P : Pattern) (k : ℕ) : Prop :=
  ∀ (i : ℕ), 2 ≤ i → i ≤ k → ∀ (B m : ℕ), 1 ≤ B → 1 ≤ m →
    ∃ F : ℕ, B ≤ F ∧ ∃ D₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), D₀ ≤ D →
      (∀ u, G.degree u ≤ D) → ∀ S : Finset (PathN G i), PathN.PieceBound S B →
      Fintype.card V * D ^ i ≤ m * (PathN.heavy S F).card → Nonempty (Layout P k G)

def RegularForces (P : Pattern) (k : ℕ) (s : ℝ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    (∀ u, G.degree u ≤ D ∧ D ≤ K * G.degree u) →
    C * (Fintype.card V : ℝ) ^ s ≤ D → Nonempty (Layout P k G)

def LayoutForces (P : Pattern) (k : ℕ) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    C * (Fintype.card V : ℝ) ^ (1 + s) < G.edgeFinset.card → Nonempty (Layout P k G)

/-- A pattern with marked core vertices. -/
structure Rooted where
  P : Pattern
  core : P.V → Bool

namespace Rooted

def coreEdge (R : Rooted) (e : R.P.E) := R.core (R.P.a e) && R.core (R.P.b e)
noncomputable def a (R : Rooted) := Fintype.card {v : R.P.V // R.core v = false}
noncomputable def b (R : Rooted) := Fintype.card {e : R.P.E // R.coreEdge e = false}

abbrev Tag (c : Bool) (t : ℕ) := Fin (if c then 1 else t)

/-- Image of an edge label at one of its endpoints. -/
def tagMap {c d : Bool} (t : ℕ) (h : c = true → d = true) (i : Tag c t) : Tag d t :=
  if hd : d = true then ⟨0, by simp [hd]⟩ else ⟨i.val, by
    have hc : c = false := by cases c <;> simp_all
    simpa [hc, hd] using i.isLt⟩

def power (R : Rooted) (t : ℕ) : Pattern where
  V := (v : R.P.V) × Tag (R.core v) t
  E := (e : R.P.E) × Tag (R.coreEdge e) t
  a e := ⟨R.P.a e.1, tagMap t Bool.and_elim_left e.2⟩
  b e := ⟨R.P.b e.1, tagMap t Bool.and_elim_right e.2⟩
  side v := R.P.side v.1
  side_a e := R.P.side_a _
  side_b e := R.P.side_b _
  edge_inj := by
    rintro ⟨e,i⟩ ⟨e',i'⟩ h
    have ha := congrArg (fun p => Sigma.fst (Prod.fst p)) h
    have hb := congrArg (fun p => Sigma.fst (Prod.snd p)) h
    obtain rfl : e = e' := R.P.edge_inj (Prod.ext ha hb)
    suffices hi : i = i' by cases hi; rfl
    have hv₁ := congrArg (fun p => (Prod.fst p).2.val) h
    have hv₂ := congrArg (fun p => (Prod.snd p).2.val) h
    by_cases h₁ : R.core (R.P.a e) = true
    · by_cases h₂ : R.core (R.P.b e) = true
      · apply Fin.ext
        have hi : i.val < 1 := by simpa [coreEdge, h₁, h₂] using i.isLt
        have hj : i'.val < 1 := by simpa [coreEdge, h₁, h₂] using i'.isLt
        omega
      · apply Fin.ext; simpa [tagMap, h₂] using hv₂
    · apply Fin.ext; simpa [tagMap, h₁] using hv₁

end Rooted
end E571
