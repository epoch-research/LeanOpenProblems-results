import Submission.Basic

/-! Auxiliary bounds for finite edge sets. -/
namespace EG
open SimpleGraph
universe u

/-- Uniform linear number of pieces if simple paths are also permitted. -/
def PathBound (C : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (S : Finset V) (E : Ed V), Simple E → On E S →
    ∃ k P, Paths E k P ∧ k + P.length ≤ C * S.card

/-- A row-target graph. -/
def Between {V : Type*} [DecidableEq V] (E : Ed V) (S R : Finset V) : Prop :=
  ∀ a b, s(a,b) ∈ E → (a ∈ S ∧ b ∈ R) ∨ (b ∈ S ∧ a ∈ R)

/-- One-sided bipartite packing. `p` may be any absolute exponent. -/
def IncBound (C p : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (S R : Finset V) (E : Ed V) (K : ℕ), 2 ≤ K → Disjoint S R → Between E S R →
    (∀ w ∈ S, (nbr E w).card ≤ K) → Pay E (C * (S.card + K^p * R.card))

/-- Degree reduction in a fixed (arbitrarily wide) polynomial window, using only O(|S|) parts. -/
def Shave (M C : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (S : Finset V) (E : Ed V) (x : ℕ), 2 ≤ x → Simple E → On E S → E.card ≤ S.card * x^M →
    ∃ F ⊆ E, Pay (E \ F) (C * S.card) ∧ F.card ≤ S.card * x

/-- Polynomial saving for bounded-order pieces (one-step, in terms of the order). -/
def OrderShave (p C : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (S : Finset V) (E : Ed V) (x : ℕ), 2 ≤ x → Simple E → On E S → S.card ≤ x^p →
    ∃ F ⊆ E, Pay (E \ F) (C * S.card) ∧ F.card ≤ C * S.card * x^(p-1)

/-- Fans: subsets of neighbours for each vertex, with no edge reserved by both ends. -/
def Fans {V : Type*} [DecidableEq V] (E : Ed V) (f : V → Finset V) : Prop :=
  (∀ v w, w ∈ f v → s(v,w) ∈ E) ∧ ∀ v w, w ∈ f v → v ∉ f w

end EG
