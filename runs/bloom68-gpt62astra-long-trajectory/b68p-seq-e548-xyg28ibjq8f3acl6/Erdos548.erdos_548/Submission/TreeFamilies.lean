import FormalConjecturesUtil

/-! # Finite list families for injective tree embeddings

We view the available vertices as a finite resource set. A rooted copy uses
its host root for free; the images of all other positions must use resources.
The prefix law will measure failure when the resources are presented in a
random order with a marker. Its first-item and last-item recursions are used
in opposite directions in the proof.
-/

open Finset SimpleGraph
namespace Erdos548.Lists

abbrev Fam (V : Type) := Finset V → Prop

def Up {V : Type} (A : Fam V) : Prop := ∀ ⦃P Q⦄, P ⊆ Q → A P → A Q

def grant {V : Type} [DecidableEq V] (A : Fam V) (z : V) : Fam V :=
  fun P => A (insert z P)

def box {V : Type} (A B : Fam V) : Fam V := fun S =>
  ∃ P ⊆ S, ∃ Q ⊆ S, Disjoint P Q ∧ A P ∧ B Q

noncomputable def miss (p : Prop) : ℚ := by
  classical exact if p then 0 else 1

/-- The identities and monotonicity properties of the prefix failure functional. -/
structure PrefixLaw (V : Type) [DecidableEq V] where
  d : Finset V → Fam V → ℚ
  nonneg : ∀ W A, 0 ≤ d W A
  none : ∀ W, d W (fun _ => False) = 1
  all : ∀ W, d W (fun _ => True) = 0
  anti : ∀ W A B, (∀ S ⊆ W, A S → B S) → d W B ≤ d W A
  first : ∀ W A, ((W.card : ℚ) + 1) * d W A =
    miss (A ∅) + ∑ z ∈ W, d (W.erase z) (grant A z)
  last : ∀ W A, ((W.card : ℚ) + 1) * d W A =
    miss (A W) + ∑ z ∈ W, d (W.erase z) A
  grant_le : ∀ W A z, Up A → z ∈ W → d (W.erase z) (grant A z) ≤ d W A
  le_omit : ∀ W A z, Up A → z ∈ W → d W A ≤ d (W.erase z) A

/-- Partial face budgets plus subadditivity for the product of disjoint witnesses. -/
structure Budgets {V : Type} [DecidableEq V] (D : PrefixLaw V) : Prop where
  receive : ∀ W A (Q : Finset V), Up A → Q ⊆ W →
    ((Q.card : ℚ) + 1) * D.d W A ≤ 1 + ∑ z ∈ Q, D.d (W.erase z) (grant A z)
  release : ∀ W A (Q : Finset V), Up A → Q ⊆ W →
    (∑ z ∈ Q, D.d (W.erase z) A) ≤ ((Q.card : ℚ) + 1) * D.d W A
  split : ∀ W A B, Up A → Up B → D.d W (box A B) ≤ D.d W A + D.d W B

variable {U V : Type}

def above [DecidableEq V] (G : SimpleGraph V) (A : V → Fam V) (x : V) : Fam V :=
  fun S => ∃ w ∈ S, G.Adj x w ∧ A w (S.erase w)

def rooted (T : SimpleGraph U) (r : U) (G : SimpleGraph V) (x : V) : Fam V :=
  fun S => ∃ f : T.Copy G, f r = x ∧ ∀ u, u ≠ r → f u ∈ S

theorem up_rooted (T : SimpleGraph U) (r : U) (G : SimpleGraph V) (x : V) :
    Up (rooted T r G x) := by
  intro P Q hPQ h
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun u hu => hPQ (h u hu)⟩

theorem up_above [DecidableEq V] (G : SimpleGraph V) (A : V → Fam V) (hA : ∀ x, Up (A x)) (x : V) :
    Up (above G A x) := by
  intro P Q hPQ h
  obtain ⟨w, hw, he, h⟩ := h
  exact ⟨w, hPQ hw, he, hA w (Finset.erase_subset_erase w hPQ) h⟩

def ground [Fintype V] [DecidableEq V] (x y : V) : Finset V :=
  (Finset.univ.erase x).erase y

noncomputable def total [Fintype V] [DecidableEq V] (D : PrefixLaw V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : V → Fam V) : ℚ :=
  ∑ x, ∑ y ∈ G.neighborFinset x, D.d (ground x y) (A x)

end Erdos548.Lists
