import FormalConjecturesUtil

/-!
# Split fans in finite bipartite graphs: configurations

We model a bipartite graph by its cross-incidence relation `E : A → B → Prop`.
The two shores are distinct copies even when `A` and `B` are the same type.
A split fan of order `s` has two disjoint `s`-sets of rows `R,S`, an `s`-set
of columns `J` complete to `R ∪ S`, and a further column `z` complete to `R`.
It is *induced across these shores* if `z` misses every row in `S`.

We work first with general `s`: in a `K_{s+1,s+1}`-free graph every
non-induced split fan is induced.  No part of `Submission.Spec` is imported.
-/

open Finset

namespace Erdos714SplitFan

variable {A B : Type*}

/-- A bipartite graph contains no (not necessarily induced) `K_{r,r}`. -/
def NoBiclique (r : ℕ) (E : A → B → Prop) : Prop :=
  ∀ (R : Finset A) (J : Finset B), R.card = r → J.card = r →
    ¬ (∀ a ∈ R, ∀ b ∈ J, E a b)

/-- The marked data of a not-necessarily-induced split fan.  `R`, `S`, `J`
are unordered; the additional column `z` is distinguished. -/
def FanFlag (s : ℕ) (E : A → B → Prop)
    (R S : Finset A) (J : Finset B) (z : B) : Prop :=
  R.card = s ∧ S.card = s ∧ Disjoint R S ∧ J.card = s ∧ z ∉ J ∧
    (∀ a ∈ R, ∀ b ∈ J, E a b) ∧
    (∀ a ∈ S, ∀ b ∈ J, E a b) ∧ (∀ a ∈ R, E a z)

/-- Existence of a non-induced (weak) split fan of order `s`. -/
def HasFan (s : ℕ) (E : A → B → Prop) : Prop :=
  ∃ R S J z, FanFlag s E R S J z

/-- Existence of an induced split fan of order `s`.  This specifies all
cross-incidences between the selected `2s` rows and `s+1` columns. -/
def HasInducedFan (s : ℕ) (E : A → B → Prop) : Prop :=
  ∃ R S J z, FanFlag s E R S J z ∧ ∀ a ∈ S, ¬ E a z

/-- The precise six-row, four-column configuration called `F₃` in the note. -/
abbrev HasInducedF3 (E : A → B → Prop) : Prop := HasInducedFan 3 E

/-- In a `K_{s+1,s+1}`-free graph, the distinguished column of any weak fan
misses the other `s` rows. -/
theorem fanFlag_forced_nonedge [DecidableEq A] [DecidableEq B]
    {s : ℕ} {E : A → B → Prop} (hfree : NoBiclique (s+1) E)
    {R S : Finset A} {J : Finset B} {z : B}
    (hflag : FanFlag s E R S J z) : ∀ a ∈ S, ¬ E a z := by
  obtain ⟨hR, hS, hdisj, hJ, hz, hRJ, hSJ, hRz⟩ := hflag
  intro a ha haz
  have haR : a ∉ R := by
    intro haR
    exact Finset.disjoint_left.mp hdisj haR ha
  have hrow : (insert a R).card = s+1 := by
    rw [card_insert_of_notMem haR, hR]
  have hcol : (insert z J).card = s+1 := by
    rw [card_insert_of_notMem hz, hJ]
  apply hfree (insert a R) (insert z J) hrow hcol
  intro x hx y hy
  rcases mem_insert.mp hx with rfl | hx
  · rcases mem_insert.mp hy with rfl | hy
    · exact haz
    · exact hSJ x ha y hy
  · rcases mem_insert.mp hy with rfl | hy
    · exact hRz x hx
    · exact hRJ x hx y hy

/-- Under the biclique hypothesis, weak and induced split fans coincide. -/
theorem fan_iff_induced [DecidableEq A] [DecidableEq B]
    {s : ℕ} {E : A → B → Prop} (hfree : NoBiclique (s+1) E) :
    HasFan s E ↔ HasInducedFan s E := by
  constructor
  · rintro ⟨R,S,J,z,h⟩
    exact ⟨R,S,J,z,h,fanFlag_forced_nonedge hfree h⟩
  · rintro ⟨R,S,J,z,h,_⟩
    exact ⟨R,S,J,z,h⟩

/-- Every weak split fan contains a non-induced `K_{s,s}`. -/
theorem noBiclique_no_fan {s : ℕ} {E : A → B → Prop}
    (hfree : NoBiclique s E) : ¬ HasFan s E := by
  rintro ⟨R,S,J,z,hR,hS,hdisj,hJ,hz,hRJ,hSJ,hRz⟩
  exact hfree R J hR hJ hRJ

/-- Biclique freeness is monotone in the forbidden shore size. -/
theorem noBiclique_mono {s t : ℕ} {E : A → B → Prop}
    (hst : s ≤ t) (hfree : NoBiclique s E) : NoBiclique t E := by
  classical
  intro R J hR hJ hcomp
  obtain ⟨R', hR'sub, hR'⟩ := exists_subset_card_eq (s := R) (by omega : s ≤ R.card)
  obtain ⟨J', hJ'sub, hJ'⟩ := exists_subset_card_eq (s := J) (by omega : s ≤ J.card)
  apply hfree R' J' hR' hJ'
  intro a ha b hb
  exact hcomp a (hR'sub ha) b (hJ'sub hb)

#print axioms fanFlag_forced_nonedge
#print axioms fan_iff_induced
#print axioms noBiclique_no_fan
#print axioms noBiclique_mono

end Erdos714SplitFan
