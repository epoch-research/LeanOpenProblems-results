import Submission.Flag7CatalogComplete

set_option Elab.async false

/-!
# Degree tests for the five induced motifs

The tests below are graph-theoretic (degree counts and one adjacency) and are
invariant under relabeling. Completeness of the previously verified catalogs
then reduces their correctness to 7 four-vertex and 38 six-vertex checks.
-/
namespace FiniteFlagAlgebra.Flag7Degree

open Finset FiniteFlagAlgebra.Flag7 FiniteFlagAlgebra.Flag7Catalog
open scoped BigOperators

/-- Degree in the induced labeled table. -/
def degree {n : ℕ} (D : Configuration (Fin n) Unit) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if D.edge i j then 1 else 0

/-- Number of vertices of a given degree. -/
def degreeCount {n : ℕ} (D : Configuration (Fin n) Unit) (d : ℕ) : ℕ :=
  ∑ i : Fin n, if degree D i = d then 1 else 0

/-- Two degree-three vertices joined by an edge. -/
def adjacentDegreeThree {n : ℕ} (D : Configuration (Fin n) Unit) : Prop :=
  ∃ i j : Fin n, degree D i = 3 ∧ degree D j = 3 ∧ D.edge i j = true

instance {n : ℕ} (D : Configuration (Fin n) Unit) : Decidable (adjacentDegreeThree D) := by
  unfold adjacentDegreeThree
  infer_instance

/-- Four degree-two vertices. -/
def cycleTest (D : Configuration (Fin 4) Unit) : Prop := ∀ i, degree D i = 2
/-- Four degree-one vertices. -/
def matchingTest (D : Configuration (Fin 4) Unit) : Prop := ∀ i, degree D i = 1
/-- Degree characterization of the domino among triangle-free graphs. -/
def dominoTest (D : Configuration (Fin 6) Unit) : Prop :=
  degreeCount D 2 = 4 ∧ degreeCount D 3 = 2 ∧ adjacentDegreeThree D
/-- Degree characterization of the two-leaf four-cycle among triangle-free graphs. -/
def pendantTest (D : Configuration (Fin 6) Unit) : Prop :=
  degreeCount D 1 = 2 ∧ degreeCount D 2 = 2 ∧ degreeCount D 3 = 2 ∧ adjacentDegreeThree D
/-- Degree characterization of a five-cycle plus an isolated vertex. -/
def cycle5Test (D : Configuration (Fin 6) Unit) : Prop :=
  degreeCount D 0 = 1 ∧ degreeCount D 2 = 5

instance (D : Configuration (Fin 4) Unit) : Decidable (cycleTest D) := by unfold cycleTest; infer_instance
instance (D : Configuration (Fin 4) Unit) : Decidable (matchingTest D) := by unfold matchingTest; infer_instance
instance (D : Configuration (Fin 6) Unit) : Decidable (dominoTest D) := by unfold dominoTest; infer_instance
instance (D : Configuration (Fin 6) Unit) : Decidable (pendantTest D) := by unfold pendantTest; infer_instance
instance (D : Configuration (Fin 6) Unit) : Decidable (cycle5Test D) := by unfold cycle5Test; infer_instance

/-- Relabeling preserves degree exactly. -/
theorem degree_pull {n : ℕ} (D : Configuration (Fin n) Unit)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : degree (D.pull σ) i = degree D (σ i) := by
  unfold degree
  change (∑ j : Fin n, if D.edge (σ i) (σ j) then 1 else 0) = _
  exact Equiv.sum_comp σ (fun j : Fin n => if D.edge (σ i) j then 1 else 0)

/-- Relabeling preserves the degree histogram. -/
theorem degreeCount_pull {n : ℕ} (D : Configuration (Fin n) Unit)
    (σ : Equiv.Perm (Fin n)) (d : ℕ) : degreeCount (D.pull σ) d = degreeCount D d := by
  unfold degreeCount
  simp only [degree_pull]
  exact Equiv.sum_comp σ (fun i : Fin n => if degree D i = d then 1 else 0)

/-- The adjacency condition between degree-three vertices is invariant. -/
theorem adjacentDegreeThree_pull {n : ℕ} (D : Configuration (Fin n) Unit)
    (σ : Equiv.Perm (Fin n)) : adjacentDegreeThree (D.pull σ) ↔ adjacentDegreeThree D := by
  constructor
  · rintro ⟨i, j, hi, hj, he⟩
    exact ⟨σ i, σ j, by simpa [degree_pull] using hi, by simpa [degree_pull] using hj, he⟩
  · rintro ⟨i, j, hi, hj, he⟩
    refine ⟨σ.symm i, σ.symm j, ?_, ?_, ?_⟩
    · simpa [degree_pull] using hi
    · simpa [degree_pull] using hj
    · simpa using he

/-- The cycle and matching tests are invariant under relabeling. -/
theorem cycleTest_pull (D : Configuration (Fin 4) Unit) (σ : Equiv.Perm (Fin 4)) :
    cycleTest (D.pull σ) ↔ cycleTest D := by
  unfold cycleTest
  simp only [degree_pull]
  constructor
  · intro h i
    simpa using h (σ.symm i)
  · intro h i
    exact h (σ i)

theorem matchingTest_pull (D : Configuration (Fin 4) Unit) (σ : Equiv.Perm (Fin 4)) :
    matchingTest (D.pull σ) ↔ matchingTest D := by
  unfold matchingTest
  simp only [degree_pull]
  constructor
  · intro h i
    simpa using h (σ.symm i)
  · intro h i
    exact h (σ i)

theorem dominoTest_pull (D : Configuration (Fin 6) Unit) (σ : Equiv.Perm (Fin 6)) :
    dominoTest (D.pull σ) ↔ dominoTest D := by
  simp only [dominoTest, degreeCount_pull, adjacentDegreeThree_pull]

theorem pendantTest_pull (D : Configuration (Fin 6) Unit) (σ : Equiv.Perm (Fin 6)) :
    pendantTest (D.pull σ) ↔ pendantTest D := by
  simp only [pendantTest, degreeCount_pull, adjacentDegreeThree_pull]

theorem cycle5Test_pull (D : Configuration (Fin 6) Unit) (σ : Equiv.Perm (Fin 6)) :
    cycle5Test (D.pull σ) ↔ cycle5Test D := by
  simp only [cycle5Test, degreeCount_pull]

/-- Induced isomorphism is invariant under permutation of sampled positions. -/
theorem inducedIso_pull {n : ℕ} (P D : Configuration (Fin n) Unit)
    (σ : Equiv.Perm (Fin n)) : InducedIso P (D.pull σ) ↔ InducedIso P D := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨σ.symm.trans τ, ?_⟩
    intro i j
    simpa only [Configuration.pull_edge, Equiv.trans_apply, Equiv.apply_symm_apply] using
      hτ (σ.symm i) (σ.symm j)
  · rintro ⟨τ, hτ⟩
    refine ⟨σ.trans τ, ?_⟩
    intro i j
    exact hτ (σ i) (σ j)

/-- Two uncolored configurations are equal when all their edges agree. -/
theorem config_ext {I : Type*} (D H : Configuration I Unit)
    (h : ∀ i j, D.edge i j = H.edge i j) : D = H := by
  cases D with
  | mk ed cd =>
    cases H with
    | mk eh ch =>
      rw [Configuration.mk.injEq]
      exact ⟨funext (fun i => funext (h i)), Subsingleton.elim _ _⟩

/-- View an arbitrary adjacency catalog as uncolored configurations. -/
def asConfiguration {n m : ℕ} (cat : Fin m → Graph n) (i : Fin m) : Configuration (Fin n) Unit where
  edge := cat i
  color _ := ()

/-- Adjacency catalog completeness gives actual configuration equality after
a permutation, not just an unverified graph code comparison. -/
theorem covered_config {n m : ℕ} (cat : Fin m → Graph n) (hc : Covers cat)
    (D : Configuration (Fin n) Unit) (hs : D.Simple) (ht : D.TriangleFree) :
    ∃ (i : Fin m) (σ : Equiv.Perm (Fin n)), D = (asConfiguration cat i).pull σ := by
  obtain ⟨i, σ, hσ⟩ := hc D.edge hs ht
  refine ⟨i, σ, config_ext D _ ?_⟩
  exact hσ

/-- An invariant graph property characterizes an induced pattern when it holds
on the pattern and every representative passing it is isomorphic to it. -/
theorem characterize_from_catalog {n m : ℕ} (cat : Fin m → Graph n) (hc : Covers cat)
    (P : Configuration (Fin n) Unit) (test : Configuration (Fin n) Unit → Prop)
    (hperm : ∀ D (σ : Equiv.Perm (Fin n)), test (D.pull σ) ↔ test D) (hP : test P)
    (hrep : ∀ i, test (asConfiguration cat i) → InducedIso P (asConfiguration cat i))
    (D : Configuration (Fin n) Unit) (hs : D.Simple) (ht : D.TriangleFree) :
    InducedIso P D ↔ test D := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hD : D = P.pull σ := config_ext D _ hσ
    rw [hD, hperm]
    exact hP
  · intro hd
    obtain ⟨i, σ, hD⟩ := covered_config cat hc D hs ht
    have hi : test (asConfiguration cat i) := by
      rw [hD, hperm] at hd
      exact hd
    rw [hD, inducedIso_pull]
    exact hrep i hi

end FiniteFlagAlgebra.Flag7Degree
