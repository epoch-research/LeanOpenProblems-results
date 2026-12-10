import Submission.RouterAPI
import Submission.PotentialAuxGraph

/-! # Operational lemmas used by local retirement -/
namespace EG.Route
open Filter
universe u
variable {V : Type*} [DecidableEq V]
noncomputable abbrev scale (n : ℕ) (p : ℝ) : ℕ := ⌈(n : ℝ)^p⌉₊

def Compatible (rel : V → V → Prop) (bs : Jobs V) : Prop :=
  ∀ b ∈ bs, ∀ x ∈ b.flatMap Rod.word, ∀ y ∈ b.flatMap Rod.word, rel x y

/-- Batch the edges internal to rich components (before endpoint trimming). -/
abbrev RawStage : Prop := ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [DecidableEq V]
    (solve : Batches.BipartiteSolver V) (U : Finset V) (E : ES V) (X R : Finset V)
    (P : Finset (Finset V)), U.card = n → Good U E → X ⊆ U →
    Classes.IsClassPartition n U E X P →
    ∃ F ⊆ inside E (X \ R), ∃ bs : Jobs V, Packing (X \ R) F (Linked n E P) bs ∧
      Compatible (Linked n E P) bs ∧ bs.length ≤ 20*n ∧
      bs.flatten.length ≤ 4*n*Nat.clog 2 (2*n) ∧ (∀ b ∈ bs, b.length ≤ Nat.clog 2 (2*n)) ∧
      (((inside E (X \ R) \ F).card : ℕ) : ℝ) ≤ (n : ℝ)^(1.545 : ℝ)

/-- Removing the initial and final runs of overloaded vertices preserves all the batch
bounds, with only a sparse error graph. -/
abbrev TrimStage : Prop := ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [DecidableEq V]
    (U W : Finset V) (F : ES V) (rel : V → V → Prop) (bs : Jobs V),
    U.card = n → W ⊆ U → Good U F → Packing W F rel bs → Compatible rel bs →
    bs.flatten.length ≤ 4*n*Nat.clog 2 (2*n) →
    ∃ F' ⊆ F, ∃ cs : Jobs V, Packing W F' rel cs ∧ cs.length ≤ bs.length ∧
      cs.flatten.length ≤ bs.flatten.length ∧
      (∀ g : ℕ, (∀ b ∈ bs, b.length ≤ g) → ∀ c ∈ cs, c.length ≤ g) ∧
      (∀ v ∈ W, (terminals cs).count v ≤ scale n (0.58 : ℝ)) ∧
      (((F \ F').card : ℕ) : ℝ) ≤ (n : ℝ)^(1.51 : ℝ)

abbrev RichOracle : Prop := ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [DecidableEq V]
    (U : Finset V) (E : ES V) (X R : Finset V) (P : Finset (Finset V)),
    U.card = n → Good U E → X ⊆ U → Classes.IsClassPartition n U E X P →
    Classes.IsReserve n U E P R → CanJoin E (X \ R) R (Linked n E P)
      (scale n 1.031) (scale n 0.04) (scale n 0.58) (3*P.card+2)

/-- A supply of oriented matchable one- and two-edge rods representing sparse edges. -/
structure ShortRods (W : Finset V) (F : ES V) (P : Finset (Finset V)) (ps : List (Rod V))
    (d : ℕ) : Prop where
  simple : ∀ p ∈ ps, p.word.Nodup
  supported : ∀ p ∈ ps, ∀ v ∈ p.word, v ∈ W
  partition : (ps.flatMap Rod.edgeList).Perm F.toList
  short : ∀ p ∈ ps, p.mid.length ≤ 1
  same : ∀ p ∈ ps, p.mid ≠ [] → Same P p.a p.z
  load : ∀ v, (ps.flatMap Rod.ends).count v ≤ d
  centers : ∀ C ∈ P, ∀ v : V, (ps.filter fun p => decide (p.a ∈ C ∧ v ∈ p.mid)).length ≤ C.card

abbrev ShortStage : Prop := ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [DecidableEq V]
    (U W X : Finset V) (F : ES V) (P : Finset (Finset V)), U.card = n → W ⊆ X → X ⊆ U →
    Good W F → Classes.IsPartitionOf X P → (P.card : ℝ) ≤ (n : ℝ)^(0.02 : ℝ) →
    (F.card : ℝ) ≤ (n : ℝ)^(1.56 : ℝ) →
    ∃ ps, ShortRods W F P ps (scale n 0.79)

abbrev GroupStage : Prop := ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [DecidableEq V]
    (U W X : Finset V) (F : ES V) (P : Finset (Finset V)) (ps : List (Rod V)),
    U.card = n → W ⊆ X → X ⊆ U → Good W F → Classes.IsPartitionOf X P →
    (P.card : ℝ) ≤ (n : ℝ)^(0.02 : ℝ) → (F.card : ℝ) ≤ (n : ℝ)^(1.56 : ℝ) →
    ShortRods W F P ps (scale n 0.79) →
    ∃ F' ⊆ F, ∃ bs : Jobs V, Packing W F' (Same P) bs ∧ bs.length ≤ 100*n ∧
      bs.flatten.length ≤ F.card ∧ (∀ b ∈ bs, b.length ≤ scale n 0.65) ∧
      (∀ v ∈ W, (terminals bs).count v ≤ scale n 0.79) ∧ (F \ F').card ≤ 100*n

abbrev SparseOracle : Prop := ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [DecidableEq V]
    (U : Finset V) (E : ES V) (X R : Finset V) (P : Finset (Finset V)) (m : ℕ),
    U.card = n → Good U E → X ⊆ U → Classes.IsClassPartition n U E X P →
    Classes.IsReserve n U E P R → CanJoin E (X \ R) R (Same P)
      m (2*scale n 0.65) (scale n 0.58 + scale n 0.79) 2

end EG.Route
