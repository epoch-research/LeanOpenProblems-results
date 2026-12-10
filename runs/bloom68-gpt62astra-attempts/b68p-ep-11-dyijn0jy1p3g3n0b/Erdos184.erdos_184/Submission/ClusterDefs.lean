import Submission.Basic184

/-! Finite common interfaces for the cluster routing construction. -/

namespace EG184

universe u
variable {V : Type u}

/-- Support of a finite graph. -/
def supported (E : Finset (Sym2 V)) (U : Finset V) : Prop :=
  ∀ e ∈ E, ∀ x ∈ e, x ∈ U

/-- Vertex sparsity condition sufficient for the weighted rotation argument. -/
def sparse (E : Finset (Sym2 V)) : Prop := ∀ W : Finset V,
  ((inside E W).card : ℝ) ≤ 1024 * (W.card : ℝ) ^ (2 - 1/128 : ℝ)

/-- The local graph partition input to the global weighted induction. -/
def DenseBound (V : Type u) (K : ℝ) : Prop :=
  open scoped Classical in
  ∀ (E : Finset (Sym2 V)) (U : Finset V) (A : Finset (Finset V)),
    proper E → supported E U → (A : Set (Finset V)).PairwiseDisjoint id →
    (∀ C ∈ A, C ⊆ U ∧ (U.card : ℝ) ^ (999/1000 : ℝ) ≤ (C.card : ℝ) ∧
      expands E C ((C.card : ℝ) ^ (63/64 : ℝ))) →
    (A.card : ℝ) ≤ (U.card : ℝ) ^ (1/1000 : ℝ) →
    bound (incident E (A.biUnion id)) (K * U.card)

namespace Routing

abbrev Col := Fin 3
abbrev Label := Col × Bool
abbrev Batch (I V : Type*) := (I × I) → Finset (List V)

open scoped Classical in
noncomputable def scope {I : Type*} [Fintype I] (C : I → Finset V) : Finset V :=
  Finset.univ.biUnion C

/-- Crossing a cluster boundary, directly or through one exterior vertex. -/
def channel {I : Type*} [Fintype I] (C : I → Finset V) (ij : I × I) (p : List V) : Prop :=
  ij.1 ≠ ij.2 ∧ ∃ a ∈ C ij.1, ∃ b ∈ C ij.2,
    p = [a,b] ∨ ∃ z ∉ scope C, p = [a,z,b]

open scoped Classical in
noncomputable def footprint (p : List V) := (edges p).toFinset

open scoped Classical in
noncomputable def batchEdges {I : Type*} [Fintype I] (B : Batch I V) :=
  Finset.univ.biUnion (fun ij ↦ (B ij).biUnion footprint)

open scoped Classical in
noncomputable def poolEdges {I : Type*} [Fintype I] (H : I → Col → Finset (Sym2 V)) :=
  Finset.univ.biUnion (fun i ↦ Finset.univ.biUnion (H i))

/-- Packed channels on each ordered cluster pair. `bad` soaks up vertices
that hit the cap in failed tests; their edges can be set aside. -/
structure Packed {I : Type*} [Fintype I] (C : I → Finset V) (E : Finset (Sym2 V))
    (U : Finset V) (B : Batch I V) (bad : Finset V) (s : ℕ) : Prop where
  valid : ∀ ij p, p ∈ B ij → channel C ij p ∧ footprint p ⊆ E
  separated : ∀ i j p q, p ∈ B i → q ∈ B j → (i, p) ≠ (j, q) →
    Disjoint (footprint p) (footprint q)
  capacity : ∀ ij, (B ij).card ≤ 4096 * U.card
  cap : open scoped Classical in ∀ ij x, ((B ij).filter (fun p ↦ x ∈ p)).card ≤ s^778
  bad_sub : bad ⊆ U
  bad_bound : bad.card * s^778 ≤ 3 * (4096 * U.card) * (Fintype.card I)^2
  rich : ∀ ij p, channel C ij p → footprint p ⊆ E →
    Disjoint (footprint p) (batchEdges B) → (∀ x ∈ p, x ∉ bad) →
    (B ij).card = 4096 * U.card

/-- Disjoint internal edge pools and hereditary sparsity of their union. -/
structure Pools {I : Type*} [Fintype I] (E : Finset (Sym2 V)) (C : I → Finset V)
    (H : I → Col → Finset (Sym2 V)) (s : ℕ) : Prop where
  sub : ∀ i c, H i c ⊆ inside E (C i)
  disjoint : ∀ i j c d, (i,c) ≠ (j,d) → Disjoint (H i c) (H j d)
  expansion : ∀ i c, expands (H i c) (C i) (s^940 : ℕ)
  residual : sparse (poolEdges H)

/-- Quantitative richness of the port label in each completed test. -/
def Ports {I : Type*} (B : Batch I V) (lab : V → Label) (N : ℕ) : Prop :=
  open scoped Classical in
  ∀ ij, (B ij).card = 4096 * N → ∀ c : Col,
    4 * N ≤ ((B ij).filter (fun p ↦ ∀ x ∈ p, lab x = (c,false))).card

/-- Size of each prescribed same-label class in the specified test sets. -/
def TestColors (T : Finset (Finset V)) (lab : V → Label) (s : ℕ) : Prop :=
  open scoped Classical in
  ∀ W ∈ T, ∀ c : Col, s^860 ≤ (W.filter (fun v ↦ lab v = (c,true))).card

/-- Simple path joining the ordered terminals. -/
def between (p : List V) (x y : V) : Prop :=
  p.Nodup ∧ p.head? = some x ∧ p.getLast? = some y

/-- An oracle to connect two outside-color terminals with a short path in
one internal pool, avoiding already used edges. -/
def Router {I : Type*} (C : I → Finset V) (H : I → Col → Finset (Sym2 V))
    (lab : V → Label) (s : ℕ) : Prop :=
  ∀ i c (F : Finset (Sym2 V)) x y, x ∈ C i → y ∈ C i → lab x ≠ (c,true) →
    lab y ≠ (c,true) → x ≠ y → F.card ≤ s^1200 →
    (adj F x).card ≤ s^800 → (adj F y).card ≤ s^800 →
    ∃ p : List V, between p x y ∧ p.length ≤ s^130 ∧ (∀ z ∈ p, z ∈ C i) ∧
      (∀ z ∈ p, z ≠ x → z ≠ y → lab z = (c,true)) ∧
      (footprint p ⊆ H i c) ∧ Disjoint (footprint p) F

end Routing
end EG184
