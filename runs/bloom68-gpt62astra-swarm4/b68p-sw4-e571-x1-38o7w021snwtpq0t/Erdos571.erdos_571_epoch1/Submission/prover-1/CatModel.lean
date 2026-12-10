import Submission.PortTopo

/-! # Finite intervals in a uniform caterpillar -/
namespace Erdos571.Cat
open SimpleGraph Finset Function Erdos571.Port

/-- The axis is the subdivided spine, with the nonterminals at multiples of k. A terminal pendant
chain r uses `twig r 0` as its first new vertex and `twig r (k-1)` as its terminal root. -/
inductive Node (R : Type*)
| axis (x : ℕ)
| tooth (u : ℕ)
| twig (r : R) (j : ℕ)
deriving DecidableEq

variable {R : Type*} [Fintype R]

def arc (p : R → ℕ) (k : ℕ) : Node R → Node R → Prop
| .axis x, .axis y => y=x+1
| .axis x, .tooth u => x=u*k
| .axis x, .twig r j => x=p r*k ∧ j=0
| .twig r j, .twig r' j' => r=r' ∧ j'=j+1
| _,_ => False

def tree (p : R → ℕ) (k : ℕ) : SimpleGraph (Node R) := SimpleGraph.fromRel (arc p k)

def depth (p : R → ℕ) (k : ℕ) : Node R → ℕ
| .axis x => x
| .tooth u => u*k+1
| .twig r j => p r*k+(j+1)

def col (p : R → ℕ) (k : ℕ) (x : Node R) : Bool := decide (depth p k x % 2 = 1)

def matchNode {A : Type*} (axis tooth : ℕ → A) (twig : R → ℕ → A) : Node R → A
| .axis x => axis x
| .tooth i => tooth i
| .twig r j => twig r j

/-- Ordinary piece on `[l,u]`: all its axis sites, teeth, and entire attached terminal twigs.
The more general four-boundary piece extends its axis part from `lo` to `hi` (site coordinates)
while keeping the same original marked vertices; new axis pins are explicitly supplied. -/
noncomputable def part (p : R → ℕ) (k l u lo hi : ℕ) (pins : Finset ℕ) : Port.Part (Node R) := by classical
  let axes := (Icc lo hi).image (Node.axis : _ → Node R)
  let teeth := (Icc l u).image (Node.tooth : _ → Node R)
  let rs := univ.filter (fun r : R ↦ l ≤ p r ∧ p r ≤ u)
  let twigs := (rs ×ˢ range k).image (fun z ↦ Node.twig z.1 z.2)
  exact ⟨axes ∪ teeth ∪ twigs, pins.image Node.axis ∪ teeth ∪ rs.image (fun r ↦ Node.twig r (k-1))⟩

noncomputable def reg (p : R → ℕ) (k l u : ℕ) : Port.Part (Node R) := part p k l u (l*k) (u*k) ∅

def InRegions (p : R → ℕ) (k n : ℕ) (B : Port.Part (Node R)) : Prop :=
  ∃ l u, l ≤ u ∧ u ≤ n ∧ B=reg p k l u

variable (p : R → ℕ) (k l u lo hi : ℕ) (pins : Finset ℕ)

@[simp] lemma axis_mem_verts (x : ℕ) : Node.axis x ∈ (part p k l u lo hi pins).verts ↔ lo ≤ x ∧ x ≤ hi := by classical simp [part]
@[simp] lemma tooth_mem_verts (x : ℕ) : Node.tooth x ∈ (part p k l u lo hi pins).verts ↔ l ≤ x ∧ x ≤ u := by classical simp [part]
@[simp] lemma twig_mem_verts (r : R) (j : ℕ) : Node.twig r j ∈ (part p k l u lo hi pins).verts ↔ (l ≤ p r ∧ p r ≤ u) ∧ j < k := by classical simp [part]
@[simp] lemma axis_mem_roots (x : ℕ) : Node.axis x ∈ (part p k l u lo hi pins).roots ↔ x ∈ pins := by classical simp [part]
@[simp] lemma tooth_mem_roots (x : ℕ) : Node.tooth x ∈ (part p k l u lo hi pins).roots ↔ l ≤ x ∧ x ≤ u := by classical simp [part]
@[simp] lemma twig_mem_roots (r : R) (j : ℕ) : Node.twig r j ∈ (part p k l u lo hi pins).roots ↔ (l ≤ p r ∧ p r ≤ u) ∧ j = k-1 := by classical simp [part, eq_comm]

/-- The extended kernel round a consecutive nonempty interval [a,b] of free main vertices
in the ordinary interval [l,u]. The only new pins are the neighboring mains when present. -/
def pinSites (k l u a b : ℕ) : Finset ℕ :=
  (if l < a then {(a-1)*k} else ∅) ∪ (if b < u then {(b+1)*k} else ∅)
noncomputable def kernel (p : R → ℕ) (k l u a b : ℕ) : Port.Part (Node R) :=
  part p k a b (if l < a then (a-1)*k else a*k) (if b < u then (b+1)*k else b*k) (pinSites k l u a b)

end Erdos571.Cat
