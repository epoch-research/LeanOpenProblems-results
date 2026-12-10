import Submission.EG.Defs

/-! Interfaces for local jobs and their simultaneous edge-disjoint routing. -/
namespace EG

structure Ask where
  src : ℕ
  dst : ℕ
  color : Fin 3
  avoid : Finset ℕ
  deriving DecidableEq

structure Task where
  base : Edges ℕ
  req : List Ask
  deriving DecidableEq

def Ask.Fits (a : Ask) (U : Finset ℕ) (col : ℕ → Fin 3) (p : List ℕ) : Prop :=
  p.Nodup ∧ p.head? = some a.src ∧ p.getLast? = some a.dst ∧ p.toFinset ⊆ U ∧
    ∀ x ∈ p, x ≠ a.src → x ≠ a.dst → col x = a.color ∧ x ∉ a.avoid

def Task.result (t : Task) (p : Fin t.req.length → List ℕ) : Edges ℕ :=
  t.base ∪ Finset.univ.biUnion (fun i => pathEdges (p i))

/-- Connectors of one task miss the interiors of other connectors, even if two endpoints coincide. -/
def Task.apart (t : Task) (p : Fin t.req.length → List ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ p i, x ≠ (t.req.get i).src → x ≠ (t.req.get i).dst → x ∉ p j

def Task.sound (t : Task) (U : Finset ℕ) (col : ℕ → Fin 3) : Prop :=
  ∀ p : Fin t.req.length → List ℕ, (∀ i, (t.req.get i).Fits U col (p i)) → t.apart p →
    (∀ i, Disjoint (pathEdges (p i)) t.base) → Piece (t.result p)

def Task.load (t : Task) (x : ℕ) : ℕ := (t.req.filter (fun a => a.src = x ∨ a.dst = x)).length

def bases (D : Finset Task) : Edges ℕ := D.biUnion Task.base
def calls (D : Finset Task) : ℕ := ∑ t ∈ D, t.req.length
def load (D : Finset Task) (x : ℕ) : ℕ := ∑ t ∈ D, t.load x

structure LocalPlan (D : Finset Task) (U : Finset ℕ) (col : ℕ → Fin 3) : Prop where
  good : ∀ t ∈ D, t.sound U col
  dj : (D : Set Task).PairwiseDisjoint Task.base
  ends : ∀ t ∈ D, ∀ a ∈ t.req, a.src ∈ U ∧ a.dst ∈ U

structure Batch where
  paths : List (List ℕ)
  color : Fin 3
  deriving DecidableEq

def first (p : List ℕ) : ℕ := p.headD 0
def last (p : List ℕ) : ℕ := p.getLastD 0

def Batch.edges (b : Batch) : Edges ℕ := b.paths.toFinset.biUnion pathEdges

def Batch.load (b : Batch) (x : ℕ) : ℕ :=
  (b.paths.filter (fun p => first p = x ∨ last p = x)).length

structure Batch.valid (b : Batch) (U : Finset ℕ) (col : ℕ → Fin 3) : Prop where
  ne : b.paths ≠ []
  paths_ok : ∀ p ∈ b.paths, p.Nodup ∧ 2 ≤ p.length ∧ first p ∈ U ∧ last p ∈ U
  separate : b.paths.Pairwise (fun p q => Disjoint p.toFinset q.toFinset)
  misses : ∀ p ∈ b.paths, ∀ x ∈ p, x ∈ U → col x = b.color → x = first p ∨ x = last p

structure Batches (B : Finset Batch) (U : Finset ℕ) (col : ℕ → Fin 3) : Prop where
  valid : ∀ b ∈ B, b.valid U col
  dj : (B : Set Batch).PairwiseDisjoint Batch.edges

def batchEdges (B : Finset Batch) : Edges ℕ := B.biUnion Batch.edges
def batchCalls (B : Finset Batch) : ℕ := ∑ b ∈ B, b.paths.length
def batchLoad (B : Finset Batch) (x : ℕ) : ℕ := ∑ b ∈ B, b.load x

end EG
