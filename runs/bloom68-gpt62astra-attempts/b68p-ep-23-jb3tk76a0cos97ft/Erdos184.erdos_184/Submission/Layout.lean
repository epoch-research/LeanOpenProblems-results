import Submission.Core
import Submission.PathPartition

/-! Common definitions for packing and routing. -/
noncomputable section
open scoped Classical
open SimpleGraph ErdosGallaiPathPartition
namespace EG
universe u
variable {V : Type u}

def Hits (D : Finset V) (e : Sym2 V) := ∃ x ∈ D, x ∈ e

def load (F : ES V) (x : V) := (F.filter (fun e => x ∈ e)).card

def PathE {G : SimpleGraph V} (p : PathPiece G) : ES V := p.walk.edges.toFinset

def OutE [Fintype V] (G : SimpleGraph V) (D S : Finset V) : ES V :=
  (GEdges G).filter (fun e => Hits D e ∧ ¬Hits S e)

/-- Edges available for connectors: meet `S`, but an edge to `W` from outside `S` is protected. -/
def Zone [Fintype V] (G : SimpleGraph V) (S W : Finset V) : ES V :=
  (GEdges G).filter (fun e => Hits S e ∧ (Hits W e → ∀ x ∈ e, x ∈ S))

/-- Classes of compatible ports, with small bins for two-edge connections and a common palette. -/
structure Classes [Fintype V] (G : SimpleGraph V) (A : Finset V) (m : ℕ) where
  D : Finset V
  sub : D ⊆ A
  loss : (A \ D).card ≤ m^999500
  r : ℕ
  rc : r ≤ m^7100
  col : V → ℕ
  lt_col : ∀ x ∈ D, col x < r
  bin : V → ℕ
  bin_lt : ∀ x, bin x < m^30000
  small_bin : ∀ j, (Finset.univ.filter (fun x => bin x = j)).card ≤ m^970002
  ubin : ℕ → ℕ
  wit : ℕ → Finset V
  wit_card : ∀ i < r, (wit i).card = 513
  wit_bin : ∀ i < r, ∀ z ∈ wit i, bin z = ubin i
  wit_adj : ∀ x ∈ D, ∀ z ∈ wit (col x), G.Adj x z
  many : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → col x = col y →
    m^950000 ≤ (Finset.univ.filter (fun z => bin z = ubin (col x) ∧ G.Adj x z ∧ G.Adj y z)).card

namespace Classes
variable [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ} (T : Classes G A m)
def W : Finset V := (Finset.range T.r).biUnion T.wit
end Classes

/-- Abstraction of the deferred-pool construction: a small exceptional graph and a bulk router. -/
structure Layout [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ} (T : Classes G A m) where
  S : Finset V
  H : ES V
  smallS : S.card ≤ m^985000
  smallH : H.card ≤ m^1215000
  lowH : ∀ x ∉ S, load H x ≤ m^333333
  incl_bin : ∀ i < T.r, ∀ z, T.bin z = T.ubin i → z ∈ S
  route : ∀ (p : PathPiece G), PathE p ⊆ OutE G T.D S \ H →
    ∀ x ∈ p.walk.support, ∀ y ∈ p.walk.support, x ∈ T.D \ S → y ∈ T.D \ S → x ≠ y →
    ∀ (F : ES V), F.card ≤ m^1007200 → load F x ≤ m^920000 → load F y ≤ m^920000 →
    ∃ q : G.Walk x y, q.IsPath ∧ 2 ≤ q.length ∧ q.length ≤ 4*T.r ∧
      q.edges.toFinset ⊆ Zone G S T.W \ F ∧ (∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ S)

end EG
