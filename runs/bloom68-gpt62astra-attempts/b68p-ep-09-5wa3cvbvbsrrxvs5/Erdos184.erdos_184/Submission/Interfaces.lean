import Submission.Cost
import Submission.PacketCutLocator

/-! Interfaces for the edge-bag, cut-density and routing arguments. -/
namespace EG
open SimpleGraph Finset
open scoped Classical
noncomputable section

/-- A uniform edge-expansion bound on the vertex type (including any isolated points). -/
def Expands {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ X : Finset V, X.Nonempty → 2 * X.card ≤ Fintype.card V →
    s * X.card ≤ PacketCut.links G X (univ \ X)

def StrongPay : Prop := ∃ N A : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
  N ≤ Fintype.card V → Expands G ((Fintype.card V : ℝ) ^ (0.99 : ℝ)) →
  q G ≤ A * Fintype.card V

def usedGraph {V I : Type*} {G : SimpleGraph V} {x y : I → V} (p : ∀ i, G.Walk (x i) (y i)) : SimpleGraph V :=
  fromEdgeSet {e | ∃ i, e ∈ (p i).edges}

def Router : Prop := ∀ {V I : Type} [Fintype V] [Fintype I] (G : SimpleGraph V)
    (s M : ℝ) (P : Finset V) (batch : I → ℕ) (x y : I → V),
  let b : ℝ := Fintype.card V
  let L := 10*b/s + 10
  Expands G s → 10^6 ≤ s → s ≤ b → 0 ≤ M → 10^6 * L * (M+s) ≤ s^2 →
  P.card * s ≤ 64*M → (Fintype.card I : ℝ) ≤ M →
  (∀ i, x i ≠ y i ∧ x i ∉ P ∧ y i ∉ P) →
  (∀ v, ((univ.filter (fun i ↦ x i = v ∨ y i = v)).card : ℝ) ≤ s/64) →
  (∀ k, ((univ.filter (fun i ↦ batch i = k)).card : ℝ) ≤ 2+M/b) →
  (∀ i j, i ≠ j → batch i = batch j → Disjoint ({x i, y i} : Finset V) {x j, y j}) →
  ∃ p : ∀ i, G.Walk (x i) (y i), (∀ i, (p i).IsPath) ∧
    (∀ i, Disjoint (p i).support.toFinset P) ∧
    (∀ i j, i ≠ j → Disjoint (p i).edges.toFinset (p j).edges.toFinset) ∧
    (∀ i j, i ≠ j → batch i = batch j → Disjoint (p i).support.toFinset (p j).support.toFinset) ∧
    Expands (G \ usedGraph p) (3*s/4)

def Contract (H K N : ℕ) : Prop := ∀ (X : Model) (B D : Finset (Fin X.n)) (u : ℝ),
  let b : ℝ := B.card
  let s := b*u/2
  let M := PacketCut.links X.graph B (univ \ D)
  let L := 10*b/s+10
  B ⊆ D → N ≤ B.card → D.card ≤ K*B.card → PacketCut.CutDense X.graph u B →
  10^6 ≤ s → s ≤ b → 10^6 * L * (M+s) ≤ s^2 → b^(0.99 : ℝ) ≤ 3*s/4 →
  ∃ Y : Model, Y.n < X.n ∧ X.val ≤ Y.val + H*(X.n-Y.n)

def OrderLoss (H N : ℕ) : Prop := ∀ X : Model, N ≤ X.n →
  (X.n : ℝ)^2 ≤ 2*(X.m : ℝ)*(Real.log (2*(X.n : ℝ)))^6 →
  ∃ Y : Model, Y.n < X.n ∧ X.val ≤ Y.val + H*(X.n-Y.n)

/-- A single circumference extraction and DFS division before contraction. -/
def BagSplit : Prop := ∀ (X : Model) (i : ℕ), 2*X.m ≤ X.n*(2^i) →
  ∃ bs : List Model,
    (∀ Y ∈ bs, Y.n ≤ 10*(2^i)*(1+i)^4) ∧
    (1+i)^2 * (bs.map Model.n).sum ≤ ((1+i)^2+1)*X.n ∧
    (1+i)^2 * X.val ≤ (1+i)^2 * (bs.map Model.val).sum + X.n
end
end EG
