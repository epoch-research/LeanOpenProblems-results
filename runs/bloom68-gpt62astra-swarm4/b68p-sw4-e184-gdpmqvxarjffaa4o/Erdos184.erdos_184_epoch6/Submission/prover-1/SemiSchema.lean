import Submission.SemiInfrastructure
import Submission.StrongLink

namespace Erdos184.Semi
open Finset SimpleGraph
open scoped Classical

/-- A first-stage partition supporting even-length virtual routes inside each block. -/
structure RegionAtlas {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) (r : ℕ) where
  F : SimpleGraph V
  blocks : Finset (Finset V)
  reserve : Finset V
  nblocks : blocks.card ≤ r^3
  ins : ∀ p ∈ blocks, p ⊆ A
  disj : ∀ p ∈ blocks, ∀ q ∈ blocks, p ≠ q → Disjoint p q
  missing : (A \ blocks.biUnion id).card ≤ r^820
  rsize : reserve.card ≤ r^950
  forks : ForkReservoir G F reserve (r^690)
  atlas : ∀ p ∈ blocks, Nonempty (LocalAtlas F p reserve (r^3) (r^690))

/-- Ordered edges between two vertex sets. -/
noncomputable def across {V : Type*} (G : SimpleGraph V) (p q : Finset V) : Finset (V × V) :=
  (p ×ˢ q).filter (fun e => G.Adj e.1 e.2)

@[simp] lemma mem_across {V : Type*} {G : SimpleGraph V} {p q : Finset V} {e : V×V} :
    e ∈ across G p q ↔ e.1 ∈ p ∧ e.2 ∈ q ∧ G.Adj e.1 e.2 := by
  simp [across,and_assoc]

def FiberBound {V : Type*} (T : Finset (V×V)) (t : ℕ) : Prop :=
  (∀ x : V, (T.filter (fun e => e.1 = x)).card ≤ t) ∧
  (∀ x : V, (T.filter (fun e => e.2 = x)).card ≤ t)

/-- Wiring between the blocks. Heavy pairs provide a fresh crossing edge with each end in
`reserve`. Weak pairs have few total edges and low maximum degree after avoiding `drop`. -/
structure CrossData {V : Type*} (G : SimpleGraph V) (P : Finset (Finset V)) (r : ℕ) where
  J : SimpleGraph ↥P
  reserve : Finset V
  drop : Finset V
  tiny : (reserve ∪ drop).card ≤ r^995
  link : ∀ i j : ↥P, J.Adj i j → ∃ T ⊆ across G (i.val ∩ reserve) (j.val ∩ reserve),
    r^1075 ≤ T.card ∧ FiberBound T (r^600)
  weak : ∀ i j : ↥P, i ≠ j → ¬ J.Adj i j →
    (across G (i.val \ drop) (j.val \ drop)).card ≤ r^1120 ∧
    FiberBound (across G (i.val \ drop) (j.val \ drop)) (r^400)

/-- Numerical bounds for the weak edges of a single ordered pair of final labels. -/
structure WeakPair {V : Type*} (G : SimpleGraph V) (B : Finset V) (σ : V → Finset V) (r : ℕ) : Prop where
  weak : ∀ {a b : Finset V}, a ≠ b →
    let E := across G (B.filter (fun v => σ v = a)) (B.filter (fun v => σ v = b))
    E.card ≤ r^1126 ∧ FiberBound E (r^403)

/-- Oracle for rerouting endpoints of the same label. `U` records already committed edges, `Z`
records vertices to avoid except the two terminals. Every output path has a fresh interior. -/
def Router {V : Type*} [Fintype V] (G : SimpleGraph V) (B : Finset V) (σ : V → Finset V) (r : ℕ) : Prop :=
  ∀ (u v : V), u ∈ B → v ∈ B → u ≠ v → σ u = σ v → ∀ (Z : Finset V) (U : SimpleGraph V),
    Z.card ≤ r^460 → U.edgeFinset.card ≤ r^1040 → U.degree u ≤ r^640 → U.degree v ≤ r^640 →
    (∀ x ∉ Z, U.degree x ≤ r^640) → ∃ p : (G \ U).Walk u v, p.IsPath ∧
      2 ≤ p.length ∧ p.length ≤ r^7 ∧ ∀ x ∈ p.support, x = u ∨ x = v ∨ (x ∉ B ∧ x ∉ Z)

/-- Interface between the geometric and demand/preprocessing stages. -/
structure Prepared {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) (r : ℕ) where
  B : Finset V
  tag : V → Finset V
  hB : B ⊆ A
  big : A.card ≤ 2*B.card
  tags : (B.image tag).card ≤ r^3
  sparse : WeakPair G B tag r
  router : Router G B tag r

end Erdos184.Semi
