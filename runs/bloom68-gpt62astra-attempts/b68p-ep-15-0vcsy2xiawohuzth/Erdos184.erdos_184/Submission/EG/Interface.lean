import Submission.EG.Bipartite

/-! Common combinatorial interfaces for local routing and the global reduction. -/
open SimpleGraph
open scoped Classical
namespace Research184
variable {V : Type*} [Fintype V]

def Good (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
    IsDecomposition G D ∧ D.card ≤ k

def inside (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ A ∧ y ∈ A
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun _x h => G.irrefl h.1

noncomputable def links (G : SimpleGraph V) (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)

def Expands (G : SimpleGraph V) (C : Finset V) (σ : ℕ) : Prop :=
  ∀ X ⊆ C, σ * min X.card (C \ X).card ≤ (links G X (C \ X)).card

/-- Requests are ordered pairs (possibly with repetitions in the list of requests).
A bank returns disjoint private supplies, supported in the bank plus the two ports. -/
def CanSwitch (G : SimpleGraph V) (C U : Finset V) (maxReq maxLoad : ℕ) : Prop :=
  ∀ (m : ℕ) (x y : Fin m → V), m ≤ maxReq →
    (∀ i, x i ∈ C \ U ∧ y i ∈ C \ U) →
    (∀ v, (Finset.univ.filter (fun i => x i = v ∨ y i = v)).card ≤ maxLoad) →
    ∃ L : Fin m → SimpleGraph V,
      (∀ i, L i ≤ G ∧ (L i).Reachable (x i) (y i) ∧
        ∀ a b, (L i).Adj a b → (a ∈ U ∨ b ∈ U) ∧
          a ∈ insert (x i) (insert (y i) U) ∧ b ∈ insert (x i) (insert (y i) U)) ∧
      (∀ i j, i ≠ j → Disjoint (L i) (L j))

structure ClientPath (G : SimpleGraph V) where
  s : V
  t : V
  walk : G.Walk s t
  path : walk.IsPath
  diff : s ≠ t

noncomputable def ClientPath.graph {G : SimpleGraph V} (p : ClientPath G) : SimpleGraph V :=
  p.walk.toSubgraph.spanningCoe

/-- Multiple disjoint expanding parts capture most of a locally dense target set. -/
def Clusters (G : SimpleGraph V) (T : Finset V) (t q : ℕ) (C : Fin q → Finset V) : Prop :=
  q ≤ t^51 ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
  (∀ i, t^950 ≤ (C i).card ∧ Expands G (C i) (t^950)) ∧
  (Fintype.card V) ≤ 8 * (T ∩ Finset.univ.biUnion C).card

/-- To route crossings from paths in a client set `B`, reserve equally many shadow edges
outside `B` (only one per path and ordered cluster-pair will be used). -/
def Shadow (G : SimpleGraph V) {q : ℕ} (C U : Fin q → Finset V) (B : Finset V)
    (F : Fin q → Fin q → Finset (V × V)) (t : ℕ) : Prop :=
  (∀ i j, i < j → F i j ⊆ links G (C i \ (U i ∪ B)) (C j \ (U j ∪ B))) ∧
  (∀ i j, i < j → min (20 * Fintype.card V) (links G (C i ∩ B) (C j ∩ B)).card ≤ (F i j).card) ∧
  (∀ i j, i < j → ∀ v, ((F i j).filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ t^250)

end Research184

open SimpleGraph
open scoped Classical
namespace Research184
variable {V : Type*} [Fintype V]

/-- Shadow links for an already selected family of disjoint paths. -/
def OutsideSupply (G : SimpleGraph V) (B : Finset V) {k : ℕ} (P : Fin k → ClientPath (inside G B))
    (L : Fin k → SimpleGraph V) : Prop :=
  (∀ i, L i ≤ G ∧ (L i).Reachable (P i).s (P i).t ∧
    ∀ v w, (L i).Adj v w → (v ∉ B ∨ w ∉ B) ∧ (v ∈ B → v = (P i).s ∨ v = (P i).t)) ∧
  (∀ i j, i ≠ j → Disjoint (L i) (L j))

/-- Sparse remainder and bounded port load. -/
def ClientSystem (G : SimpleGraph V) {k : ℕ} (P : Fin k → ClientPath G) : Prop :=
  k ≤ 20 * Fintype.card V ∧
  (∀ v, (Finset.univ.filter (fun i => (P i).s = v ∨ (P i).t = v)).card ≤ 20) ∧
  (∀ i j, i ≠ j → Disjoint (P i).graph (P j).graph) ∧
  (G \ ⨆ i, (P i).graph).edgeFinset.card ≤ 20 * Fintype.card V

/-- Deleting all edges of `J` isolates `B`. -/
def Retires (G J : SimpleGraph V) (B : Finset V) : Prop :=
  J ≤ G ∧ ∀ {v w}, v ∈ B → G.Adj v w → J.Adj v w

end Research184
