import Submission.Router

noncomputable section
open scoped Classical
namespace Erdos571.Paths

/-- All oriented simple paths of length `j`. The order in a list is the orientation. -/
def paths {V : Type} [Fintype V] (G : SimpleGraph V) (j : ℕ) : Finset (List V) :=
  ((Finset.univ : Finset (Fin (j+1) → V)).image List.ofFn).filter (fun p => p.Nodup ∧ p.IsChain G.Adj)

def between {V : Type} (S : Finset (List V)) (x y : V) : Finset (List V) :=
  S.filter (fun p => p.head? = some x ∧ p.getLast? = some y)

/-- A hierarchy of selected good paths, with a bound on each pair multiplicity. -/
def bounded {V : Type} (S : ℕ → Finset (List V)) (L j : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < j → ∀ x y, (between (S i) x y).card ≤ L

/-- Paths whose proper nontrivial pieces are all good. -/
def adm {V : Type} [Fintype V] (G : SimpleGraph V) (S : ℕ → Finset (List V)) (j : ℕ) : Finset (List V) :=
  (paths G j).filter (fun p => ∀ i, 1 ≤ i → i < j → ∀ z, z+i ≤ j → ((p.drop z).take (i+1)) ∈ S i)

def heavy {V : Type} [Fintype V] (G : SimpleGraph V) (S : ℕ → Finset (List V)) (j T : ℕ) : Finset (List V) :=
  (adm G S j).filter (fun p => ∃ x y, p.head? = some x ∧ p.getLast? = some y ∧ T ≤ (between (adm G S j) x y).card)

end Erdos571.Paths
