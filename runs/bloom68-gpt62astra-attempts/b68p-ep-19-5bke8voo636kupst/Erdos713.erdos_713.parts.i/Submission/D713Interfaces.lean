import Submission.D713Defs

/-! Independent ingredients for the finite obstruction. These predicates are not axioms. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Filter SimpleGraph
open scoped Classical Topology

namespace D713

/-- Asymptotic upper bound for square books. -/
def UpperBook (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (bookCount k).Free G → score G < bkCoeff k + ε

/-- At the limiting coefficient there is a near-full square-free-base clone subgraph. -/
def StableBook (k : ℕ) : Prop :=
  ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → ∀ G : (i : ℕ) → SimpleGraph (Fin (n i)),
    (∀ i, (bookCount k).Free (G i)) → Tendsto (fun i ↦ score (G i)) atTop (𝓝 (bkCoeff k)) →
    ∃ (m : ℕ → ℕ) (Q : (i : ℕ) → SimpleGraph (Fin (m i))),
      (∀ i, SquareFree (Q i)) ∧ (∀ i, blow (Q i) k ⊑ G i) ∧
      Tendsto (fun i ↦ (m i : ℝ)*k / n i) atTop (𝓝 1) ∧
      Tendsto (fun i ↦ score (Q i)) atTop (𝓝 (1/2:ℝ))

/-- Arithmetic rigidity on the square-free base. -/
def RigidSplit : Prop :=
  ∀ (m : ℕ → ℕ), Tendsto m atTop atTop → ∀ Q : (i : ℕ) → SimpleGraph (Fin (m i)),
    (∀ i, SquareFree (Q i)) → (∀ i, Split.Free (Q i)) →
    Tendsto (fun i ↦ score (Q i)) atTop (𝓝 (1/2:ℝ)) → BinaryOrder m

/-- Even-field polarity lower bound, on some unbounded sequence. -/
def SplitHigh : Prop :=
  ∃ (m : ℕ → ℕ) (Q : (i : ℕ) → SimpleGraph (Fin (m i))),
    Tendsto m atTop atTop ∧ (∀ i, SquareFree (Q i)) ∧ (∀ i, Split.Free (Q i)) ∧
    Tendsto (fun i ↦ score (Q i)) atTop (𝓝 (1/2:ℝ))

/-- Delete a negligible fraction of the square-scale edges to eliminate books. -/
def Transfer {V : Type} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), H.Free G →
    ∃ K : SimpleGraph (Fin n), K ≤ G ∧ (bookCount k).Free K ∧ score G ≤ score K + ε

/-- Containment tests in a square-free clone host (allowing low base degrees in the forward test). -/
def TestsSplit {V : Type} (H : SimpleGraph V) (k : ℕ) : Prop :=
  (∀ m (Q : SimpleGraph (Fin m)), SquareFree Q → H ⊑ blow Q k → Split ⊑ Q) ∧
  ∃ d : ℕ, ∀ m (Q : SimpleGraph (Fin m)), SquareFree Q →
    (∀ x, Q.degree x = 0 ∨ d ≤ Q.degree x) → Split ⊑ Q → H ⊑ blow Q k

/-- A finite connected gadget is not required for the contradiction, just a finite bipartite one. -/
def Encodes (k : ℕ) : Prop :=
  ∃ (q : ℕ) (H : SimpleGraph (Fin q)), H.IsBipartite ∧ 2 ≤ H.edgeFinset.card ∧
    TestsSplit H k ∧ Transfer H k

end D713
