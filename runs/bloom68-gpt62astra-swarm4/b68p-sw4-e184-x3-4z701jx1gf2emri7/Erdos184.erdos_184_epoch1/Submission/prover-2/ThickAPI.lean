import Submission.RoutingAPI

/-! # Covering main words by compatible paths routed inside dense cores

At a path index `j` the closing path can use internal edges away from previous
connectors, and a private book of offered intercore edges. All of its interiors
have the helper color absent from the original word. The allowed exceptional
vertices for saturation are endpoints and vertices incident with a private book.
-/
namespace E184.Thick
set_option linter.style.openClassical false
open scoped Classical

/-- Fiber of vertices in a graph region with the prescribed helper color. -/
 def col (W : Nodes) (χ : ℕ → Fin 3) (c : Fin 3) : Nodes := W.filter (fun x => χ x = c)

/-- Vertices of the ambient region meeting at least one edge of `B`. -/
 noncomputable def covered (W : Nodes) (B : Edges) : Nodes := W.filter fun x => ∃ q ∈ B, x ∈ q

/-- One simple main word per index, in one of the three layers. -/
structure Words {J : Type*} [Fintype J] (W : Nodes) (E : Edges) (χ : ℕ → Fin 3) where
  word : J → List ℕ
  c : J → Fin 3
  x : J → ℕ
  y : J → ℕ
  nodup : ∀ j, (word j).Nodup
  start : ∀ j, (word j).head? = some (x j)
  finish : ∀ j, (word j).getLast? = some (y j)
  distinct : ∀ j, x j ≠ y j
  inside : ∀ j u, u ∈ word j → u ∈ W ∧ χ u ≠ c j
  separate : Pairwise fun i j => Disjoint (pedges (word i)) (pedges (word j))
  span : Finset.univ.biUnion (fun j => pedges (word j)) = E
  ends : ∀ z ∈ W, (Finset.univ.filter (fun j => x j = z ∨ y j = z)).card ≤ 15

/-- A book is an independent private selection of inter-core edges for each main path. -/
structure Books {J : Type*} [Fintype J] (W : Nodes) (R : Edges) (χ : ℕ → Fin 3)
    (c : J → Fin 3) (L : ℕ) where
  B : J → Edges
  sub : ∀ j, B j ⊆ R
  separate : Pairwise fun i j => Disjoint (B i) (B j)
  color : ∀ j q, q ∈ B j → ∀ z ∈ q, χ z = c j
  load : ∀ z ∈ W, (Finset.univ.filter (fun j => z ∈ covered W (B j))).card ≤ L

/-- Exceptional vertices may already be saturated when processing `j`. -/
def exceptional {J : Type*} [Fintype J] {W E R χ L}
    (P : Words (J := J) W E χ) (V : Books W R χ P.c L) (j : J) (z : ℕ) : Prop :=
  z = P.x j ∨ z = P.y j ∨ z ∈ covered W (V.B j)

/-- Result of the cross-main pass. `I` is internal core edges and `R` is reserves;
using fewer than all private book edges poses no problem. -/
def MainResult (W : Nodes) (E I R : Edges) (n loss : ℕ) : Prop :=
  ∃ ii rr : Edges, ii ⊆ I ∧ rr ⊆ R ∧ (∀ z ∈ W, (nbrs W ii z).card ≤ loss) ∧
    HasParts ((E ∪ ii) ∪ rr) n

end E184.Thick
