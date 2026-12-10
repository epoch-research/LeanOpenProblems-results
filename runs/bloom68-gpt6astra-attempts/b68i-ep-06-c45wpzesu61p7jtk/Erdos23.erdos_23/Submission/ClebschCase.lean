import Submission.CutBounds
/-!
# The Clebsch-homomorphic case of Erdős problem 23

The vertices are four Boolean coordinates, and adjacent vertices differ in
exactly one or all four coordinates. Five parity cuts make each edge
monochromatic at most once. Together with the neighborhood-cut estimate,
this proves the requested bound for every graph mapping to this template.
No claim is made that arbitrary triangle-free graphs admit such a map.
-/
open SimpleGraph
open scoped BigOperators
namespace Erdos23CutCriterion
abbrev ClebschVertex := Fin 4 → Bool

def clebschAdj (a b : ClebschVertex) : Prop :=
  (Finset.univ.filter (fun i => a i ≠ b i)).card = 1 ∨
  (Finset.univ.filter (fun i => a i ≠ b i)).card = 4

instance : DecidableRel clebschAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def clebschColor (i : Fin 5) (a : ClebschVertex) : Bool :=
  decide ((∑ j : Fin 4, if j.val = i.val then 0 else if a j then 1 else 0) % 2 = 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem clebsch_no_triangle : ∀ a b c : ClebschVertex,
    clebschAdj a b → clebschAdj a c → ¬clebschAdj b c := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem clebsch_one_bad_cut : ∀ a b : ClebschVertex, clebschAdj a b →
    (Finset.univ.filter fun i : Fin 5 => clebschColor i a = clebschColor i b).card ≤ 1 := by
  decide

/-- Triangle-freeness pulls back along a map into the Clebsch relation. -/
theorem cliqueFree_of_clebsch_map {V : Type*} (G : SimpleGraph V)
    (f : V → ClebschVertex)
    (hf : ∀ u v, G.Adj u v → clebschAdj (f u) (f v)) :
    G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := G.is3Clique_iff.mp hs
  exact clebsch_no_triangle (f u) (f v) (f w)
    (hf u v huv) (hf u w huw) (hf v w hvw)

open scoped Classical in
/-- Erdős's bound for any graph on `5*n` vertices mapping to the Clebsch graph.
The map is an additional hypothesis, not a consequence of triangle-freeness. -/
theorem bipartization_of_clebsch_map {V : Type*} [Fintype V] (n : ℕ)
    (G : SimpleGraph V) (hcard : Fintype.card V = 5 * n)
    (f : V → ClebschVertex)
    (hf : ∀ u v, G.Adj u v → clebschAdj (f u) (f v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  apply bipartization_of_five_cuts n G hcard (cliqueFree_of_clebsch_map G f hf)
  refine ⟨fun i v => clebschColor i (f v), ?_⟩
  intro u v huv
  exact clebsch_one_bad_cut (f u) (f v) (hf u v huv)

private def codeToClebsch (a : Fin 5 → Bool) : ClebschVertex := fun j =>
  xor (a j.castSucc) (decide ((∑ k : Fin 4, if a k.castSucc then 1 else 0) % 2 = 1))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma codeToClebsch_adj : ∀ a b : Fin 5 → Bool,
    (Finset.univ.filter fun i => a i = b i).card ≤ 1 →
      clebschAdj (codeToClebsch a) (codeToClebsch b) := by
  decide
open scoped Classical in
/-- The five-cut assumption is exactly the existence of a Clebsch map. -/
theorem five_cuts_iff_clebsch_map {V : Type*} (G : SimpleGraph V) :
    (∃ c : Fin 5 → V → Bool, ∀ u v, G.Adj u v →
      (Finset.univ.filter fun i => c i u = c i v).card ≤ 1) ↔
    (∃ f : V → ClebschVertex, ∀ u v, G.Adj u v → clebschAdj (f u) (f v)) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v => codeToClebsch (fun i => c i v), ?_⟩
    intro u v huv
    exact codeToClebsch_adj _ _ (hc u v huv)
  · rintro ⟨f, hf⟩
    refine ⟨fun i v => clebschColor i (f v), ?_⟩
    intro u v huv
    exact clebsch_one_bad_cut _ _ (hf u v huv)

end Erdos23CutCriterion
