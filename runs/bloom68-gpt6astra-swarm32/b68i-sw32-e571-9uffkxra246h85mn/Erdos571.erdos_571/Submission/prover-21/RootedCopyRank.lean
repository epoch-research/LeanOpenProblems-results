import Submission.RootedCopyGerms
import Submission.ColoredUnionData
import Submission.CoefficientRowValues
import Submission.CoordinateDeficit

/-!
# Independent rooted copies and the coordinate budget

A finite family of rooted copies may overlap arbitrarily. Balancedness bounds
its geometric coordinates by its edge-equation count and the fixed root
coordinates. Independent polynomial-evaluation equations then bound the number
of coordinates that can be algebraically independent together with the
coefficient vector.
-/

namespace Erdos571.RootedCopyRank

open Finset RootedCopyGerms CoefficientRows
open ColoredUnionData ColoredEdgePoints

open scoped Classical in
/-- In a balanced rooted polynomial graph, jointly independent selected coordinates
of copies can number at most the scalar coordinates of the prescribed roots. -/
theorem card_independent_copies_le_roots
    {k L J κ η V : Type*} [Field k] [Field L] [Algebra k L]
    [Fintype J] [Fintype κ] [Fintype η] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V) (side : V → Bool)
    (d : ℕ) [Fintype (MonomialIndex (η ⊕ η) d)]
    (c : κ × MonomialIndex (η ⊕ η) d → L) (r : RootCoord R η → L)
    (x : J → FreeCoord R η → L)
    (hx : ∀ j, x j ∈ colorFiber G R Subtype.val side c r)
    (hG : BalancedUnion.HasDensity (Fintype.card κ) (Fintype.card η)
      R.toFinset univ G.edgeFinset)
    (hd : Fintype.card J * G.edgeFinset.card - 1 ≤ d)
    (i : FreeCoord R η)
    (hind : AlgebraicIndependent k (Sum.elim c (fun j => x j i))) :
    Fintype.card J ≤ Fintype.card η * R.toFinset.card := by
  classical
  let f : J → V ↪ Bool × (η → L) := fun j =>
    BalancedUnion.coloredEmbedding side (coordinates R r (x j)) (hx j).2.1
  let S := vertices univ f
  let E := edges G univ f
  have hproper : ∀ j ∈ (univ : Finset J), ∀ u v,
      G.Adj u v → (f j u).1 ≠ (f j v).1 := by
    intro j _ u v huv
    exact (hx j).1 u v huv
  have hcross : ∀ e ∈ E, e ∈ (crossGraph (η → L)).edgeSet :=
    edges_cross G univ f hproper
  have hend : ∀ e ∈ E, ∀ v ∈ e, v ∈ S := edge_endpoints G univ f
  let C := coordinateField k S
  let points : E → (η ⊕ η) → C := pointInField k S E hcross hend
  have hpoints : Function.Injective points := pointInField_injective S E hcross hend
  have hedge : E.card ≤ Fintype.card J * G.edgeFinset.card := by
    simpa only [card_univ] using card_edges_le G (univ : Finset J) f
  have hdegree : Fintype.card E - 1 ≤ d := by
    rw [Fintype.card_coe]
    exact (Nat.sub_le_sub_right hedge 1).trans hd
  have heval : ∀ a e, value (Subtype.val : MonomialIndex (η ⊕ η) d → _)
      (fun m => c (a, m)) (evaluationEmbedding E hcross e) = 0 := by
    intro a e
    apply evaluation_property G univ f hproper
      (fun p => value (Subtype.val : MonomialIndex (η ⊕ η) d → _)
        (fun m => c (a, m)) p = 0) ?_ e
    intro j _ u v huv
    exact (hx j).2.2 u v huv a
  have hzero : ∀ a e, ∑ m : MonomialIndex (η ⊕ η) d,
      c (a, m) * m.val.prod (fun v n => algebraMap C L (points e v) ^ n) = 0 := by
    intro a e
    exact heval a e
  obtain ⟨rows, hrows, hrowzero⟩ :=
    exists_independent_systemRows_of_values_zero points hpoints d hdegree c hzero
  let y : S × η → L := coordinateValue S
  let selected : J → S × η := fun j =>
    coordinateLabel univ f j (mem_univ _) i.1.val i.2
  have hselected : y ∘ selected = fun j => x j i := by
    funext j
    change coordinates R r (x j) i.1.val i.2 = x j i
    simp only [coordinates, i.1.property, ↓reduceDIte]
  have hrank : Fintype.card J + Fintype.card (κ × E) ≤ Fintype.card (S × η) := by
    apply CoordinateDeficit.card_constraints_add_independent_le_coordinates
      c y selected ?_ rows hrows hrowzero
    simpa only [hselected] using hind
  let rootValue : V → Bool × (η → L) :=
    fun v => (side v, coordinates R r (fun _ => 0) v)
  have hroots : ∀ j ∈ (univ : Finset J), ∀ v ∈ R.toFinset, f j v = rootValue v := by
    intro j _ v hv
    have hvr : v ∈ R := Set.mem_toFinset.mp hv
    apply Prod.ext
    · rfl
    · funext z
      change coordinates R r (x j) v z = coordinates R r (fun _ => 0) v z
      simp only [coordinates, hvr, ↓reduceDIte]
  have hbudget : Fintype.card (S × η) ≤
      Fintype.card (κ × E) + Fintype.card η * R.toFinset.card :=
    coordinate_budget G R.toFinset hG univ f rootValue hroots
  omega

end Erdos571.RootedCopyRank
