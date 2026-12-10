import Submission.RepairCollar

/-!
# Universal radius obstructions by buffered repair

For every finite graph which is not three-colorable, there is a finite
connected graph injectively homomorphic into it, and a positive integer `t`,
such that the graph is robust against fewer than `t` edge deletions and has
intrinsic radius at most `obstructionRadius t`.

The main induction ranges over all finite graphs, all finite signatures
(including junk pairs), and all binary backgrounds. Its strengthened output
preserves the background outside seed distance `4 * F.card`. No minimality
of the signature and no positive-budget or sharper-radius argument is used.
-/

namespace Erdos74Repair

open SimpleGraph

universe u

/-- A robust neighborhood component directly supplies a radius obstruction.
The maximality of the auxiliary budget bounds the old signature size in
terms of the new positive robustness parameter. -/
theorem obstruction_of_robust_component {V : Type u} [Fintype V]
    (G : SimpleGraph V) (F : Finset (Sym2 V)) (hk : 1 ≤ F.card)
    (C : (G.induce (near G (edgeSeeds F) (4 * F.card))).ConnectedComponent)
    (hrob : Erdos74Radius.EdgeRobust C.toSimpleGraph (repairBudget F.card + 1)) :
    RadiusObstruction G := by
  classical
  let φ := nearComponentEmbedding G (edgeSeeds F) (4 * F.card) C
  refine ⟨C, inferInstance, C.toSimpleGraph, φ.toHom, φ.injective,
    C.connected_toSimpleGraph, repairBudget F.card + 1, by omega, hrob, ?_⟩
  have hrad := nearComponent_edgeSeeds_radius_le G F (4 * F.card) C
  have hbound : 2 * F.card * (2 * (4 * F.card) + 1) ≤
      obstructionRadius (repairBudget F.card + 1) := by
    calc
      _ = 2 * F.card * (8 * F.card + 1) := by ring
      _ ≤ _ := radiusBound_le_obstructionRadius (lt_obstructionBudget_succ hk).le
  exact hrad.trans (by exact_mod_cast hbound)

/-- Strong induction over signature size, simultaneously over all finite
vertex types, graphs, and prescribed binary backgrounds in universe `u`. -/
private theorem repair_induction (k : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (F : Finset (Sym2 V))
      (β : V → Fin 2), F.card = k → BinaryBackground G F β →
        ¬ RadiusObstruction G → Repair G F β := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro V inst G F β hk hβ hno
      by_cases hsmall : k ≤ 1
      · exact repair_of_card_le_one G F β hβ (by omega)
      have hkpos : 1 ≤ F.card := by omega
      let c := repairBudget F.card
      have hc : c < k := by
        change repairBudget F.card < k
        rw [← hk]
        exact repairBudget_lt hkpos
      apply repair_of_component_colorings G F β hβ
      intro C
      have hnotrob : ¬ Erdos74Radius.EdgeRobust C.toSimpleGraph (c + 1) := by
        intro hrob
        exact hno (obstruction_of_robust_component G F hkpos C hrob)
      obtain ⟨Z, hZ, hcol⟩ : ∃ Z : Finset (Sym2 C), Z.card < c + 1 ∧
          (C.toSimpleGraph.deleteEdges Z).Colorable 2 := by
        simpa only [Erdos74Radius.EdgeRobust, not_forall, not_not, exists_prop] using hnotrob
      obtain ⟨γ⟩ := hcol
      refine buffered_component_repair C.toSimpleGraph
        (componentLevel G (edgeSeeds F) (4 * F.card) C)
        (fun v => β v.val.val) γ Z c (4 * F.card)
        (fun {u v} huv => componentLevel_adj_le G (edgeSeeds F) (4 * F.card) C huv)
        ?_ (fun {u v} huv => γ.valid huv) (by omega) (repairBudget_blocks hkpos) ?_
      · intro u v huv hpos
        apply hβ
        apply deleteEdges_adj.mpr
        refine ⟨huv, ?_⟩
        intro he
        have hz := componentLevel_edge_endpoints G F (4 * F.card) C he
        rcases hpos with hu | hv <;> omega
      · intro A F' hF' η hη
        apply ih F'.card (hF'.trans_lt hc) A (C.toSimpleGraph.induce A)
          F' η rfl hη
        intro hobs
        apply hno
        exact (hobs.of_induce A).map
          (nearComponentEmbedding G (edgeSeeds F) (4 * F.card) C).toHom
          (nearComponentEmbedding G (edgeSeeds F) (4 * F.card) C).injective

/-- In the absence of a radius obstruction every binary-background instance
has a buffered repair, uniformly over all signatures and backgrounds. -/
theorem repair_of_not_radiusObstruction {V : Type u} [Finite V]
    (G : SimpleGraph V) (F : Finset (Sym2 V)) (β : V → Fin 2)
    (hβ : BinaryBackground G F β) (hno : ¬ RadiusObstruction G) : Repair G F β := by
  classical
  let : Fintype V := Fintype.ofFinite V
  exact repair_induction F.card V G F β rfl hβ hno

/-- Every finite repair instance either admits the specified buffered repair
or contains a finite connected bounded-radius edge-robust obstruction. -/
theorem repair_or_radiusObstruction {V : Type u} [Finite V]
    (G : SimpleGraph V) (F : Finset (Sym2 V)) (β : V → Fin 2)
    (hβ : BinaryBackground G F β) : Repair G F β ∨ RadiusObstruction G := by
  classical
  by_cases hobs : RadiusObstruction G
  · exact Or.inr hobs
  · exact Or.inl (repair_of_not_radiusObstruction G F β hβ hobs)

/-- Universal radius obstruction for a finite graph which is not
three-colorable. Take the whole edge set as signature and the constant binary
background; a repair would itself be a proper three-coloring. -/
theorem radiusObstruction_of_not_colorable {V : Type u} [Finite V]
    (G : SimpleGraph V) (hG : ¬ G.Colorable 3) : RadiusObstruction G := by
  classical
  let : Fintype V := Fintype.ofFinite V
  by_contra hno
  have hβ : BinaryBackground G G.edgeFinset (fun _ => 0) := by
    intro u v huv
    have : False := by simp at huv
    exact this.elim
  obtain ⟨δ, _⟩ := repair_of_not_radiusObstruction G G.edgeFinset (fun _ => 0) hβ hno
  exact hG ⟨δ⟩

/-- Unpacked API, suitable for composition with the radius-compression
results. Both the witness and its metric are intrinsic to an actual graph,
not a contraction or a quotient of the ambient graph. -/
theorem exists_radius_obstruction {V : Type u} [Finite V]
    (G : SimpleGraph V) (hG : ¬ G.Colorable 3) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (φ : H →g G),
      Function.Injective φ ∧ H.Connected ∧
        ∃ t : ℕ, 0 < t ∧ Erdos74Radius.EdgeRobust H t ∧
          H.radius ≤ (obstructionRadius t : ℕ∞) :=
  radiusObstruction_of_not_colorable G hG

end Erdos74Repair
