import Submission.EightCoreThetaLocal

/-!
# Greedy colorings of the local heavy-codegree graphs

A finite graph of maximum degree two is three-colorable by greedy extension.
For a theta-free bipartite host, the local obstruction of
`EightCoreThetaLocal` makes this applicable inside every neighborhood.
-/
open SimpleGraph
namespace Erdos713EightCoreTheta
open Erdos713EightCore

open scoped Classical in
/-- A finite graph of maximum degree at most two has a proper three-coloring.
    The proof greedily extends a coloring along an arbitrary finite vertex
    set, using that at most two colors are already used by neighbors. -/
theorem three_color_of_degree_le_two {W : Type*} [Fintype W] (J : SimpleGraph W)
    (hdeg : ∀ w, J.degree w ≤ 2) :
    ∃ f : W → Fin 3, ∀ u v, J.Adj u v → f u ≠ f v := by
  classical
  have aux (s : Finset W) : ∃ f : W → Fin 3,
      ∀ u ∈ s, ∀ v ∈ s, J.Adj u v → f u ≠ f v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      let N : Finset W := (J.neighborFinset a) ∩ s
      have hN : N.card ≤ 2 := by
        calc
          N.card ≤ (J.neighborFinset a).card := Finset.card_le_card (Finset.inter_subset_left)
          _ = J.degree a := J.card_neighborFinset_eq_degree a
          _ ≤ 2 := hdeg a
      have himage : (N.image f).card ≤ 2 := (Finset.card_image_le).trans hN
      have hsmall : (N.image f).card < (Finset.univ : Finset (Fin 3)).card := by
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
      let g := Function.update f a c
      refine ⟨g, ?_⟩
      intro u hu v hv huv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (J.irrefl huv).elim
      · have hvN : v ∈ N := by
          simp only [N, Finset.mem_inter, J.mem_neighborFinset]
          exact ⟨huv, hv⟩
        have hcv : c ≠ f v := by
          intro he
          apply hc
          exact Finset.mem_image.mpr ⟨v, hvN, he.symm⟩
        simpa only [g, Function.update_self, Function.update_of_ne huv.ne'] using hcv
      · have huN : u ∈ N := by
          simp only [N, Finset.mem_inter, J.mem_neighborFinset]
          exact ⟨huv.symm, hu⟩
        have hcu : c ≠ f u := by
          intro he
          apply hc
          exact Finset.mem_image.mpr ⟨u, huN, he.symm⟩
        simpa only [g, Function.update_self, Function.update_of_ne huv.ne] using hcu.symm
      · have hua : u ≠ a := fun h => ha (h ▸ hu)
        have hva : v ≠ a := fun h => ha (h ▸ hv)
        simpa only [g, Function.update_of_ne hua, Function.update_of_ne hva] using hf u hu v hv huv
  obtain ⟨f, hf⟩ := aux Finset.univ
  exact ⟨f, fun u v h => hf u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩

open scoped Classical in
/-- The heavy graph induced on each neighborhood has degree at most two. -/
theorem induced_heavy_degree_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) (v : V)
    (u : G.neighborSet v) :
    ((Erdos713ThreeSide.heavyGraph G 0).induce (G.neighborSet v)).degree u ≤ 2 := by
  classical
  let J : SimpleGraph (G.neighborSet v) :=
    (Erdos713ThreeSide.heavyGraph G 0).induce (G.neighborSet v)
  let f : J.neighborSet u → (heavyNeighbors G v u.val) := fun w => by
    have hwv : w.val.val ∈ G.neighborFinset v := by
      exact (G.mem_neighborFinset v w.val.val).mpr w.val.property
    have hwheavy : (Erdos713ThreeSide.heavyGraph G 0).Adj u.val w.val.val := w.property
    exact ⟨w.val.val, Finset.mem_filter.mpr ⟨hwv, hwheavy⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (heavyNeighbors G v u.val) => z.val) he
  have hcard := Fintype.card_le_of_injective f hf
  rw [J.card_neighborSet_eq_degree, Fintype.card_coe] at hcard
  exact hcard.trans (heavyNeighbors_card_le_two G hbip hfree u.property.symm)

open scoped Classical in
/-- For every vertex, its neighborhood can be three-colored so that heavy
    pairs have different colors. -/
theorem neighborhood_heavy_three_color {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : Theta333.Free G) (v : V) :
    ∃ f : G.neighborSet v → Fin 3,
      ∀ a b, (Erdos713ThreeSide.heavyGraph G 0).Adj a.val b.val → f a ≠ f b := by
  classical
  let J := (Erdos713ThreeSide.heavyGraph G 0).induce (G.neighborSet v)
  obtain ⟨f, hf⟩ := three_color_of_degree_le_two J (induced_heavy_degree_le_two G hbip hfree v)
  exact ⟨f, hf⟩

#print axioms three_color_of_degree_le_two
#print axioms induced_heavy_degree_le_two
#print axioms neighborhood_heavy_three_color
end Erdos713EightCoreTheta
