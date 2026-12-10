import Submission.Stages

/-! # Vertex regions of the graph of rich class pairs

A region consists of the vertices of `W` whose class belongs to one connected
component. Only class pairs with fewer than `n^1.50` edges can contribute to
the complement of the region-internal graphs.
-/

namespace EG.Route.RichComponents

variable {V : Type*} [DecidableEq V]

private theorem edgesBetween_comm (E : ES V) (C D : Finset V) :
    Classes.edgesBetween E C D = Classes.edgesBetween E D C := by
  ext e
  simp only [Classes.mem_edgesBetween]
  constructor <;> rintro ⟨he, a, ha, b, hb, h⟩ <;>
    exact ⟨he, b, hb, a, ha, h.trans Sym2.eq_swap⟩

/-- Class vertices, not individual vertices of `W`, carry the rich adjacency. -/
private def graph (n : ℕ) (E : ES V) (P : Finset (Finset V)) : SimpleGraph ↥P where
  Adj C D := Rich n E C.val D.val
  symm := ⟨fun C D h => ⟨h.1.symm, by rw [edgesBetween_comm E D.val C.val]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Use the support of a *simple* path of classes. Its tail, even for a
zero-edge path, has exactly the format (and the strict length bound) of `Linked`. -/
private theorem linked_of_reachable {n : ℕ} {E : ES V} {P : Finset (Finset V)} {C D : ↥P}
    (hr : (graph n E P).Reachable C D) {x y : V} (hx : x ∈ C.val) (hy : y ∈ D.val) :
    Linked n E P x y := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  refine ⟨C.val, C.property, p.support.tail.map Subtype.val, ?_, hx, ?_, ?_, ?_⟩
  · simpa only [List.length_map, List.length_tail, p.length_support, Nat.add_sub_cancel,
      Fintype.card_coe] using hp.length_lt
  · have h : p.support.tail.getLastD C = D := calc
      _ = (C :: p.support.tail).getLast (List.cons_ne_nil _ _) := (List.getLast_eq_getLastD _).symm
      _ = D := by simp
    rwa [List.getLastD_map, h]
  · intro A hA
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hA
    exact a.property
  · apply (List.isChain_cons_map Subtype.val).mpr
    rw [p.cons_tail_support]
    exact p.isChain_adj_support

private theorem mem_inside_pair {E : ES V} {S : Finset V} {x y : V} :
    s(x,y) ∈ inside E S ↔ s(x,y) ∈ E ∧ x ∈ S ∧ y ∈ S := by
  simp [inside, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]

/-- Finite union bound on the actual unordered edges, indexed by ordered
class pairs. The pairs need not give a disjoint cover. -/
private theorem count_pair_cover (F E : ES V) (P : Finset (Finset V)) (m : ℝ) (hm : 0 ≤ m)
    (h : ∀ e ∈ F, ∃ C ∈ P, ∃ D ∈ P, e ∈ Classes.edgesBetween E C D ∧
      ((Classes.edgesBetween E C D).card : ℝ) < m) :
    (F.card : ℝ) ≤ (P.card : ℝ)^2 * m := by
  classical
  let f := fun p : Finset V × Finset V => Classes.edgesBetween E p.1 p.2
  let pairs := (P ×ˢ P).filter fun p => ((f p).card : ℝ) < m
  have hsub : F ⊆ pairs.biUnion f := by
    intro e he
    obtain ⟨C, hC, D, hD, hmem, hlt⟩ := h e he
    exact Finset.mem_biUnion.mpr ⟨(C,D), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hC,hD⟩, hlt⟩, hmem⟩
  have hpairs : pairs.card ≤ P.card^2 := by
    simpa only [Finset.card_product, sq] using (Finset.card_filter_le (P ×ˢ P) _)
  have hcard : F.card ≤ P.card^2 * ⌊m⌋₊ := (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le_card_mul pairs f ⌊m⌋₊ (fun p hp =>
      Nat.le_floor (le_of_lt (Finset.mem_filter.mp hp).2))).trans (Nat.mul_le_mul_right _ hpairs))
  calc
    (F.card : ℝ) ≤ (P.card : ℝ)^2 * (⌊m⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hm) (sq_nonneg _)

/-- Pull the rich components back to `W`. Empty supports cause no problem;
all the supports are disjoint and together they cover exactly `W`. -/
theorem exists_regions (n : ℕ) (E : ES V) {X W : Finset V} {P : Finset (Finset V)}
    (hP : Classes.IsPartitionOf X P) (hW : W ⊆ X) :
    ∃ T : Finset (Finset V), T.biUnion id = W ∧ (T : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ A ∈ T, ∀ x ∈ A, ∀ y ∈ A, Linked n E P x y) ∧
      (((inside E W \ T.biUnion (inside E)).card : ℕ) : ℝ) ≤ (P.card : ℝ)^2 * (n : ℝ)^(1.50 : ℝ) := by
  classical
  let G := graph n E P
  let S (k : G.ConnectedComponent) : Finset V := W.filter fun x =>
    ∃ C : ↥P, x ∈ C.val ∧ G.connectedComponentMk C = k
  let T := Finset.univ.image S
  have memS (k : G.ConnectedComponent) (x : V) : x ∈ S k ↔ x ∈ W ∧
      ∃ C : ↥P, x ∈ C.val ∧ G.connectedComponentMk C = k := Finset.mem_filter
  have region_mem (k : G.ConnectedComponent) : S k ∈ T :=
    Finset.mem_image_of_mem S (Finset.mem_univ k)
  have in_region (C : ↥P) {x : V} (hx : x ∈ W) (hC : x ∈ C.val) :
      x ∈ S (G.connectedComponentMk C) := (memS _ _).mpr ⟨hx, C, hC, rfl⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · apply Finset.Subset.antisymm
    · apply Finset.biUnion_subset_iff_forall_subset.mpr
      intro A hA
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.filter_subset ..
    · intro x hx
      obtain ⟨hC, hxC⟩ := hP.classOf_spec (hW hx)
      let C : ↥P := ⟨_, hC⟩
      exact Finset.mem_biUnion.mpr ⟨_, region_mem _, in_region C hx hxC⟩
  · intro A hA B hB hAB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨_, C, hxC, hi⟩ := (memS i x).mp hxi
    obtain ⟨_, D, hxD, hj⟩ := (memS j x).mp hxj
    have hCD : C = D := Subtype.ext ((hP.classOf_eq C.property hxC).symm.trans
      (hP.classOf_eq D.property hxD))
    exact hAB (congrArg S ((hi.symm.trans (congrArg G.connectedComponentMk hCD)).trans hj))
  · intro A hA x hx y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, C, hxC, hC⟩ := (memS k x).mp hx
    obtain ⟨_, D, hyD, hD⟩ := (memS k y).mp hy
    exact linked_of_reachable (SimpleGraph.ConnectedComponent.exact (hC.trans hD.symm)) hxC hyD
  · apply count_pair_cover _ E P _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp he
      obtain ⟨hE, hx, hy⟩ := mem_inside_pair.mp hin
      obtain ⟨hc, hxc⟩ := hP.classOf_spec (hW hx)
      obtain ⟨hd, hyd⟩ := hP.classOf_spec (hW hy)
      let C : ↥P := ⟨_, hc⟩
      let D : ↥P := ⟨_, hd⟩
      have hdiff : G.connectedComponentMk C ≠ G.connectedComponentMk D := by
        intro heq
        apply hout
        refine Finset.mem_biUnion.mpr ⟨_, region_mem _, mem_inside_pair.mpr
          ⟨hE, in_region C hx hxc, ?_⟩⟩
        rw [heq]
        exact in_region D hy hyd
      refine ⟨C.val, C.property, D.val, D.property,
        Classes.mem_edgesBetween.mpr ⟨hE, x, hxc, y, hyd, rfl⟩, ?_⟩
      apply lt_of_not_ge
      intro hcount
      have hadj : G.Adj C D := ⟨fun h => hdiff (congrArg G.connectedComponentMk (Subtype.ext h)),
        hcount⟩
      exact hdiff (SimpleGraph.ConnectedComponent.sound hadj.reachable)

end EG.Route.RichComponents
