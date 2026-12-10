import Submission.EGCost
import Submission.EGOracles
import Submission.EGDenseFinal

/-!
# The dense bound on a finite support

Restrict the edge set to the support subtype before applying `EG.dense_cost`;
map the resulting cycle and singleton pieces back into the original vertex type.
-/

namespace Erdos184.DenseLocal

open EG Finset Function

universe u v
variable {V : Type u} {U : Type v}

/-- An embedding relabels consecutive edges without changing the path. -/
private theorem walkEdges_map (f : U ↪ V) (p : List U) :
    walkEdges (p.map f) = (walkEdges p).map f.sym2Map := by
  classical
  simp only [walkEdges, ← List.map_tail, List.zip_map, ← List.toFinset_coe, map_toFinset,
    Multiset.map_coe, List.map_map]
  rfl

private theorem cycleEdges_map (f : U ↪ V) (p : List U) :
    cycleEdges (p.map f) = (cycleEdges p).map f.sym2Map := by
  simpa only [cycleEdges, List.map_append, List.map_take] using walkEdges_map f (p ++ p.take 1)

private theorem isPiece_map (f : U ↪ V) {A : Edges U} (h : IsPiece A) :
    IsPiece (A.map f.sym2Map) := by
  rcases h with h | ⟨p, hp, hlen, rfl⟩
  · exact Or.inl (by simpa only [card_map] using h)
  · exact Or.inr ⟨p.map f, hp.map f.injective, by simpa only [List.length_map] using hlen,
      cycleEdges_map f p⟩

/-- Taking embedded images of all pieces preserves disjointness, coverage and the budget. -/
private theorem admits_map (f : U ↪ V) {E : Edges U} {k : ℕ} (h : Admits E k) :
    Admits (E.map f.sym2Map) k := by
  classical
  obtain ⟨D, hD, hpart, hcard⟩ := h
  refine ⟨D.image (Finset.map f.sym2Map), ?_, ⟨?_, ?_⟩, card_image_le.trans hcard⟩
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    exact isPiece_map f (hD a ha)
  · intro A hA B hB hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
    exact (disjoint_map _).mpr (hpart.1 ha hb fun he ↦ hne (congrArg _ he))
  · simp only [← hpart.2, map_eq_image, image_biUnion, biUnion_image, id_eq]

private def onSupport (S : Finset V) (E : Edges V) (hl : Loopless E) : SimpleGraph ↥S where
  Adj x y := s(x.val, y.val) ∈ E
  symm := ⟨fun x y h ↦ Sym2.eq_swap (a := x.val) (b := y.val) ▸ h⟩
  loopless := ⟨fun x ↦ hl x.val⟩

open scoped Classical in
private theorem support_edges (S : Finset V) (E : Edges V) (hl : Loopless E) (hs : Supported E S) :
    (onSupport S E hl).edgeFinset.map (Embedding.subtype _).sym2Map = E := by
  ext e
  rw [mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h x y => exact SimpleGraph.mem_edgeFinset.mp he
  · induction e using Sym2.ind with
    | h x y =>
      intro he
      let x' : S := ⟨x, hs _ he x (Sym2.mem_mk_left x y)⟩
      let y' : S := ⟨y, hs _ he y (Sym2.mem_mk_right x y)⟩
      exact ⟨s(x', y'), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩

private theorem expands_onSupport (S : Finset V) (E : Edges V) (hl : Loopless E) {a : ℕ}
    (hs : Strong E S a) : EGRoute.Expands (onSupport S E hl) a := by
  classical
  let : DecidableEq ↥S := Classical.decEq _
  intro X
  let f : ↥S ↪ V := Embedding.subtype _
  have hU : (univ : Finset ↥S).map f = S := by
    rw [univ_eq_attach]
    exact attach_map_val
  have hX : X.map f ⊆ S := fun _ hx ↦ X.property_of_mem_map_subtype hx
  have hC : Xᶜ.map f = S \ X.map f := by rw [compl_eq_univ_sdiff, Finset.map_sdiff, hU]
  have hc := hs (X.map f) hX
  rw [← hC] at hc
  have hm : cut E (X.map f) (Xᶜ.map f) =
      ((onSupport S E hl).interedges X Xᶜ).map (f.prodMap f) := by
    rw [cut, ← prodMap_map_product, filter_map, SimpleGraph.interedges_def]
    apply congrArg (Finset.map _)
    ext p
    simp only [mem_filter]
    rfl
  simpa only [hm, card_map] using hc

private theorem twice_pow_le {T m n : ℕ} (hT : 2 ≤ T) (hm : m < n) : 2 * T ^ m ≤ T ^ n := calc
  _ ≤ T * T ^ m := Nat.mul_le_mul_right _ hT
  _ = T ^ (m + 1) := (pow_succ' T m).symm
  _ ≤ T ^ n := Nat.pow_le_pow_right (by omega) hm

/-- The uniform dense-graph cost bound, with the threshold and support conventions
of the bank extraction and compression arguments. -/
theorem denseBound : ∃ T0, ∀ {V : Type u} [Fintype V], EG.DenseBound V 48 T0 := by
  classical
  obtain ⟨W₀, hd⟩ := EG.dense_cost.{u}
  refine ⟨max 2 W₀, ?_⟩
  intro V _ T hT S E hl hSup hn hSt
  have h2 : 2 ≤ T := (le_max_left ..).trans hT
  have hW : W₀ ≤ T ^ 101 := ((le_max_right ..).trans hT).trans (Nat.le_pow (by decide))
  let G := onSupport S E hl
  have hsize : Fintype.card ↥S ≤ (T ^ 101) ^ 100 := calc
    _ = S.card := Fintype.card_coe S
    _ ≤ T ^ (101 * 100) := hn.trans (twice_pow_le h2 (by decide : 10020 < 101 * 100))
    _ = _ := pow_mul T 101 100
  have hex : EGRoute.Expands G ((T ^ 101) ^ 95) := by
    rw [← pow_mul, show 101 * 95 = 9595 by decide]
    exact expands_onSupport S E hl hSt
  have hc := hd _ hW G hsize hex
  have hmap := cost_le_of_admits (admits_map (Embedding.subtype (· ∈ S)) (cost_admits G.edgeFinset))
  simpa only [G, support_edges S E hl hSup, Fintype.card_coe] using hmap.trans hc

end Erdos184.DenseLocal
