import Submission.BipOrientation
import Submission.BipTransition
import Submission.PieceBridge
import Submission.LocalPull

/-!
# Packing a bipartite edge set on its support

For a whole bipartite graph, pack an even spanning subgraph by its oriented transitions
and use single-edge pieces for the omitted edges. Applying this on the given support
rather than the ambient vertex type bounds both contributions by the size of the support.
-/

namespace EG184

open SimpleGraph

open scoped Classical in
/-- A bipartite graph on `n` vertices admits an exact pack of at most `2 * n` pieces. -/
private theorem bip_pack_full {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (c : V → Bool) (hbip : ∀ u v, G.Adj u v → c u ≠ c v) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = G.edgeFinset ∧ L.length ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨H, hHG, heven, hcut⟩ := exists_even_remainder_of_decidableEq G
  obtain ⟨E, hE, hrev, hcomplete, p, ht, hdesc⟩ :=
    Erdos184.even_oriented_transitions H heven
  let a (i : E) := i.val.1
  let b (i : E) := i.val.2
  have ha (i : E) : G.Adj (a i) (b i) := hHG (hE i.val i.property)
  have hi : Function.Injective (fun i : E => s(a i, b i)) := by
    intro i j hij
    rcases (Sym2.mk_eq_mk_iff (p := i.val) (q := j.val)).mp hij with h | h
    · exact Subtype.ext h
    · have hj : j.val.swap ∈ E := h ▸ i.property
      exact (hrev _ _ j.property hj).elim
  obtain ⟨L, hL, hcov, hlen⟩ :=
    transition_pack G a b ha hi c (fun i => hbip _ _ (ha i)) p ht
  have himage : Finset.univ.image (fun i : E => s(a i, b i)) = H.edgeFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact mem_edgeFinset.mpr (hE i.val i.property)
    · intro he
      obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
      rcases hcomplete u v (mem_edgeFinset.mp he) with huv | hvu
      · exact Finset.mem_image.mpr ⟨⟨(u, v), huv⟩, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨(v, u), hvu⟩, Finset.mem_univ _, Sym2.eq_swap⟩
  obtain ⟨K, hK, hcovK, hlenK, _⟩ :=
    exists_singles_pack G (G.edgeFinset \ H.edgeFinset) Finset.sdiff_subset
  refine ⟨L ++ K, isPack_append.mpr ⟨hL, hK, ?_⟩, ?_, ?_⟩
  · rw [hcov, himage, hcovK]
    exact Finset.disjoint_sdiff
  · rw [covered_append, hcov, himage, hcovK]
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases he : e ∈ H.edgeFinset
    · simp [he, edgeFinset_mono hHG he]
    · simp [he]
  · rw [List.length_append, hlenK, two_mul]
    exact Nat.add_le_add (hlen.trans hdesc) hcut

/-- Pack exactly the prescribed bipartite edges `S`, paying only for their support `t`. -/
theorem bip_pack {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (t : Finset V) (c : V → Bool)
    (hadj : ∀ u v, s(u, v) ∈ S → G.Adj u v)
    (hsupp : ∀ u v, s(u, v) ∈ S → u ∈ t ∧ v ∈ t)
    (hbip : ∀ u v, s(u, v) ∈ S → c u ≠ c v) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = S ∧ L.length ≤ 2 * t.card := by
  classical
  let J : SimpleGraph ↥t := (fromEdgeSet (S : Set (Sym2 V))).induce (t : Set V)
  let : LinearOrder ↥t := (Fintype.equivFin ↥t).linearOrder
  -- Use the same enumeration of the local edge set as in `bip_pack_full`.
  let : DecidableRel J.Adj := fun _ _ => Classical.propDecidable _
  obtain ⟨L, hL, hcov, hlen⟩ := bip_pack_full J (fun u => c u) (fun u v h => hbip u v h.1)
  let f : J →g G := ⟨Subtype.val, fun h => hadj _ _ h.1⟩
  have hf : Function.Injective f := Subtype.val_injective
  refine ⟨mapPack f hf L, (isPack_mapPack f hf L).mpr hL, ?_, ?_⟩
  · rw [covered_mapPack, hcov]
    ext e
    constructor
    · intro he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective d
      exact (mem_edgeFinset.mp hd : J.Adj u v).1
    · intro he
      obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
      obtain ⟨hu, hv⟩ := hsupp u v he
      let u' : ↥t := ⟨u, hu⟩
      let v' : ↥t := ⟨v, hv⟩
      have hJ : J.Adj u' v' := ⟨he, (hadj u v he).ne⟩
      exact Finset.mem_map.mpr ⟨s(u', v'), mem_edgeFinset.mpr hJ, rfl⟩
  · simpa only [length_mapPack, Fintype.card_coe] using hlen

end EG184
