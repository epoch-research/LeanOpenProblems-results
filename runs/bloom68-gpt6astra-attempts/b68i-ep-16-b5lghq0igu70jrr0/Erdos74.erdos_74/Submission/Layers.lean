import Submission.Common
import Submission.Balls

/-!
# Four colors from small covers of short odd closed walks

Accumulate the covers and use their endpoints as nested root sets. At each stage,
expand the preceding vertex set by one closed neighborhood and insert the new roots.
Every new layer is bipartite in the original graph: it lies in a bipartite ball in
an appropriate edge-deleted graph, and all previously deleted edges have their
endpoints in earlier layers. Edges cannot skip a layer, so layer parity together
with a bipartition bit gives four colors. Vertices never reached by the expansion
form a separate bipartite part.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- Short-odd-walk freeness passes to subgraphs and smaller length bounds. -/
private theorem shortOddFree_mono {G H : SimpleGraph V} {L K : ℕ}
    (hGH : G ≤ H) (hLK : L ≤ K) (h : ShortOddFree H K) : ShortOddFree G L := by
  intro v p hp
  have he := h v (p.mapLe hGH) (by simpa only [Walk.length_mapLe] using hp.trans hLK)
  simpa only [Walk.length_mapLe] using he

private theorem cover_subset_accumulated [DecidableEq V] (C : ℕ → Finset (Sym2 V))
    (j : ℕ) : C j ⊆ accumulated C j := by
  intro e he
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), he⟩

private theorem accumulated_monotone [DecidableEq V] (C : ℕ → Finset (Sym2 V)) :
    Monotone (accumulated C) := by
  intro i j hij e he
  obtain ⟨k, hk, he⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr
    ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hij 1)), he⟩

/-- All endpoints, including those of any harmless nonedges in the covers. -/
private def coverRoots [DecidableEq V] (C : ℕ → Finset (Sym2 V)) (j : ℕ) : Finset V :=
  (accumulated C j).biUnion Sym2.toFinset

private theorem coverRoots_monotone [DecidableEq V] (C : ℕ → Finset (Sym2 V)) :
    Monotone (coverRoots C) := by
  intro i j hij v hv
  obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨e, accumulated_monotone C hij he, hv⟩

private theorem endpoints_mem_coverRoots [DecidableEq V] (C : ℕ → Finset (Sym2 V))
    (j : ℕ) {v w : V} (he : s(v, w) ∈ accumulated C j) :
    v ∈ coverRoots C j ∧ w ∈ coverRoots C j := by
  constructor
  · exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp [Sym2.toFinset_mk_eq]⟩
  · exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp [Sym2.toFinset_mk_eq]⟩

private theorem coverRoots_zero [DecidableEq V] (C : ℕ → Finset (Sym2 V))
    (hC : ∀ j, (C j).card ≤ j) : coverRoots C 0 = ∅ := by
  have hzero : C 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hC 0))
  simp [coverRoots, accumulated, hzero]

private theorem coverRoots_card_bound [DecidableEq V] (C : ℕ → Finset (Sym2 V))
    (hC : ∀ j, (C j).card ≤ j) (j : ℕ) :
    (coverRoots C (j + 1)).card ≤ 2 * (j + 2)^2 := by
  calc
    (coverRoots C (j + 1)).card ≤
        ∑ e ∈ accumulated C (j + 1), e.toFinset.card := Finset.card_biUnion_le
    _ ≤ (accumulated C (j + 1)).card * 2 := by
      simpa [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul (accumulated C (j + 1))
          (fun e => e.toFinset.card) 2 (fun e _ => by
            rw [Sym2.card_toFinset]
            split_ifs <;> omega)
    _ ≤ 2 * (j + 2)^2 := by
      have := accumulated_card_bound C hC j
      omega

private theorem iterNeighborhood_mono_roots (G : SimpleGraph V) {S T : Set V}
    (hST : S ⊆ T) (r : ℕ) : iterNeighborhood G S r ⊆ iterNeighborhood G T r := by
  induction r with
  | zero => exact hST
  | succ r ih =>
      rintro v (hv | ⟨w, hw, hwv⟩)
      · exact Or.inl (ih hv)
      · exact Or.inr ⟨w, ih hw, hwv⟩

/-- Expanding sets with new roots inserted at each positive stage. -/
private def expandingSets (G : SimpleGraph V) (S : ℕ → Set V) : ℕ → Set V
  | 0 => ∅
  | i + 1 => (expandingSets G S i ∪
      {v | ∃ w ∈ expandingSets G S i, G.Adj w v}) ∪ S (i + 1)

private theorem roots_subset_expandingSets (G : SimpleGraph V) (S : ℕ → Set V)
    (hzero : S 0 = ∅) (i : ℕ) : S i ⊆ expandingSets G S i := by
  cases i with
  | zero => simp [hzero, expandingSets]
  | succ i => exact Set.subset_union_right

private theorem expandingSets_subset_ball (G : SimpleGraph V) (S : ℕ → Set V)
    (hS : Monotone S) (i : ℕ) :
    expandingSets G S (i + 1) ⊆ iterNeighborhood G (S (i + 1)) i := by
  induction i with
  | zero => simp [expandingSets, iterNeighborhood]
  | succ i ih =>
      have hi : expandingSets G S (i + 1) ⊆
          iterNeighborhood G (S (i + 1 + 1)) i :=
        ih.trans (iterNeighborhood_mono_roots G (hS (Nat.le_succ (i + 1))) i)
      rintro v ((hv | ⟨w, hw, hwv⟩) | hv)
      · exact Or.inl (hi hv)
      · exact Or.inr ⟨w, hi hw, hwv⟩
      · exact roots_subset_iterNeighborhood G _ _ hv

/-- First membership gives a layer index; zero is reserved for vertices never reached.
No stabilization of the expanding sets is needed. -/
private theorem colorable_four_of_expanding_sets (G : SimpleGraph V) (U : ℕ → Set V)
    (hzero : U 0 = ∅)
    (hexpand : ∀ i ⦃v w⦄, v ∈ U i → G.Adj v w → w ∈ U (i + 1))
    (hlayers : ∀ i, (G.induce (U (i + 1) \ U i)).Colorable 2)
    (hrest : (G.induce {v | ∀ i, v ∉ U i}).Colorable 2) : G.Colorable 4 := by
  classical
  let reached (v : V) : Prop := ∃ i, v ∈ U i
  let layer (v : V) : ℕ := if h : reached v then Nat.find h else 0
  have hmem {v : V} (hv : reached v) : v ∈ U (layer v) := by
    simpa only [layer, dif_pos hv] using Nat.find_spec hv
  have hmin {v : V} {i : ℕ} (hv : v ∈ U i) : layer v ≤ i := by
    have hr : reached v := ⟨i, hv⟩
    simpa only [layer, dif_pos hr] using Nat.find_min' hr hv
  have hzero_iff {v : V} : layer v = 0 ↔ ¬ reached v := by
    constructor
    · intro hz hr
      have hm := hmem hr
      rw [hz, hzero] at hm
      exact hm
    · intro hr
      exact dif_neg hr
  have hreach_adj {v w : V} (hv : reached v) (hvw : G.Adj v w) : reached w := by
    obtain ⟨i, hi⟩ := hv
    exact ⟨i + 1, hexpand i hi hvw⟩
  apply colorable_four_of_bipartite_layers G layer
  · intro v w hvw
    by_cases hv : reached v
    · have hw := hreach_adj hv hvw
      exact ⟨hmin (hexpand _ (hmem hw) hvw.symm), hmin (hexpand _ (hmem hv) hvw)⟩
    · have hw : ¬ reached w := fun hw => hv (hreach_adj hw hvw.symm)
      rw [hzero_iff.mpr hv, hzero_iff.mpr hw]
      omega
  · intro i
    cases i with
    | zero =>
        refine Colorable.of_hom ?_ hrest
        refine ⟨fun v => ⟨v.val, ?_⟩, fun h => h⟩
        intro j hj
        exact hzero_iff.mp v.property ⟨j, hj⟩
    | succ i =>
        refine Colorable.of_hom ?_ (hlayers i)
        refine ⟨fun v => ⟨v.val, ?_, ?_⟩, fun h => h⟩
        · have hi : layer v.val = i + 1 := v.property
          have hr : reached v.val := by
            by_contra hr
            have hz := hzero_iff.mpr hr
            omega
          simpa only [hi] using hmem hr
        · intro hi
          have hm := hmin hi
          have hv : layer v.val = i + 1 := v.property
          omega

/-- Small edge covers of all the prescribed short odd closed walks force a
four-coloring, with no finiteness assumption on the ambient graph. -/
theorem colorable_four_of_small_covers (G : SimpleGraph V)
    (h : ∀ j : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ j ∧
      ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) (coverScale j)) :
    G.Colorable 4 := by
  classical
  choose C hC hshort using h
  let E := accumulated C
  let S (i : ℕ) : Set V := (coverRoots C i : Set V)
  let U := expandingSets G S
  have hS : Monotone S := fun _ _ hij => coverRoots_monotone C hij
  have hSzero : S 0 = ∅ := by
    simp only [S, coverRoots_zero C hC, Finset.coe_empty]
  have hSU (i : ℕ) : S i ⊆ U i := roots_subset_expandingSets G S hSzero i
  have hends (i : ℕ) {v w : V} (he : s(v, w) ∈ E i) : v ∈ S i ∧ w ∈ S i :=
    endpoints_mem_coverRoots C i he
  have htail (i : ℕ) : ShortOddFree (G.deleteEdges (E i : Set (Sym2 V)))
      (coverScale i) :=
    shortOddFree_mono (G.deleteEdges_anti (cover_subset_accumulated C i)) le_rfl (hshort i)
  apply colorable_four_of_expanding_sets G U rfl
  · intro i v w hv hvw
    exact Or.inl (Or.inr ⟨v, hv, hvw⟩)
  · intro i
    have hbound : ballBound i (coverRoots C (i + 1)).card ≤ coverScale i := by
      unfold coverScale ballBound
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega))
        (Nat.add_le_add_right (coverRoots_card_bound C hC i) 1)
    have hc := ball_colorable (G.deleteEdges (E i : Set (Sym2 V)))
      (coverRoots C (i + 1)) i (shortOddFree_mono le_rfl hbound (htail i))
    have hball : U (i + 1) ⊆
        iterNeighborhood (G.deleteEdges (E i : Set (Sym2 V))) (S (i + 1)) i := by
      rw [iterNeighborhood_delete_internal G (S (i + 1)) (E i : Set (Sym2 V))
        (fun _ _ _ he => ⟨hS (Nat.le_succ i) (hends i he).1,
          hS (Nat.le_succ i) (hends i he).2⟩)]
      exact expandingSets_subset_ball G S hS i
    refine Colorable.of_hom ?_ hc
    refine ⟨fun v => ⟨v.val, hball v.property.1⟩, ?_⟩
    intro v w hvw
    apply deleteEdges_adj.mpr
    refine ⟨hvw, ?_⟩
    intro he
    exact v.property.2 (hSU i (hends i he).1)
  · apply two_colorable_iff_forall_loop_even.mpr
    intro v p
    let n := p.length
    let φ : G.induce {v | ∀ i, v ∉ U i} →g G.deleteEdges (E n : Set (Sym2 V)) :=
      ⟨Subtype.val, by
        intro a b hab
        apply deleteEdges_adj.mpr
        refine ⟨hab, ?_⟩
        intro he
        exact a.property n (hSU n (hends n he).1)⟩
    have hlen : p.length ≤ coverScale n := by
      change n ≤ 4 * (n + 1 + 1) * (2 * (n + 2)^2 + 1)
      calc
        n ≤ 4 * (n + 1 + 1) := by omega
        _ ≤ 4 * (n + 1 + 1) * (2 * (n + 2)^2 + 1) :=
          Nat.le_mul_of_pos_right _ (by positivity)
    have he := htail n v.val (p.map φ) (by
      simpa only [Walk.length_map] using hlen)
    simpa only [Walk.length_map] using he

end Erdos74Proof
