import Submission.ComparablePieces2
import Submission.OwnedDegreeBins

/-!
# Canonical original-degree comparable pieces

This adapter freezes the existing `OwnedDegreeBins.rank` of the ORIGINAL graph's
actual degree, not the eligible graph's degree. It specializes `ComparablePieces2`
to width six, with no new rank choice and no degree-cap hypothesis. The only
Submission dependencies are that module, `OwnedDegreeBins`, and its natural
`OwnedSpokeScales` dependency. No CFS packing, reservoir, or profile is imported.

An arbitrary fixed lower cutoff applies only to endpoints of eligible edges;
isolated vertices and empty vertex types are allowed. `asSubgraph` retains the
whole actual window, including its isolates, for finite-family consumers.
-/

namespace OwnedComparable2

open SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-- The frozen rank from the original graph, using the existing canonical bins. -/
abbrev rho (G : SimpleGraph V) (v : V) : ℕ :=
  OwnedDegreeBins.rank (G.degree v)

/-- The existing NATURAL degree scale, not a real power or a newly chosen bound. -/
abbrev D : ℕ → ℕ := OwnedSpokeScales.degreeBound

theorem D_eq_tower (j : ℕ) : D j = 2 ^ (2 ^ (j + 20)) := rfl

/-- Iterate the existing square recurrence; no huge initial scale is evaluated. -/
theorem D_add (j k : ℕ) : D (j + k) = D j ^ (2 ^ k) := by
  induction k with
  | zero => simp only [Nat.add_zero, pow_zero, pow_one]
  | succ k ih =>
    calc
      D (j + (k + 1)) = D (j + k) ^ 2 :=
        OwnedSpokeScales.degreeBound_succ (j + k)
      _ = (D j ^ (2 ^ k)) ^ 2 := by rw [ih]
      _ = D j ^ (2 ^ (k + 1)) := by rw [← pow_mul, Nat.pow_succ]

theorem D_add_five (j : ℕ) : D (j + 5) = D j ^ 32 := by
  simpa only [show (2 : ℕ) ^ 5 = 32 by decide] using D_add j 5

/-- The original-degree cap is a conclusion of the canonical rank, not an input. -/
theorem original_degree_le (G : SimpleGraph V) (v : V) :
    G.degree v ≤ D (rho G v) := OwnedDegreeBins.le_degreeBound_rank _

theorem rho_eq_zero_iff (G : SimpleGraph V) (v : V) :
    rho G v = 0 ↔ G.degree v ≤ D 0 := OwnedDegreeBins.rank_eq_zero_iff _

/-- Eligible comparable edges; its adjacency matches the generic peer9 convention. -/
abbrev comparable (G B : SimpleGraph V) : SimpleGraph V :=
  ComparablePieces2.comparable B (rho G) 6

/-- Actual ambient piece, tagged by the smaller ORIGINAL endpoint rank. -/
abbrev H (G B : SimpleGraph V) (j : ℕ) : SimpleGraph V :=
  ComparablePieces2.piece B (rho G) 6 j

/-- Actual six-bin endpoint window. All its isolated vertices are retained. -/
abbrev W (G : SimpleGraph V) (j : ℕ) : Finset V :=
  ComparablePieces2.window (rho G) 6 j

/-- The same physical piece on its actual window subtype. -/
abbrev onWindow (G B : SimpleGraph V) (j : ℕ) :
    SimpleGraph (W G j : Set V) :=
  ComparablePieces2.onWindow B (rho G) 6 j

@[simp] theorem comparable_adj (G B : SimpleGraph V) (u v : V) :
    (comparable G B).Adj u v ↔
      B.Adj u v ∧ rho G u < rho G v + 6 ∧ rho G v < rho G u + 6 := Iff.rfl

@[simp] theorem H_adj (G B : SimpleGraph V) (j : ℕ) (u v : V) :
    (H G B j).Adj u v ↔
      B.Adj u v ∧ min (rho G u) (rho G v) = j ∧
        max (rho G u) (rho G v) < j + 6 := Iff.rfl

/-- Minimal dependency-free identification with any graph having peer9's exact adjacency. -/
theorem comparable_eq_of_adj_iff (G B C : SimpleGraph V)
    (hC : ∀ u v, C.Adj u v ↔
      B.Adj u v ∧ rho G v < rho G u + 6 ∧ rho G u < rho G v + 6) :
    comparable G B = C := by
  ext u v
  rw [comparable_adj, hC]
  tauto

theorem H_adj_iff_comparable_min (G B : SimpleGraph V) (j : ℕ) (u v : V) :
    (H G B j).Adj u v ↔
      (comparable G B).Adj u v ∧ min (rho G u) (rho G v) = j := by
  simp only [H_adj, comparable_adj]
  constructor
  · rintro ⟨huv, hmin, hmax⟩
    exact ⟨⟨huv, by omega, by omega⟩, hmin⟩
  · rintro ⟨⟨huv, hu, hv⟩, hmin⟩
    exact ⟨huv, hmin, by omega⟩

/-- Also identifies the minimum-rank piece convention, without importing peer9 profiles. -/
theorem H_eq_of_adj_iff (G B C : SimpleGraph V) (j : ℕ)
    (hC : ∀ u v, C.Adj u v ↔
      (comparable G B).Adj u v ∧ min (rho G u) (rho G v) = j) :
    H G B j = C := by
  ext u v
  exact (H_adj_iff_comparable_min G B j u v).trans (hC u v).symm

@[simp] theorem mem_W (G : SimpleGraph V) (j : ℕ) (v : V) :
    v ∈ W G j ↔ j ≤ rho G v ∧ rho G v < j + 6 :=
  ComparablePieces2.mem_window _ _ _ _

/-- Literally the canonical six-bin window; no rank or vertex set is reselected. -/
theorem W_eq_ownedWindow (G : SimpleGraph V) (j : ℕ) :
    W G j = OwnedDegreeBins.window (fun v => G.degree v) j := rfl

theorem H_le (G B : SimpleGraph V) (j : ℕ) : H G B j ≤ B :=
  ComparablePieces2.piece_le _ _ _ _

theorem H_endpoints_mem_W (G B : SimpleGraph V) (j : ℕ) {u v : V}
    (huv : (H G B j).Adj u v) : u ∈ W G j ∧ v ∈ W G j :=
  ComparablePieces2.piece_endpoints_mem_window _ _ _ _ huv

theorem H_support_subset_W (G B : SimpleGraph V) (j : ℕ) :
    (H G B j).support ⊆ (W G j : Set V) :=
  ComparablePieces2.piece_support_subset_window _ _ _ _

theorem H_pairwise_disjoint (G B : SimpleGraph V) :
    Pairwise fun i j => Disjoint (H G B i) (H G B j) :=
  ComparablePieces2.pieces_pairwise_disjoint _ _ _

theorem H_edgeFinsets_pairwise_disjoint (G B : SimpleGraph V) :
    Pairwise fun i j => Disjoint (H G B i).edgeFinset (H G B j).edgeFinset :=
  ComparablePieces2.piece_edgeFinsets_pairwise_disjoint _ _ _

/-- The window multiplicity bound is valid for ANY finite index set, even no cover. -/
theorem sum_W_card_le (G : SimpleGraph V) (J : Finset ℕ) :
    (∑ j ∈ J, (W G j).card) ≤ 6 * Fintype.card V := by
  simpa only [W_eq_ownedWindow] using
    OwnedDegreeBins.sum_card_windows_le (fun v => G.degree v) J

@[simp] theorem card_window_type (G : SimpleGraph V) (j : ℕ) :
    Fintype.card (W G j : Set V) = (W G j).card := Fintype.card_coe _

theorem map_onWindow_edges (G B : SimpleGraph V) (j : ℕ) :
    (onWindow G B j).edgeFinset.map
      (Function.Embedding.subtype (· ∈ (W G j : Set V))).sym2Map =
        (H G B j).edgeFinset := ComparablePieces2.map_onWindow_edges _ _ _ _

theorem card_onWindow_edges (G B : SimpleGraph V) (j : ℕ) :
    (onWindow G B j).edgeFinset.card = (H G B j).edgeFinset.card :=
  ComparablePieces2.card_onWindow_edges _ _ _ _

theorem onWindow_degree (G B : SimpleGraph V) (j : ℕ) (v : (W G j : Set V)) :
    (onWindow G B j).degree v = (H G B j).degree (v : V) :=
  ComparablePieces2.onWindow_degree _ _ _ _ _

/-- Even the ORIGINAL degree is bounded on the actual window. -/
theorem original_degree_le_of_mem_W (G : SimpleGraph V) (j : ℕ) {v : V}
    (hv : v ∈ W G j) : G.degree v ≤ D j ^ 32 := by
  have hr := (mem_W G j v).mp hv
  calc
    G.degree v ≤ D (rho G v) := original_degree_le G v
    _ ≤ D (j + 5) := OwnedDegreeBins.degreeBound_monotone (by omega)
    _ = D j ^ 32 := D_add_five j

/-- No original-degree premise and no positivity premise on the piece index. -/
theorem H_degree_le (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) (v : V) :
    (H G B j).degree v ≤ D j ^ 32 := by
  have h := ComparablePieces2.piece_degree_le G B hBG (rho G) D
    OwnedDegreeBins.degreeBound_monotone (original_degree_le G) 6 j v
  simpa only [show j + 6 - 1 = j + 5 by omega, D_add_five] using h

theorem H_maxDegree_le (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) :
    (H G B j).maxDegree ≤ D j ^ 32 :=
  (H G B j).maxDegree_le_of_forall_degree_le _ (H_degree_le G B hBG j)

theorem onWindow_degree_le (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ)
    (v : (W G j : Set V)) : (onWindow G B j).degree v ≤ D j ^ 32 := by
  rw [onWindow_degree]
  exact H_degree_le G B hBG j v

theorem onWindow_maxDegree_le (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) :
    (onWindow G B j).maxDegree ≤ D j ^ 32 :=
  (onWindow G B j).maxDegree_le_of_forall_degree_le _ (onWindow_degree_le G B hBG j)

theorem degree_le_of_le_H (G B F : SimpleGraph V) (hBG : B ≤ G)
    {j : ℕ} (hF : F ≤ H G B j) (v : V) : F.degree v ≤ D j ^ 32 :=
  (SimpleGraph.degree_le_of_le hF).trans (H_degree_le G B hBG j v)

/-- Canonical finite upper cutoff; the supremum is zero on the empty vertex type. -/
def upper (G : SimpleGraph V) : ℕ := Finset.univ.sup (rho G)

theorem rho_le_upper (G : SimpleGraph V) (v : V) : rho G v ≤ upper G :=
  Finset.le_sup (Finset.mem_univ v)

/-- `q` is any fixed lower cutoff, not a graph-dependent requirement on all vertices. -/
def indices (G : SimpleGraph V) (q : ℕ) : Finset ℕ := Finset.Icc q (upper G)

@[simp] theorem mem_indices (G : SimpleGraph V) (q j : ℕ) :
    j ∈ indices G q ↔ q ≤ j ∧ j ≤ upper G := Finset.mem_Icc

theorem edge_min_mem_indices (G B : SimpleGraph V) (q : ℕ)
    (hlarge : ∀ u v, B.Adj u v → q ≤ rho G u) {u v : V} (huv : B.Adj u v) :
    min (rho G u) (rho G v) ∈ indices G q := by
  apply (mem_indices G q _).mpr
  exact ⟨le_min (hlarge u v huv) (hlarge v u huv.symm),
    (min_le_left _ _).trans (rho_le_upper G u)⟩

theorem iSup_H (G B : SimpleGraph V) (q : ℕ)
    (hlarge : ∀ u v, B.Adj u v → q ≤ rho G u) :
    (⨆ j ∈ indices G q, H G B j) = comparable G B :=
  ComparablePieces2.iSup_pieces_Icc B (rho G) 6 q (upper G) hlarge (rho_le_upper G)

theorem biUnion_H_edges (G B : SimpleGraph V) (q : ℕ)
    (hlarge : ∀ u v, B.Adj u v → q ≤ rho G u) :
    (indices G q).biUnion (fun j => (H G B j).edgeFinset) =
      (comparable G B).edgeFinset :=
  ComparablePieces2.biUnion_piece_edges_of_edgeCover B (rho G) 6 _
    (fun _ _ huv => edge_min_mem_indices G B q hlarge huv)

theorem sum_H_edges_card (G B : SimpleGraph V) (q : ℕ)
    (hlarge : ∀ u v, B.Adj u v → q ≤ rho G u) :
    (∑ j ∈ indices G q, (H G B j).edgeFinset.card) =
      (comparable G B).edgeFinset.card :=
  ComparablePieces2.sum_piece_edges_card_of_edgeCover B (rho G) 6 _
    (fun _ _ huv => edge_min_mem_indices G B q hlarge huv)

theorem sum_onWindow_edges_card (G B : SimpleGraph V) (q : ℕ)
    (hlarge : ∀ u v, B.Adj u v → q ≤ rho G u) :
    (∑ j ∈ indices G q, (onWindow G B j).edgeFinset.card) =
      (comparable G B).edgeFinset.card := by
  simp only [card_onWindow_edges]
  exact sum_H_edges_card G B q hlarge

theorem H_eq_bot_below (G B : SimpleGraph V) (q j : ℕ)
    (hlarge : ∀ u v, B.Adj u v → q ≤ rho G u) (hjq : j < q) : H G B j = ⊥ :=
  ComparablePieces2.piece_eq_bot_below B (rho G) 6 j q hlarge hjq

theorem W_eq_empty_above (G : SimpleGraph V) {j : ℕ} (hj : upper G < j) :
    W G j = ∅ := by
  ext v
  simp only [mem_W, Finset.notMem_empty, iff_false]
  have hv := rho_le_upper G v
  omega

theorem H_eq_bot_above (G B : SimpleGraph V) {j : ℕ} (hj : upper G < j) :
    H G B j = ⊥ := by
  ext u v
  simp only [H_adj, SimpleGraph.bot_adj, iff_false]
  have hu := rho_le_upper G u
  have hv := rho_le_upper G v
  omega

theorem indices_eq_empty_of_upper_lt (G : SimpleGraph V) {q : ℕ} (hq : upper G < q) :
    indices G q = ∅ := Finset.Icc_eq_empty (by omega)

/-- A reversed cutoff is legitimate: its edge-local eligibility forces B to be empty. -/
theorem eligible_eq_bot_of_upper_lt (G B : SimpleGraph V) (q : ℕ)
    (hlarge : ∀ u v, B.Adj u v → q ≤ rho G u) (hq : upper G < q) : B = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  have hl := hlarge u v huv
  have hu := rho_le_upper G u
  omega

/-- Native G-subgraph with exactly W as vertices, for the existing generic CFS consumer. -/
def asSubgraph (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) : G.Subgraph where
  verts := (W G j : Set V)
  Adj := (H G B j).Adj
  adj_sub := fun huv => hBG (H_le G B j huv)
  edge_vert := fun huv => (H_endpoints_mem_W G B j huv).1
  symm := (H G B j).symm

@[simp] theorem asSubgraph_verts (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) :
    (asSubgraph G B hBG j).verts = (W G j : Set V) := rfl

@[simp] theorem asSubgraph_spanningCoe (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) :
    (asSubgraph G B hBG j).spanningCoe = H G B j := rfl

@[simp] theorem asSubgraph_coe (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) :
    (asSubgraph G B hBG j).coe = onWindow G B j := rfl

@[simp] theorem asSubgraph_edgeSet (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) :
    (asSubgraph G B hBG j).edgeSet = (H G B j).edgeSet := rfl

@[simp] theorem card_asSubgraph_verts (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) :
    Fintype.card (asSubgraph G B hBG j).verts = (W G j).card := by
  convert! (Fintype.card_coe (W G j))

theorem asSubgraph_maxDegree_le (G B : SimpleGraph V) (hBG : B ≤ G) (j : ℕ) :
    (asSubgraph G B hBG j).coe.maxDegree ≤ D j ^ 32 := by
  convert! (onWindow_maxDegree_le G B hBG j)

theorem sum_asSubgraph_card_verts_le (G B : SimpleGraph V) (hBG : B ≤ G) (J : Finset ℕ) :
    (∑ j ∈ J, Fintype.card (asSubgraph G B hBG j).verts) ≤ 6 * Fintype.card V := by
  simpa only [card_asSubgraph_verts] using sum_W_card_le G J

theorem asSubgraph_edgeSets_pairwise_disjoint (G B : SimpleGraph V) (hBG : B ≤ G) :
    Pairwise fun i j => Disjoint (asSubgraph G B hBG i).edgeSet
      (asSubgraph G B hBG j).edgeSet := by
  intro i j hij
  exact SimpleGraph.disjoint_edgeSet.mpr (H_pairwise_disjoint G B hij)

end

end OwnedComparable2
