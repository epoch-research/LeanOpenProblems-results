import FormalConjecturesUtil

/-!
# Physical comparable-edge pieces

These finite graph interfaces use an arbitrary frozen rank `ρ`.  They do not choose a
rank convention: callers may use `OwnedDegreeBins` or any other rank certificate.
Each comparable edge belongs to exactly the piece indexed by its smaller endpoint rank.
The graph on the actual window subtype preserves all physical edges and degrees.
-/

namespace ComparablePieces2

open SimpleGraph
open scoped Classical

variable {V : Type*}

/-- The comparable part of an eligible graph, retaining its actual ambient vertices. -/
def comparable (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) : SimpleGraph V where
  Adj u v := B.Adj u v ∧ ρ u < ρ v + h ∧ ρ v < ρ u + h
  symm := ⟨by intro u v huv; exact ⟨huv.1.symm, huv.2.2, huv.2.1⟩⟩
  loopless := ⟨by intro u huv; exact B.irrefl huv.1⟩

/-- Comparable edges whose smaller endpoint rank is exactly `j`. -/
def piece (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ) : SimpleGraph V where
  Adj u v := B.Adj u v ∧ min (ρ u) (ρ v) = j ∧ max (ρ u) (ρ v) < j + h
  symm := ⟨by intro u v huv; simpa only [min_comm, max_comm] using
    (show B.Adj v u ∧ min (ρ u) (ρ v) = j ∧ max (ρ u) (ρ v) < j + h from
      ⟨huv.1.symm, huv.2⟩)⟩
  loopless := ⟨by intro u huv; exact B.irrefl huv.1⟩

@[simp] theorem comparable_adj (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) (u v : V) :
    (comparable B ρ h).Adj u v ↔ B.Adj u v ∧ ρ u < ρ v + h ∧ ρ v < ρ u + h := Iff.rfl

@[simp] theorem piece_adj (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ) (u v : V) :
    (piece B ρ h j).Adj u v ↔
      B.Adj u v ∧ min (ρ u) (ρ v) = j ∧ max (ρ u) (ρ v) < j + h := Iff.rfl

theorem comparable_le (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) :
    comparable B ρ h ≤ B := fun _ _ huv => huv.1

theorem piece_le (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ) :
    piece B ρ h j ≤ B := fun _ _ huv => huv.1

theorem piece_le_comparable (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ) :
    piece B ρ h j ≤ comparable B ρ h := by
  intro u v huv
  refine ⟨huv.1, ?_, ?_⟩ <;> have := huv.2 <;> omega

theorem comparable_adj_piece_min (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ)
    {u v : V} (huv : (comparable B ρ h).Adj u v) :
    (piece B ρ h (min (ρ u) (ρ v))).Adj u v := by
  refine ⟨huv.1, rfl, ?_⟩
  have := huv.2
  omega

@[simp] theorem comparable_zero (B : SimpleGraph V) (ρ : V → ℕ) :
    comparable B ρ 0 = ⊥ := by
  ext u v
  simp only [comparable_adj, SimpleGraph.bot_adj, iff_false]
  omega

@[simp] theorem piece_zero (B : SimpleGraph V) (ρ : V → ℕ) (j : ℕ) :
    piece B ρ 0 j = ⊥ := by
  ext u v
  simp only [piece_adj, SimpleGraph.bot_adj, iff_false]
  omega

theorem piece_mono {B C : SimpleGraph V} (hBC : B ≤ C) (ρ : V → ℕ) (h j : ℕ) :
    piece B ρ h j ≤ piece C ρ h j :=
  fun _ _ huv => ⟨hBC huv.1, huv.2⟩

theorem comparable_mono {B C : SimpleGraph V} (hBC : B ≤ C) (ρ : V → ℕ) (h : ℕ) :
    comparable B ρ h ≤ comparable C ρ h :=
  fun _ _ huv => ⟨hBC huv.1, huv.2⟩

theorem piece_disjoint (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ)
    {i j : ℕ} (hij : i ≠ j) : Disjoint (piece B ρ h i) (piece B ρ h j) := by
  apply SimpleGraph.disjoint_edgeSet.mp
  rw [Set.disjoint_left]
  intro e hi hj
  induction e using Sym2.inductionOn with
  | _ u v =>
    change (piece B ρ h i).Adj u v at hi
    change (piece B ρ h j).Adj u v at hj
    exact hij (hi.2.1.symm.trans hj.2.1)

theorem pieces_pairwise_disjoint (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) :
    Pairwise fun i j => Disjoint (piece B ρ h i) (piece B ρ h j) :=
  fun _ _ hij => piece_disjoint B ρ h hij

theorem piece_rank_mem {ρ : V → ℕ} {J : Finset ℕ} (hJ : ∀ v, ρ v ∈ J)
    (u v : V) : min (ρ u) (ρ v) ∈ J := by
  rcases le_total (ρ u) (ρ v) with huv | hvu
  · simpa only [min_eq_left huv] using hJ u
  · simpa only [min_eq_right hvu] using hJ v

/-- A finite cover of the ranks indexes every comparable edge exactly once. -/
theorem iSup_pieces (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) (J : Finset ℕ)
    (hJ : ∀ v, ρ v ∈ J) : (⨆ j ∈ J, piece B ρ h j) = comparable B ρ h := by
  ext u v
  simp only [SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨j, hj, huv⟩
    exact piece_le_comparable B ρ h j huv
  · intro huv
    exact ⟨min (ρ u) (ρ v), piece_rank_mem hJ u v, comparable_adj_piece_min B ρ h huv⟩


/-- The rank-index cover is needed only at actual eligible edges. -/
theorem iSup_pieces_of_edgeCover (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ)
    (J : Finset ℕ) (hJ : ∀ u v, B.Adj u v → min (ρ u) (ρ v) ∈ J) :
    (⨆ j ∈ J, piece B ρ h j) = comparable B ρ h := by
  ext u v
  simp only [SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨j, hj, huv⟩
    exact piece_le_comparable B ρ h j huv
  · intro huv
    exact ⟨min (ρ u) (ρ v), hJ u v huv.1, comparable_adj_piece_min B ρ h huv⟩

/-- Edges incident with low ranks have already been removed, so those pieces are empty. -/
theorem piece_eq_bot_below (B : SimpleGraph V) (ρ : V → ℕ) (h j q : ℕ)
    (hlarge : ∀ u v, B.Adj u v → q ≤ ρ u) (hjq : j < q) :
    piece B ρ h j = ⊥ := by
  ext u v
  simp only [piece_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨huv, hmin, _⟩
  have hu := hlarge u v huv
  have hv := hlarge v u huv.symm
  omega

/-- A fixed lower cutoff is compatible with the exact comparable partition. -/
theorem iSup_pieces_Icc (B : SimpleGraph V) (ρ : V → ℕ) (h q N : ℕ)
    (hlarge : ∀ u v, B.Adj u v → q ≤ ρ u) (hN : ∀ v, ρ v ≤ N) :
    (⨆ j ∈ Finset.Icc q N, piece B ρ h j) = comparable B ρ h := by
  apply iSup_pieces_of_edgeCover
  intro u v huv
  simp only [Finset.mem_Icc]
  have hu := hlarge u v huv
  have hv := hlarge v u huv.symm
  have hun := hN u
  omega

section Finite

variable [Fintype V]

/-- The finite actual endpoint window of a comparable piece. -/
def window (ρ : V → ℕ) (h j : ℕ) : Finset V :=
  Finset.univ.filter fun v => j ≤ ρ v ∧ ρ v < j + h

@[simp] theorem mem_window (ρ : V → ℕ) (h j : ℕ) (v : V) :
    v ∈ window ρ h j ↔ j ≤ ρ v ∧ ρ v < j + h := by
  simp [window]

@[simp] theorem window_zero (ρ : V → ℕ) (j : ℕ) : window ρ 0 j = ∅ := by
  ext v
  simp only [mem_window, Finset.notMem_empty, iff_false]
  omega

theorem piece_endpoints_mem_window (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ)
    {u v : V} (huv : (piece B ρ h j).Adj u v) :
    u ∈ window ρ h j ∧ v ∈ window ρ h j := by
  simp only [mem_window]
  have := huv.2
  omega

theorem piece_support_subset_window (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ) :
    (piece B ρ h j).support ⊆ (window ρ h j : Set V) := by
  rintro v ⟨u, huv⟩
  exact (piece_endpoints_mem_window B ρ h j huv).1

theorem piece_edgeFinsets_pairwise_disjoint (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) :
    Pairwise fun i j => Disjoint (piece B ρ h i).edgeFinset (piece B ρ h j).edgeFinset :=
  fun _ _ hij => SimpleGraph.disjoint_edgeFinset.mpr (piece_disjoint B ρ h hij)

/-- Exact physical-edge partition; isolated vertices do not affect the finite rank cover. -/
theorem biUnion_piece_edges (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) (J : Finset ℕ)
    (hJ : ∀ v, ρ v ∈ J) :
    J.biUnion (fun j => (piece B ρ h j).edgeFinset) = (comparable B ρ h).edgeFinset := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [Finset.mem_biUnion, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨j, hj, huv⟩
      exact piece_le_comparable B ρ h j huv
    · intro huv
      exact ⟨min (ρ u) (ρ v), piece_rank_mem hJ u v, comparable_adj_piece_min B ρ h huv⟩

theorem biUnion_piece_edges_of_edgeCover (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ)
    (J : Finset ℕ) (hJ : ∀ u v, B.Adj u v → min (ρ u) (ρ v) ∈ J) :
    J.biUnion (fun j => (piece B ρ h j).edgeFinset) = (comparable B ρ h).edgeFinset := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [Finset.mem_biUnion, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨j, hj, huv⟩
      exact piece_le_comparable B ρ h j huv
    · intro huv
      exact ⟨min (ρ u) (ρ v), hJ u v huv.1, comparable_adj_piece_min B ρ h huv⟩

theorem sum_piece_edges_card_of_edgeCover (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ)
    (J : Finset ℕ) (hJ : ∀ u v, B.Adj u v → min (ρ u) (ρ v) ∈ J) :
    (∑ j ∈ J, (piece B ρ h j).edgeFinset.card) = (comparable B ρ h).edgeFinset.card := by
  classical
  rw [← biUnion_piece_edges_of_edgeCover B ρ h J hJ]
  exact (Finset.card_biUnion (fun i _ j _ hij =>
    piece_edgeFinsets_pairwise_disjoint B ρ h hij)).symm

theorem sum_piece_edges_card (B : SimpleGraph V) (ρ : V → ℕ) (h : ℕ) (J : Finset ℕ)
    (hJ : ∀ v, ρ v ∈ J) :
    (∑ j ∈ J, (piece B ρ h j).edgeFinset.card) = (comparable B ρ h).edgeFinset.card := by
  classical
  rw [← biUnion_piece_edges B ρ h J hJ]
  exact (Finset.card_biUnion (fun i _ j _ hij =>
    piece_edgeFinsets_pairwise_disjoint B ρ h hij)).symm

theorem window_membership_count_le (ρ : V → ℕ) (h : ℕ) (J : Finset ℕ) (v : V) :
    (J.filter fun j => v ∈ window ρ h j).card ≤ h := by
  have hsub : (J.filter fun j => v ∈ window ρ h j) ⊆
      Finset.Icc (ρ v + 1 - h) (ρ v) := by
    intro j hj
    have hj' := (mem_window ρ h j v).mp (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_Icc]
    omega
  calc
    (J.filter fun j => v ∈ window ρ h j).card ≤
        (Finset.Icc (ρ v + 1 - h) (ρ v)).card := Finset.card_le_card hsub
    _ ≤ h := by rw [Nat.card_Icc]; omega

/-- Each original vertex is charged to at most `h` actual support windows. -/
theorem sum_window_card_le (ρ : V → ℕ) (h : ℕ) (J : Finset ℕ) :
    (∑ j ∈ J, (window ρ h j).card) ≤ h * Fintype.card V := by
  calc
    (∑ j ∈ J, (window ρ h j).card) =
        ∑ v : V, (J.filter fun j => v ∈ window ρ h j).card := by
      simp only [window, Finset.card_filter, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.sum_comm]
    _ ≤ ∑ _v : V, h := Finset.sum_le_sum fun v _ => window_membership_count_le ρ h J v
    _ = h * Fintype.card V := by simp [Nat.mul_comm]

/-- Restriction to the actual finite endpoint window, not to all ambient vertices. -/
def onWindow (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ) :
    SimpleGraph (window ρ h j : Set V) :=
  (piece B ρ h j).induce (window ρ h j : Set V)

@[simp] theorem onWindow_adj (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ)
    (u v : (window ρ h j : Set V)) :
    (onWindow B ρ h j).Adj u v ↔ (piece B ρ h j).Adj (u : V) (v : V) := Iff.rfl

/-- Restriction loses no physical edge. -/
theorem map_onWindow_edges (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ) :
    (onWindow B ρ h j).edgeFinset.map
      (Function.Embedding.subtype (· ∈ (window ρ h j : Set V))).sym2Map =
        (piece B ρ h j).edgeFinset :=
  by
    convert! (SimpleGraph.map_edgeFinset_induce_of_support_subset
      (G := piece B ρ h j) (s := (window ρ h j : Set V))
      (piece_support_subset_window B ρ h j))

theorem card_onWindow_edges (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ) :
    (onWindow B ρ h j).edgeFinset.card = (piece B ρ h j).edgeFinset.card :=
  by
    convert! (SimpleGraph.card_edgeFinset_induce_of_support_subset
      (G := piece B ρ h j) (s := (window ρ h j : Set V))
      (piece_support_subset_window B ρ h j))

theorem onWindow_degree (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ)
    (v : (window ρ h j : Set V)) :
    (onWindow B ρ h j).degree v = (piece B ρ h j).degree (v : V) :=
  by
    convert! (SimpleGraph.degree_induce_of_support_subset
      (G := piece B ρ h j) (s := (window ρ h j : Set V))
      (piece_support_subset_window B ρ h j) v)

@[simp] theorem card_window_type (ρ : V → ℕ) (h j : ℕ) :
    Fintype.card (window ρ h j : Set V) = (window ρ h j).card := by
  exact Fintype.card_coe (window ρ h j)

/-- Each actual piece degree is bounded using only an upper bound on original degrees. -/
theorem piece_degree_le (G B : SimpleGraph V) [DecidableRel G.Adj] (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (hD : Monotone D)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (h j : ℕ) (v : V) :
    (piece B ρ h j).degree v ≤ D (j + h - 1) := by
  by_cases hv : v ∈ window ρ h j
  · have hv' := (mem_window ρ h j v).mp hv
    exact (SimpleGraph.degree_le_of_le ((piece_le B ρ h j).trans hBG)).trans
      ((hdegree v).trans (hD (by omega)))
  · rw [(piece B ρ h j).degree_eq_zero_iff_notMem_support v |>.mpr
      (fun hvs => hv (piece_support_subset_window B ρ h j hvs))]
    exact Nat.zero_le _

theorem piece_maxDegree_le (G B : SimpleGraph V) [DecidableRel G.Adj] (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (hD : Monotone D)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (h j : ℕ) :
    (piece B ρ h j).maxDegree ≤ D (j + h - 1) :=
  (piece B ρ h j).maxDegree_le_of_forall_degree_le _
    (piece_degree_le G B hBG ρ D hD hdegree h j)

theorem onWindow_degree_le (G B : SimpleGraph V) [DecidableRel G.Adj] (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (hD : Monotone D)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (h j : ℕ)
    (v : (window ρ h j : Set V)) :
    (onWindow B ρ h j).degree v ≤ D (j + h - 1) := by
  rw [onWindow_degree]
  exact piece_degree_le G B hBG ρ D hD hdegree h j v

theorem onWindow_maxDegree_le (G B : SimpleGraph V) [DecidableRel G.Adj] (hBG : B ≤ G)
    (ρ : V → ℕ) (D : ℕ → ℕ) (hD : Monotone D)
    (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (h j : ℕ) :
    (onWindow B ρ h j).maxDegree ≤ D (j + h - 1) :=
  (onWindow B ρ h j).maxDegree_le_of_forall_degree_le _
    (onWindow_degree_le G B hBG ρ D hD hdegree h j)

/-- Arbitrary graph deletions preserve the same fixed endpoint window. -/
theorem support_subset_window_of_le {B F : SimpleGraph V} {ρ : V → ℕ} {h j : ℕ}
    (hF : F ≤ piece B ρ h j) : F.support ⊆ (window ρ h j : Set V) :=
  (SimpleGraph.support_mono hF).trans (piece_support_subset_window B ρ h j)

theorem degree_le_of_le_piece {ρ : V → ℕ} {h j : ℕ}
    (G B F : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel F.Adj] (hBG : B ≤ G) (hF : F ≤ piece B ρ h j)
    (D : ℕ → ℕ) (hD : Monotone D) (hdegree : ∀ v, G.degree v ≤ D (ρ v)) (v : V) :
    F.degree v ≤ D (j + h - 1) :=
  (SimpleGraph.degree_le_of_le hF).trans (piece_degree_le G B hBG ρ D hD hdegree h j v)

/-- A piece containing an edge has a positive window width. -/
theorem width_pos_of_adj (B : SimpleGraph V) (ρ : V → ℕ) (h j : ℕ)
    {u v : V} (huv : (piece B ρ h j).Adj u v) : 0 < h := by
  have := (piece_endpoints_mem_window B ρ h j huv).1
  simp only [mem_window] at this
  omega

end Finite

end ComparablePieces2
