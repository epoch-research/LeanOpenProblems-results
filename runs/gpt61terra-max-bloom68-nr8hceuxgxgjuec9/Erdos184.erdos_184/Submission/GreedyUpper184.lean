import Submission.Independent184
import Submission.Counterexample

/-!
# An unconditional upper bound for exact cycle/edge decompositions

This file gives partial progress toward Erdős Problem 184.  It does not prove
or assume the conjectured linear bound.  The proof uses a longest path, degree
peeling, and greedy removal of long cycles at successive density scales.
-/

open SimpleGraph
set_option linter.style.openClassical false
open scoped Classical

namespace Erdos184.GreedyUpper

universe u

/-- A finite graph of minimum degree at least `k+1`, with `k ≥ 1`, contains
an ordinary simple cycle of length at least `k+2`. -/
theorem long_cycle_of_min_degree {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, k + 1 ≤ G.degree v) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ k + 2 ≤ c.length := by
  classical
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hmem : ∀ w : V, G.Adj a w → w ∈ p.support := by
    intro w haw
    by_contra hn
    have hlong := hmax w b (p.cons haw.symm) (hp.cons hn)
    simp only [Walk.length_cons] at hlong
    omega
  have hpos : ∀ w : V, G.Adj a w → 0 < p.support.idxOf w := by
    intro w haw
    have hidx := p.getVert_support_idxOf (hmem w haw)
    by_contra hn
    have hz : p.support.idxOf w = 0 := by omega
    rw [hz, Walk.getVert_zero] at hidx
    exact haw.ne hidx
  have hfar : ∃ w : V, G.Adj a w ∧ k + 1 ≤ p.support.idxOf w := by
    by_contra hn
    push Not at hn
    have hcard : G.degree a ≤ k := by
      change (G.neighborFinset a).card ≤ k
      calc
        (G.neighborFinset a).card ≤ (Finset.range k).card := by
          apply Finset.card_le_card_of_injOn (fun w ↦ p.support.idxOf w - 1)
          · intro w hw
            have haw : G.Adj a w := (G.mem_neighborFinset a w).mp hw
            simp only [Finset.mem_coe, Finset.mem_range]
            have h₁ := hpos w haw
            have h₂ := hn w haw
            omega
          · intro x hx y hy hxy
            change p.support.idxOf x - 1 = p.support.idxOf y - 1 at hxy
            have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
            have hay : G.Adj a y := (G.mem_neighborFinset a y).mp hy
            have hpx := hpos x hax
            have hpy := hpos y hay
            have heq : p.support.idxOf x = p.support.idxOf y := by omega
            calc
              x = p.getVert (p.support.idxOf x) := (p.getVert_support_idxOf (hmem x hax)).symm
              _ = p.getVert (p.support.idxOf y) := congrArg p.getVert heq
              _ = y := p.getVert_support_idxOf (hmem y hay)
        _ = k := Finset.card_range k
    have := hdeg a
    omega
  obtain ⟨w, haw, hfar⟩ := hfar
  let j := p.support.idxOf w
  have hj : j ≤ p.length := by
    have hh := List.idxOf_lt_length_of_mem (hmem w haw)
    rw [Walk.length_support] at hh
    dsimp [j] at *
    omega
  have hw : p.getVert j = w := p.getVert_support_idxOf (hmem w haw)
  have hadj : G.Adj (p.getVert j) a := by simpa [hw] using haw.symm
  let q := p.take j
  have hq : q.IsPath := hp.take j
  have hq_length : q.length = j := by simp [q, Walk.take_length, Nat.min_eq_left hj]
  have hnot : s(p.getVert j, a) ∉ q.edges := by
    intro he
    have he' : s(a, p.getVert j) ∈ q.edges := by simpa [Sym2.eq_swap] using he
    have hh := hq.length_eq_one_of_mem_edges he'
    rw [hq_length] at hh
    dsimp [j] at *
    omega
  refine ⟨p.getVert j, Walk.cons hadj q, ?_, ?_⟩
  · exact (Walk.cons_isCycle_iff q hadj).mpr ⟨hq, hnot⟩
  · rw [Walk.length_cons, hq_length]
    dsimp [j] at *
    omega

/-- Degree peeling: if all cycles have length less than `k+2`, the graph has
at most `k` edges per vertex. -/
theorem edge_bound_of_no_long_cycle {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hno : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length < k + 2) :
    G.edgeFinset.card ≤ k * Fintype.card V := by
  classical
  have aux : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n →
      (∀ (v : W) (c : H.Walk v v), c.IsCycle → c.length < k + 2) →
      H.edgeFinset.card ≤ k * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ H hW hnoH
      by_cases hn : n = 0
      · have hE := H.card_edgeFinset_le_card_choose_two
        rw [hW, hn] at hE
        simpa [hn] using hE
      · have hWpos : 0 < Fintype.card W := by omega
        have : Nonempty W := Fintype.card_pos_iff.mp hWpos
        have hlow : ∃ v : W, H.degree v ≤ k := by
          by_contra hx
          have hd : ∀ v : W, k + 1 ≤ H.degree v := by
            intro v
            have hv : ¬ H.degree v ≤ k := by
              intro hv
              exact hx ⟨v, hv⟩
            omega
          obtain ⟨v, c, hc, hl⟩ := long_cycle_of_min_degree H k hk hd
          have hh := hnoH v c hc
          omega
        obtain ⟨x, hx⟩ := hlow
        let S : Set W := {x}ᶜ
        let K : SimpleGraph S := H.induce S
        have hS : Fintype.card S + 1 = n := by
          have hcard : Fintype.card S = Fintype.card W - 1 := by
            simpa [S] using Fintype.card_compl_set ({x} : Set W)
          omega
        have hnoK : ∀ (v : S) (c : K.Walk v v), c.IsCycle → c.length < k + 2 := by
          intro v c hc
          let f : K →g H := ⟨Subtype.val, fun h ↦ h⟩
          have hf : Function.Injective f := Subtype.val_injective
          have hc' : (c.map f).IsCycle := hc.map hf
          have hh := hnoH v.val (c.map f) hc'
          simpa using hh
        have hK := ih (Fintype.card S) (by omega) S K rfl hnoK
        have hE : K.edgeFinset.card = H.edgeFinset.card - H.degree x := by
          dsimp [K, S]
          rw [H.card_edgeFinset_induce_compl_singleton,
            H.card_edgeFinset_deleteIncidenceSet]
        have hinc : H.degree x ≤ H.edgeFinset.card := by
          rw [← H.card_incidenceFinset_eq_degree x]
          exact Finset.card_le_card (H.incidenceFinset_subset x)
        simp only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] at hK hE hinc ⊢
        simp only [Set.fintypeCard_eq_ncard] at hS
        rw [hE] at hK
        have heq : k * n = k * S.ncard + k := by
          rw [← hS, Nat.mul_add, Nat.mul_one]
        rw [heq]
        omega
  exact aux (Fintype.card V) V G rfl hno

/-- If a graph has more than `k` edges per vertex (`k ≥ 1`), it contains
a cycle of length at least `k+2`. -/
theorem long_cycle_of_dense {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hdense : k * Fintype.card V < G.edgeFinset.card) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ k + 2 ≤ c.length := by
  classical
  by_contra hn
  have hno : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length < k + 2 := by
    intro v c hc
    by_contra hl
    apply hn
    exact ⟨v, c, hc, by omega⟩
  have hbound := edge_bound_of_no_long_cycle G k hk hno
  omega

/-- Enlarging the ambient graph without changing the vertices preserves the
edge set of a subgraph. -/
@[simp] theorem edgeSet_map_of_le {V : Type u} {R G : SimpleGraph V}
    (h : R ≤ G) (K : R.Subgraph) :
    (K.map (Hom.ofLE h)).edgeSet = K.edgeSet := by
  simp [Subgraph.edgeSet_map]

/-- A standard piece remains a standard piece when embedded in a supergraph
on the same vertex type. -/
theorem standard_piece_map_of_le {V : Type u} {R G : SimpleGraph V}
    (h : R ≤ G) (K : R.Subgraph) (hK : Independent.IsStandardPiece R K) :
    Independent.IsStandardPiece G (K.map (Hom.ofLE h)) := by
  rcases hK with ⟨v, p, hp, rfl⟩ | ⟨v, w, hvw, rfl⟩
  · exact Or.inl ⟨v, p.mapLe h, hp.mapLe h, Walk.toSubgraph_map _ p⟩
  · exact Or.inr ⟨v, w, h hvw, (map_subgraphOfAdj (Hom.ofLE h) hvw).symm⟩

/-- Deleting the edges of a simple cycle decreases the number of edges by
exactly the cycle's length. -/
theorem card_delete_cycle {V : Type u} [Fintype V] (G : SimpleGraph V)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) :
    (G.deleteEdges c.edgeSet).edgeFinset.card + c.length = G.edgeFinset.card := by
  classical
  have hset : c.edgeSet = (↑c.edges.toFinset : Set (Sym2 V)) := by
    ext e
    simp [Walk.edgeSet]
  have hsub : c.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    apply mem_edgeFinset.mpr
    exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
  rw [hset, edgeFinset_deleteEdges]
  have he := Finset.card_sdiff_add_card_eq_card hsub
  rw [List.toFinset_card_of_nodup hc.isCircuit.isTrail.edges_nodup,
    Walk.length_edges] at he
  exact he

/-- Add one cycle to a decomposition of the graph left after deleting that
cycle.  The resulting pieces are standard, so in particular they satisfy the
exact admissibility predicate in the specification. -/
theorem add_cycle_to_decomposition {V : Type u} [Fintype V] (G : SimpleGraph V)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle)
    (D : Finset (G.deleteEdges c.edgeSet).Subgraph)
    (hgood : ∀ K ∈ D, Independent.IsStandardPiece (G.deleteEdges c.edgeSet) K)
    (hd : IsDecomposition (G.deleteEdges c.edgeSet) D) :
    ∃ D' : Finset G.Subgraph,
      (∀ K ∈ D', Independent.IsStandardPiece G K) ∧
      IsDecomposition G D' ∧ D'.card ≤ D.card + 1 := by
  classical
  let R := G.deleteEdges c.edgeSet
  let hRG : R ≤ G := G.deleteEdges_le c.edgeSet
  let f : R.Subgraph → G.Subgraph := fun K ↦ K.map (Hom.ofLE hRG)
  let E : Finset G.Subgraph := D.image f
  have hEmem : ∀ K ∈ E, K.edgeSet ⊆ R.edgeSet := by
    intro K hK
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
    simpa [f] using J.edgeSet_subset
  have hEdisj : (E : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet) := by
    intro K hK L hL hKL
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨J', hJ', rfl⟩ := Finset.mem_image.mp hL
    have hne : J ≠ J' := fun he ↦ hKL (congrArg f he)
    change Disjoint (f J).edgeSet (f J').edgeSet
    simp only [f, edgeSet_map_of_le]
    exact hd.1 hJ hJ' hne
  have hcross : ∀ K ∈ E, Disjoint c.toSubgraph.edgeSet K.edgeSet := by
    intro K hK
    apply Set.disjoint_left.mpr
    intro e heC heK
    have heR := hEmem K hK heK
    have heNot : e ∉ c.edgeSet := (show e ∈ G.edgeSet \ c.edgeSet by simpa [R] using heR).2
    apply heNot
    simpa using heC
  refine ⟨insert c.toSubgraph E, ?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact Or.inl ⟨v, c, hc, rfl⟩
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
      exact standard_piece_map_of_le hRG J (hgood J hJ)
  · constructor
    · intro K hK L hL hKL
      rcases Finset.mem_insert.mp hK with rfl | hK
      · rcases Finset.mem_insert.mp hL with hL | hL
        · exact (hKL hL.symm).elim
        · exact hcross L hL
      · rcases Finset.mem_insert.mp hL with rfl | hL
        · exact (hcross K hK).symm
        · exact hEdisj hK hL hKL
    · ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨K, hK, heK⟩
        exact K.edgeSet_subset heK
      · intro heG
        by_cases heC : e ∈ c.edgeSet
        · refine ⟨c.toSubgraph, Finset.mem_insert_self _ _, ?_⟩
          simpa using heC
        · have heR : e ∈ R.edgeSet := by
            simp [R, heG, heC]
          have hcvr : e ∈ ⋃ K ∈ D, K.edgeSet := hd.2.symm ▸ heR
          simp only [Set.mem_iUnion] at hcvr
          obtain ⟨J, hJ, heJ⟩ := hcvr
          refine ⟨f J, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨J, hJ, rfl⟩), ?_⟩
          simpa [f] using heJ
  · calc
      (insert c.toSubgraph E).card ≤ E.card + 1 := Finset.card_insert_le _ _
      _ ≤ D.card + 1 := Nat.add_le_add_right Finset.card_image_le 1

/-- Cardinality of the finite edge set, independent of the particular
`Fintype` instance used for `edgeFinset`. -/
@[simp] theorem edgeFinset_card_eq_ncard {V : Type u} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

/-- Existence of a decomposition into canonical simple cycles and individual
edges with at most `B` pieces. -/
def HasStandardDecomposition {V : Type u} (G : SimpleGraph V) (B : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ K ∈ D, Independent.IsStandardPiece G K) ∧ IsDecomposition G D ∧ D.card ≤ B

/-- The single-edge decomposition, normalized to canonical pieces. -/
theorem has_standard_decomposition_of_edge_count {V : Type u} [Fintype V]
    (G : SimpleGraph V) : HasStandardDecomposition G G.edgeSet.ncard := by
  obtain ⟨D, hgood, hd, hcard⟩ := Independent.normalize_decomposition G
    (CounterexampleAnalysis.edgePieces G)
    (CounterexampleAnalysis.edgePieces_isDecomposition G)
    (CounterexampleAnalysis.edgePieces_are_edges G)
  refine ⟨D, hgood, hd, hcard.trans ?_⟩
  rw [CounterexampleAnalysis.edgePieces_card, edgeFinset_card_eq_ncard]

/-- One greedy phase: if all graphs with at most `k*n` edges can be split into
`B` pieces, then any graph has `B + m/(k+2)` pieces, where `m` is its number
of edges.  Only simple cycles of length at least `k+2` are removed in the
phase. -/
theorem greedy_phase {V : Type u} [Fintype V] (k B : ℕ) (hk : 1 ≤ k)
    (hbase : ∀ H : SimpleGraph V, H.edgeSet.ncard ≤ k * Fintype.card V →
      HasStandardDecomposition H B) :
    ∀ H : SimpleGraph V,
      HasStandardDecomposition H (B + H.edgeSet.ncard / (k + 2)) := by
  classical
  have aux : ∀ m : ℕ, ∀ H : SimpleGraph V, H.edgeSet.ncard = m →
      HasStandardDecomposition H (B + m / (k + 2)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H hm
      by_cases hsparse : H.edgeSet.ncard ≤ k * Fintype.card V
      · obtain ⟨D, hg, hd, hc⟩ := hbase H hsparse
        exact ⟨D, hg, hd, hc.trans (Nat.le_add_right _ _)⟩
      · have hdense : k * Fintype.card V < H.edgeFinset.card := by
          rw [edgeFinset_card_eq_ncard]
          omega
        obtain ⟨v, c, hc, hl⟩ := long_cycle_of_dense H k hk hdense
        let R := H.deleteEdges c.edgeSet
        have hdecr : R.edgeSet.ncard + c.length = H.edgeSet.ncard := by
          simpa only [edgeFinset_card_eq_ncard] using card_delete_cycle H c hc
        have hlt : R.edgeSet.ncard < m := by omega
        obtain ⟨D, hg, hd, hD⟩ := ih R.edgeSet.ncard hlt R rfl
        obtain ⟨D', hg', hd', hD'⟩ := add_cycle_to_decomposition H c hc D hg hd
        refine ⟨D', hg', hd', ?_⟩
        have hp : 0 < k + 2 := by omega
        have hquot : R.edgeSet.ncard / (k + 2) + 1 ≤ m / (k + 2) := by
          calc
            R.edgeSet.ncard / (k + 2) + 1 =
                (R.edgeSet.ncard + (k + 2) * 1) / (k + 2) := by
              rw [Nat.add_mul_div_left _ _ hp]
            _ ≤ m / (k + 2) := Nat.div_le_div_right (by omega)
        omega
  intro H
  exact aux H.edgeSet.ncard H rfl

/-- Dyadic density bound: if the graph has at most `n*2^r` edges, then
`n*(2*r+1)` standard pieces suffice. -/
theorem dyadic_decomposition {V : Type u} [Fintype V] (r : ℕ) :
    ∀ H : SimpleGraph V, H.edgeSet.ncard ≤ Fintype.card V * 2 ^ r →
      HasStandardDecomposition H (Fintype.card V * (2 * r + 1)) := by
  classical
  induction r with
  | zero =>
    intro H hH
    obtain ⟨D, hg, hd, hD⟩ := has_standard_decomposition_of_edge_count H
    refine ⟨D, hg, hd, ?_⟩
    simpa using hD.trans (by simpa using hH)
  | succ r ih =>
    let n := Fintype.card V
    let k := 2 ^ r
    have hk : 1 ≤ k := by
      have hp : 0 < 2 ^ r := by positivity
      dsimp [k]
      omega
    have hbase : ∀ H : SimpleGraph V, H.edgeSet.ncard ≤ k * Fintype.card V →
        HasStandardDecomposition H (Fintype.card V * (2 * r + 1)) := by
      intro H hH
      apply ih H
      simpa [k, Nat.mul_comm] using hH
    intro H hH
    obtain ⟨D, hg, hd, hD⟩ := greedy_phase k (n * (2 * r + 1)) hk hbase H
    refine ⟨D, hg, hd, ?_⟩
    have hq : H.edgeSet.ncard / (k + 2) ≤ 2 * n := by
      apply Nat.div_le_of_le_mul
      calc
        H.edgeSet.ncard ≤ n * 2 ^ (r + 1) := by simpa [n] using hH
        _ = k * (2 * n) := by dsimp [k]; rw [Nat.pow_succ]; ring
        _ ≤ (k + 2) * (2 * n) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    calc
      D.card ≤ n * (2 * r + 1) + H.edgeSet.ncard / (k + 2) := hD
      _ ≤ n * (2 * r + 1) + 2 * n := Nat.add_le_add_left hq _
      _ = Fintype.card V * (2 * (r + 1) + 1) := by dsimp [n]; ring

/-- **Partial progress, not the conjecture.** Every finite simple graph on
`n` vertices has an exact edge decomposition into simple cycles and single
edges using at most `n*(2*log₂(n+2)+3)` pieces. -/
theorem all_graphs_have_nlogn_decomposition {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      D.card ≤ Fintype.card V * (2 * Nat.log2 (Fintype.card V + 2) + 3) := by
  classical
  let n := Fintype.card V
  let r := Nat.log2 (n + 2) + 1
  have he : G.edgeSet.ncard ≤ n * n := by
    have h := G.card_edgeFinset_le_card_choose_two
    rw [edgeFinset_card_eq_ncard] at h
    calc
      G.edgeSet.ncard ≤ n.choose 2 := h
      _ ≤ n ^ 2 := Nat.choose_le_pow n 2
      _ = n * n := by ring
  have hn : n ≤ 2 ^ r := by
    have hp : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (n + 2)
    rw [← Nat.log2_eq_log_two] at hp
    dsimp [r]
    omega
  have hdense : G.edgeSet.ncard ≤ Fintype.card V * 2 ^ r := by
    exact he.trans (Nat.mul_le_mul_left n hn)
  obtain ⟨D, hgood, hd, hD⟩ := dyadic_decomposition r G hdense
  refine ⟨D, ?_, hd, ?_⟩
  · intro K hK
    exact Independent.standard_piece_is_admissible G K (hgood K hK)
  · calc
      D.card ≤ Fintype.card V * (2 * r + 1) := hD
      _ = Fintype.card V * (2 * Nat.log2 (Fintype.card V + 2) + 3) := by
        dsimp [r, n]
        ring

/-- The explicit real-valued bound corresponding to the preceding theorem. -/
noncomputable def nlogUpper (n : ℕ) : ℝ :=
  (n : ℝ) * (2 * (Nat.log2 (n + 2) : ℝ) + 3)

/-- The explicit bound really is `O(n log n)`, with the usual real logarithm.
This is an asymptotic statement about the proven bound, not the linear
conjecture. -/
theorem nlogUpper_isBigO :
    nlogUpper =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (10 / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  let L := Nat.log2 (n + 2)
  have hLnat : 1 ≤ L := by
    dsimp [L]
    rw [Nat.log2_eq_log_two]
    apply Nat.le_log_of_pow_le (by norm_num : 1 < (2 : ℕ))
    simp
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hLnat
  have hpowNat : 2 ^ L ≤ n + 2 := by
    dsimp [L]
    rw [Nat.log2_eq_log_two]
    apply Nat.pow_log_le_self
    omega
  have hpow : (2 : ℝ) ^ L ≤ (n : ℝ) + 2 := by exact_mod_cast hpowNat
  have hlogpow : (L : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 2) := by
    have hh := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ L by positivity) hpow
    simpa [Real.log_pow] using hh
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hquad : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlogshift : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have hh := Real.log_le_log (show (0 : ℝ) < (n : ℝ) + 2 by positivity) hquad
    simpa [Real.log_pow] using hh
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLbound : (L : ℝ) ≤ (2 * Real.log (n : ℝ)) / Real.log 2 := by
    apply (le_div_iff₀ hlogtwo).mpr
    exact hlogpow.trans hlogshift
  have hfactor : 2 * (L : ℝ) + 3 ≤ 5 * ((2 * Real.log (n : ℝ)) / Real.log 2) := by
    linarith
  have hposf : 0 ≤ (n : ℝ) * (2 * (L : ℝ) + 3) := by positivity
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hposg : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlogn
  calc
    ‖nlogUpper n‖ = (n : ℝ) * (2 * (L : ℝ) + 3) := by
      change ‖(n : ℝ) * (2 * (L : ℝ) + 3)‖ = _
      rw [Real.norm_eq_abs, abs_of_nonneg hposf]
    _ ≤ (n : ℝ) * (5 * ((2 * Real.log (n : ℝ)) / Real.log 2)) :=
      mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)
    _ = (10 / Real.log 2) * ‖(n : ℝ) * Real.log (n : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hposg]
      ring

/-- Quantified in the same form as the specification, but with an `O(n log n)`
bounding function.  This is strictly weaker than the conjectured `O(n)`
assertion and does not use either unproved declaration from the specification. -/
theorem exists_unconditional_nlogn_bound :
    ∃ f : ℕ → ℝ,
      (f =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph,
          (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
          (D.card : ℝ) ≤ f (Fintype.card V) := by
  refine ⟨nlogUpper, nlogUpper_isBigO, ?_⟩
  intro V _ _ G
  obtain ⟨D, hg, hd, hc⟩ := all_graphs_have_nlogn_decomposition G
  refine ⟨D, hg, hd, ?_⟩
  dsimp [nlogUpper]
  exact_mod_cast hc

#print axioms long_cycle_of_min_degree
#print axioms edge_bound_of_no_long_cycle
#print axioms long_cycle_of_dense
#print axioms edgeSet_map_of_le
#print axioms standard_piece_map_of_le
#print axioms card_delete_cycle
#print axioms add_cycle_to_decomposition
#print axioms edgeFinset_card_eq_ncard
#print axioms HasStandardDecomposition
#print axioms has_standard_decomposition_of_edge_count
#print axioms greedy_phase
#print axioms dyadic_decomposition
#print axioms all_graphs_have_nlogn_decomposition
#print axioms nlogUpper
#print axioms nlogUpper_isBigO
#print axioms exists_unconditional_nlogn_bound

end Erdos184.GreedyUpper
