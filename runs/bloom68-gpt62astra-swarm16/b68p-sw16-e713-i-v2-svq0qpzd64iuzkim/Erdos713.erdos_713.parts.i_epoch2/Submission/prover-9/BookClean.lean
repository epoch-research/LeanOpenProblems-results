import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.EquivFin

/-!
# Cleaning adjacent codegrees in a book-free graph

In the graph induced on `N(x)`, no `y` has `t` neighbors of internal degree at
least `2 * t`: those neighbors can be extended to disjoint two-edge arms from
`y`, giving a book with spine `xy`. Counting incidences to high-degree vertices
bounds both the edge count inside `N(x)` and the cost of cleaning `G`.
-/

namespace BookCleaning

open Finset Function SimpleGraph
open scoped Classical

variable {V : Type*}

/-- No edge `xy` is the spine of `t` internally vertex-disjoint paths `x-a-b-y`.
There is no restriction on extra edges amongst their vertices. -/
def BookFree (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → ¬∃ f g : Fin t → V,
    Injective f ∧ Injective g ∧ (∀ i j, f i ≠ g j) ∧
    (∀ i, f i ≠ y ∧ g i ≠ x ∧ G.Adj x (f i) ∧ G.Adj (f i) (g i) ∧ G.Adj (g i) y)

theorem BookFree.mono {G H : SimpleGraph V} {t : ℕ} (h : BookFree G t) (hHG : H ≤ G) :
    BookFree H t := by
  intro x y hxy ⟨f, g, hf, hg, hfg, hp⟩
  apply h (hHG hxy)
  refine ⟨f, g, hf, hg, hfg, fun i ↦ ?_⟩
  obtain ⟨hfy, hgx, hxf, hfg', hgy⟩ := hp i
  exact ⟨hfy, hgx, hHG hxf, hHG hfg', hHG hgy⟩

private theorem exists_representatives {t : ℕ} (A : Fin t → Finset V)
    (hA : ∀ i, t ≤ (A i).card) : ∃ a : Fin t → V, Injective a ∧ ∀ i, a i ∈ A i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro I
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · calc
      I.card ≤ t := by simpa using card_le_univ I
      _ ≤ (A i).card := hA i
      _ ≤ (I.biUnion A).card := card_le_card (subset_biUnion_of_mem A hi)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of common neighbors, measured in the specified graph. -/
noncomputable def codeg (x y : V) : ℕ := (G.neighborFinset x ∩ G.neighborFinset y).card

/-- Express codegree using any given decision procedure for vertex equality. -/
theorem codeg_eq_card_inter [DecidableEq V] (x y : V) :
    codeg G x y = (G.neighborFinset x ∩ G.neighborFinset y).card := by
  apply congrArg Finset.card
  ext z
  simp

theorem codeg_comm (x y : V) : codeg G x y = codeg G y x := by rw [codeg, inter_comm, codeg]

/-- Neighbors joined to `x` by an edge of codegree at least `L` in `G`. -/
noncomputable def heavyNeighbors (L : ℕ) (x : V) : Finset V :=
  (G.neighborFinset x).filter fun z ↦ L ≤ codeg G x z

@[simp] theorem mem_heavyNeighbors {L : ℕ} {x z : V} :
    z ∈ heavyNeighbors G L x ↔ G.Adj x z ∧ L ≤ codeg G x z := by simp [heavyNeighbors]

/-- The local subdivided-star obstruction: in `G[N(x)]`, a vertex `y` has
fewer than `t` neighbors of internal degree at least `L`, for `L ≥ 2 * t`. -/
theorem card_heavyNeighbors_inter_lt {t L : ℕ} (h : BookFree G t) (hL : 2 * t ≤ L)
    {x y : V} (hxy : G.Adj x y) :
    (heavyNeighbors G L x ∩ G.neighborFinset y).card < t := by
  apply lt_of_not_ge
  intro hcard
  obtain ⟨b, hbr⟩ := Embedding.exists_of_card_le_finset (α := Fin t)
    (s := heavyNeighbors G L x ∩ G.neighborFinset y) (by simpa using hcard)
  have hb (i : Fin t) : (G.Adj x (b i) ∧ L ≤ codeg G x (b i)) ∧ G.Adj y (b i) := by
    have hi : b i ∈ heavyNeighbors G L x ∩ G.neighborFinset y := hbr ⟨i, rfl⟩
    simpa only [mem_inter, mem_heavyNeighbors, mem_neighborFinset] using hi
  -- `b i` is never adjacent to itself; only the *other* chosen `b`s and the
  -- center need to be excluded explicitly. This is why `L = 2 * t` suffices.
  let R (i : Fin t) := insert y ((univ.erase i).map b)
  let A (i : Fin t) := (G.neighborFinset x ∩ G.neighborFinset (b i)) \ R i
  have hR (i : Fin t) : (R i).card ≤ t := calc
    _ ≤ ((univ.erase i).map b).card + 1 := card_insert_le ..
    _ = t := by
      simp only [card_map, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      exact Nat.sub_add_cancel (Nat.zero_lt_of_lt i.isLt)
  have hA (i : Fin t) : t ≤ (A i).card := by
    have hs := le_card_sdiff (R i) (G.neighborFinset x ∩ G.neighborFinset (b i))
    change codeg G x (b i) - (R i).card ≤ (A i).card at hs
    have := (hb i).1.2
    have := hR i
    omega
  obtain ⟨a, ha, haA⟩ := exists_representatives A hA
  have hadj (i : Fin t) : G.Adj x (a i) ∧ G.Adj (b i) (a i) := by
    simpa only [mem_inter, mem_neighborFinset] using (mem_sdiff.mp (haA i)).1
  have haR (i : Fin t) : a i ∉ R i := (mem_sdiff.mp (haA i)).2
  apply h hxy
  refine ⟨a, b, ha, b.injective, ?_, ?_⟩
  · intro i j heq
    by_cases hji : j = i
    · subst j
      exact (hadj i).2.ne heq.symm
    · apply haR i
      rw [heq]
      exact mem_insert_of_mem (mem_map.mpr ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩, rfl⟩)
  · intro i
    exact ⟨fun heq ↦ haR i (by simp [R, heq]), (hb i).1.1.ne.symm,
      (hadj i).1, (hadj i).2.symm, (hb i).2.symm⟩

/-- The sum of the internal degrees of the high-degree vertices of `G[N(x)]`,
counted instead by the other endpoint of each incidence. -/
theorem sum_codeg_heavyNeighbors_le {t L : ℕ} (h : BookFree G t) (hL : 2 * t ≤ L) (x : V) :
    ∑ z ∈ heavyNeighbors G L x, codeg G x z ≤ (t - 1) * G.degree x := by
  have hab (z : V) : (G.neighborFinset x).bipartiteAbove G.Adj z =
      G.neighborFinset x ∩ G.neighborFinset z := by ext w; simp
  have hbe (y : V) : (heavyNeighbors G L x).bipartiteBelow G.Adj y =
      heavyNeighbors G L x ∩ G.neighborFinset y := by ext z; simp [G.adj_comm]
  calc
    _ = ∑ z ∈ heavyNeighbors G L x, ((G.neighborFinset x).bipartiteAbove G.Adj z).card :=
      by simp only [hab, codeg]
    _ = ∑ y ∈ G.neighborFinset x, ((heavyNeighbors G L x).bipartiteBelow G.Adj y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ ≤ ∑ _y ∈ G.neighborFinset x, (t - 1) := by
      apply sum_le_sum
      intro y hy
      rw [hbe]
      exact Nat.le_sub_one_of_lt <|
        card_heavyNeighbors_inter_lt G h hL ((G.mem_neighborFinset x y).mp hy)
    _ = _ := by simp [Nat.mul_comm]

/-- Full directed edge count inside `N(x)`, expressed without an induced graph. -/
theorem sum_codeg_neighbors_le {t : ℕ} (h : BookFree G t) (x : V) :
    ∑ z ∈ G.neighborFinset x, codeg G x z ≤ (3 * t - 2) * G.degree x := by
  let low := (G.neighborFinset x).filter fun z ↦ ¬ 2 * t ≤ codeg G x z
  have hlow : ∑ z ∈ low, codeg G x z ≤ (2 * t - 1) * G.degree x := calc
    _ ≤ ∑ _z ∈ low, (2 * t - 1) := sum_le_sum fun z hz ↦
      Nat.le_sub_one_of_lt (lt_of_not_ge (mem_filter.mp hz).2)
    _ = (2 * t - 1) * low.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (filter_subset ..))
  calc
    _ = (∑ z ∈ heavyNeighbors G (2 * t) x, codeg G x z) + ∑ z ∈ low, codeg G x z :=
      (sum_filter_add_sum_filter_not (G.neighborFinset x) (fun z ↦ 2 * t ≤ codeg G x z) _).symm
    _ ≤ (t - 1) * G.degree x + (2 * t - 1) * G.degree x :=
      Nat.add_le_add (sum_codeg_heavyNeighbors_le G h le_rfl x) hlow
    _ = _ := by rw [← Nat.add_mul, show t - 1 + (2 * t - 1) = 3 * t - 2 by omega]

/-- Codegrees summed along all edges at `x` count each edge of `G[N(x)]` twice. -/
theorem sum_codeg_eq_twice_card_edges_neighborhood (x : V) :
    ∑ z ∈ G.neighborFinset x, codeg G x z =
      2 * (G.induce (G.neighborSet x)).edgeFinset.card := by
  calc
    _ = ∑ z : G.neighborSet x, codeg G x z := sum_subtype _ (G.mem_neighborFinset x) _
    _ = ∑ z : G.neighborSet x, (G.induce (G.neighborSet x)).degree z := by
      apply sum_congr rfl
      intro z _
      have heq := congrArg Finset.card (map_neighborFinset_induce (G := G) z)
      simpa only [card_map, card_neighborFinset_eq_degree, ← neighborFinset_def, codeg,
        inter_comm (G.neighborFinset z.val)] using heq.symm
    _ = _ := (G.induce (G.neighborSet x)).sum_degrees_eq_twice_card_edges

/-- The neighborhood is sparse; this counts actual (unordered) induced edges. -/
theorem twice_card_edges_neighborhood_le {t : ℕ} (h : BookFree G t) (x : V) :
    2 * (G.induce (G.neighborSet x)).edgeFinset.card ≤ (3 * t - 2) * G.degree x := by
  rw [← sum_codeg_eq_twice_card_edges_neighborhood]
  exact sum_codeg_neighbors_le G h x

/-- Ordered triangles, counted by first vertex and then by the first incident edge. -/
theorem sum_codeg_all_neighbors_le {t : ℕ} (h : BookFree G t) :
    ∑ x, ∑ y ∈ G.neighborFinset x, codeg G x y ≤ (3 * t - 2) * (2 * G.edgeFinset.card) := by
  have hs := sum_le_sum (s := (univ : Finset V)) fun x _ ↦ sum_codeg_neighbors_le G h x
  rwa [← mul_sum, G.sum_degrees_eq_twice_card_edges] at hs

/-- The number of deleted edges *at one vertex*, weighted by the cutoff.
For large cutoffs the constant here is only `t - 1`. -/
theorem mul_card_heavyNeighbors_le {t L : ℕ} (h : BookFree G t) (hL : 2 * t ≤ L) (x : V) :
    L * (heavyNeighbors G L x).card ≤ (t - 1) * G.degree x := calc
  _ = ∑ _z ∈ heavyNeighbors G L x, L := by simp [Nat.mul_comm]
  _ ≤ ∑ z ∈ heavyNeighbors G L x, codeg G x z :=
    sum_le_sum fun _ hz ↦ ((mem_heavyNeighbors G).mp hz).2
  _ ≤ _ := sum_codeg_heavyNeighbors_le G h hL x

/-- Keep exactly the edges whose codegree in the *original* graph is below `L`. -/
noncomputable def cleanGraph (L : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ codeg G x y < L
  symm := ⟨fun x y hxy ↦ ⟨hxy.1.symm, (codeg_comm G x y) ▸ hxy.2⟩⟩
  loopless := ⟨fun _ hxx ↦ hxx.1.ne rfl⟩

noncomputable instance (L : ℕ) : DecidableRel (cleanGraph G L).Adj := Classical.decRel _

@[simp] theorem cleanGraph_adj {L : ℕ} {x y : V} :
    (cleanGraph G L).Adj x y ↔ G.Adj x y ∧ codeg G x y < L := Iff.rfl

theorem cleanGraph_le (L : ℕ) : cleanGraph G L ≤ G := by
  intro x y hxy
  exact hxy.1

theorem codeg_le_of_le {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) (x y : V) :
    codeg H x y ≤ codeg G x y := by
  apply card_le_card
  intro z hz
  simp only [mem_inter, mem_neighborFinset] at hz ⊢
  exact ⟨hHG hz.1, hHG hz.2⟩

/-- Codegrees in the cleaned graph itself satisfy the strict cutoff. -/
theorem cleanGraph_codeg_lt {L : ℕ} {x y : V} (hxy : (cleanGraph G L).Adj x y) :
    codeg (cleanGraph G L) x y < L :=
  (codeg_le_of_le G (cleanGraph_le G L) x y).trans_lt hxy.2

theorem degree_cleanGraph_add_card_heavyNeighbors (L : ℕ) (x : V) :
    (cleanGraph G L).degree x + (heavyNeighbors G L x).card = G.degree x := by
  have hthin : (cleanGraph G L).neighborFinset x =
      (G.neighborFinset x).filter fun z ↦ ¬ L ≤ codeg G x z := by ext z; simp
  change ((cleanGraph G L).neighborFinset x).card + _ = (G.neighborFinset x).card
  rw [hthin, add_comm]
  exact card_filter_add_card_filter_not _

/-- Every removed edge is counted once at each of its two endpoints. -/
theorem sum_card_heavyNeighbors (L : ℕ) :
    ∑ x, (heavyNeighbors G L x).card =
      2 * (G.edgeFinset.card - (cleanGraph G L).edgeFinset.card) := by
  have hs := sum_congr (s₂ := (univ : Finset V)) rfl fun x _ ↦
    degree_cleanGraph_add_card_heavyNeighbors G L x
  simp only [sum_add_distrib, sum_degrees_eq_twice_card_edges] at hs
  omega

/-- For `L ≥ 2 * t`, deleting even *all* originally heavy edges costs at most
`(t - 1)/L` of the original edge count (stated without division). -/
theorem cleanGraph_loss_le_of_two_mul_le {t L : ℕ} (h : BookFree G t) (hL : 2 * t ≤ L) :
    L * (G.edgeFinset.card - (cleanGraph G L).edgeFinset.card) ≤ (t - 1) * G.edgeFinset.card := by
  have hall := sum_le_sum (s := (univ : Finset V)) fun x _ ↦ mul_card_heavyNeighbors_le G h hL x
  rw [← mul_sum, ← mul_sum, sum_card_heavyNeighbors, G.sum_degrees_eq_twice_card_edges,
    Nat.mul_left_comm L 2, Nat.mul_left_comm (t - 1) 2] at hall
  exact Nat.le_of_mul_le_mul_left hall (by decide)

/-- Uniform-in-`L` edge-loss estimate. No positivity assumption is needed. -/
theorem cleanGraph_loss_le {t : ℕ} (h : BookFree G t) (L : ℕ) :
    L * (G.edgeFinset.card - (cleanGraph G L).edgeFinset.card) ≤ (2 * t - 1) * G.edgeFinset.card := by
  by_cases hL : 2 * t ≤ L
  · exact (cleanGraph_loss_le_of_two_mul_le G h hL).trans (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.mul_le_mul (by omega) (Nat.sub_le ..)

/-- A spanning subgraph with all adjacent codegrees `< L`, losing at most a
`(2 * t - 1)/L` fraction of the edges when `L > 0`. It is still book-free by `BookFree.mono`. -/
theorem exists_clean_subgraph {t : ℕ} (h : BookFree G t) (L : ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ ⦃x y : V⦄, H.Adj x y → codeg H x y < L) ∧
      L * (G.edgeFinset.card - H.edgeFinset.card) ≤ (2 * t - 1) * G.edgeFinset.card :=
  ⟨cleanGraph G L, cleanGraph_le G L, fun ⦃_ _⦄ hxy ↦ cleanGraph_codeg_lt G hxy,
    cleanGraph_loss_le G h L⟩

end BookCleaning
