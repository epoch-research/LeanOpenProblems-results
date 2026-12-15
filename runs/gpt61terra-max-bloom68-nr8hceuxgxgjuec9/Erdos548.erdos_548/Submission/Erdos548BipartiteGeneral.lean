import Submission.Erdos548BipartiteGreedy
import Submission.Erdos548CriticalCore
import Submission.Erdos548Analysis
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
A weighted two-part pruning criterion and its application to bipartite hosts.
This is a restricted-host result, not a proof of unrestricted Erdős--Sós.
-/

open SimpleGraph Erdos548BipartiteGreedy
open scoped Classical

namespace Erdos548BipartiteGeneral

set_option linter.unusedSectionVars false

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Crossing incidences, counted from the first side.  For disjoint sides
this is exactly the number of edges between them. -/
def cross (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) : ℕ :=
  ∑ a ∈ A, (B.filter (G.Adj a)).card

lemma cross_comm (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) :
    cross G A B = cross G B A := by
  classical
  unfold cross
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : G.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ G.Adj b a := fun hh => h hh.symm
    simp [h, h']

lemma cross_empty_left (G : SimpleGraph W) [DecidableRel G.Adj] (B : Finset W) :
    cross G ∅ B = 0 := by simp [cross]

lemma cross_empty_right (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset W) :
    cross G A ∅ = 0 := by rw [cross_comm, cross_empty_left]

lemma cross_erase_left (G : SimpleGraph W) [DecidableRel G.Adj]
    (A B : Finset W) (a : W) (ha : a ∈ A) :
    cross G (A.erase a) B + (B.filter (G.Adj a)).card = cross G A B := by
  classical
  unfold cross
  exact Finset.sum_erase_add _ _ ha

lemma cross_erase_right (G : SimpleGraph W) [DecidableRel G.Adj]
    (A B : Finset W) (b : W) (hb : b ∈ B) :
    cross G A (B.erase b) + (A.filter (G.Adj b)).card = cross G A B := by
  rw [cross_comm G A (B.erase b), cross_comm G A B]
  exact cross_erase_left G B A b hb

/-- A positive weighted crossing surplus has a nonempty subpair with
opposite-part degrees strictly above the corresponding vertex costs. -/
theorem weighted_cross_core (G : SimpleGraph W) [DecidableRel G.Adj]
    (A B : Finset W) (α β : ℕ)
    (h : α*A.card + β*B.card < cross G A B) :
    ∃ A' B' : Finset W, A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (∀ a ∈ A', α < (B'.filter (G.Adj a)).card) ∧
      (∀ b ∈ B', β < (A'.filter (G.Adj b)).card) := by
  classical
  let candidates : Finset (Finset W × Finset W) :=
    (A.powerset.product B.powerset).filter fun p =>
      α*p.1.card + β*p.2.card < cross G p.1 p.2
  have hcandidates : candidates.Nonempty := by
    refine ⟨(A,B), ?_⟩
    simp [candidates,h]
  obtain ⟨P,hP,hmin⟩ := Finset.exists_min_image candidates
    (fun p : Finset W × Finset W => p.1.card+p.2.card) hcandidates
  rcases P with ⟨A',B'⟩
  have hP' := Finset.mem_filter.mp hP
  have hpair := Finset.mem_product.mp hP'.1
  have hAsub : A' ⊆ A := Finset.mem_powerset.mp hpair.1
  have hBsub : B' ⊆ B := Finset.mem_powerset.mp hpair.2
  have hpos : α*A'.card + β*B'.card < cross G A' B' := hP'.2
  have hAne : A'.Nonempty := by
    by_contra hn
    have he : A' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he,cross_empty_left] at hpos
  have hBne : B'.Nonempty := by
    by_contra hn
    have he : B' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he,cross_empty_right] at hpos
  refine ⟨A',B',hAsub,hBsub,hAne,hBne,?_,?_⟩
  · intro a ha
    have hnot : cross G (A'.erase a) B' ≤ α*(A'.erase a).card + β*B'.card := by
      by_contra hn
      have hbad : α*(A'.erase a).card + β*B'.card < cross G (A'.erase a) B' := by omega
      have hcand : (A'.erase a,B') ∈ candidates := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr hBsub⟩, hbad⟩
        exact (Finset.erase_subset a A').trans hAsub
      have hle := hmin (A'.erase a,B') hcand
      have hcard := Finset.card_erase_lt_of_mem ha
      simp only at hle
      omega
    have hcard : (A'.erase a).card + 1 = A'.card := Finset.card_erase_add_one ha
    have hcost : α*(A'.erase a).card + α = α*A'.card := by
      calc
        α*(A'.erase a).card + α = α*((A'.erase a).card+1) := by ring
        _ = α*A'.card := by rw [hcard]
    have hedge := cross_erase_left G A' B' a ha
    omega
  · intro b hb
    have hnot : cross G A' (B'.erase b) ≤ α*A'.card + β*(B'.erase b).card := by
      by_contra hn
      have hbad : α*A'.card + β*(B'.erase b).card < cross G A' (B'.erase b) := by omega
      have hcand : (A',B'.erase b) ∈ candidates := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hAsub, Finset.mem_powerset.mpr ?_⟩, hbad⟩
        exact (Finset.erase_subset b B').trans hBsub
      have hle := hmin (A',B'.erase b) hcand
      have hcard := Finset.card_erase_lt_of_mem hb
      simp only at hle
      omega
    have hcard : (B'.erase b).card + 1 = B'.card := Finset.card_erase_add_one hb
    have hcost : β*(B'.erase b).card + β = β*B'.card := by
      calc
        β*(B'.erase b).card + β = β*((B'.erase b).card+1) := by ring
        _ = β*B'.card := by rw [hcard]
    have hedge := cross_erase_right G A' B' b hb
    omega

/-- Weighted crossing density embeds a properly two-colored tree, with its
false color in A and true color in B.  Edges within the host parts are allowed. -/
theorem weighted_cross_contains_colored_tree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (c : V → Bool) (hcolor : ∀ x y, T.Adj x y → c x ≠ c y)
    (A B : Finset W) (hdis : Disjoint A B)
    (hcost : ((colorPart c true).card-1)*A.card +
      ((colorPart c false).card-1)*B.card < cross G A B) : T.IsContained G := by
  classical
  obtain ⟨A',B',hAsub,hBsub,hAne,hBne,hA,hB⟩ := weighted_cross_core G A B
    ((colorPart c true).card-1) ((colorPart c false).card-1) hcost
  let parts : Bool → Finset W := fun b => if b then B' else A'
  have hparts : Disjoint (parts false) (parts true) := by
    simpa [parts] using (hdis.mono hAsub hBsub)
  have hdeg : ∀ b x, x ∈ parts b →
      (colorPart c (!b)).card ≤ ((parts (!b)).filter (G.Adj x)).card := by
    intro b x hx
    cases b
    · have hxA : x ∈ A' := by simpa [parts] using hx
      have hh := hA x hxA
      have hh' : (colorPart c true).card ≤ (B'.filter (G.Adj x)).card := by omega
      simpa [parts] using hh'
    · have hxB : x ∈ B' := by simpa [parts] using hx
      have hh := hB x hxB
      have hh' : (colorPart c false).card ≤ (A'.filter (G.Adj x)).card := by omega
      simpa [parts] using hh'
  have hnonempty : ∀ b, (parts b).Nonempty := by
    intro b
    cases b
    · simpa [parts] using hAne
    · simpa [parts] using hBne
  obtain ⟨root⟩ := hT.connected.nonempty
  obtain ⟨image,himage⟩ := hnonempty (c root)
  obtain ⟨f,_,_⟩ := rooted_colored_tree_embedding (Fintype.card V) T G c parts
    rfl hT hcolor hparts hdeg root image himage
  exact ⟨f⟩

/-- A nontrivial finite tree has a proper two-coloring with both color
classes nonempty and total size k+1. -/
theorem tree_two_color_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree) :
    ∃ c : V → Bool, (∀ x y, T.Adj x y → c x ≠ c y) ∧
      0 < (colorPart c false).card ∧ 0 < (colorPart c true).card ∧
      (colorPart c false).card + (colorPart c true).card = k+1 := by
  classical
  obtain ⟨col⟩ := hT.isBipartite
  let c : V → Bool := fun x => decide (col x = 0)
  have hc : ∀ x y, T.Adj x y → c x ≠ c y := by
    intro x y hxy
    have hfin : ∀ x y : Fin 2, x ≠ y → decide (x = 0) ≠ decide (y = 0) := by decide
    exact hfin (col x) (col y) (col.valid hxy)
  have hedge : T.edgeFinset.card = k := by
    have he := hT.card_edgeFinset
    omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [hedge]; omega)
  have hxy : ∃ x y, T.Adj x y := by
    induction e using Sym2.ind with
    | _ x y => exact ⟨x,y,by simpa using he⟩
  obtain ⟨x,y,hxy⟩ := hxy
  have hne : c x ≠ c y := hc x y hxy
  have hfalse : ∃ z, c z = false := by
    cases hx : c x <;> cases hy : c y
    · simp_all
    · exact ⟨x,hx⟩
    · exact ⟨y,hy⟩
    · simp_all
  have htrue : ∃ z, c z = true := by
    cases hx : c x <;> cases hy : c y
    · simp_all
    · exact ⟨y,hy⟩
    · exact ⟨x,hx⟩
    · simp_all
  have hp : 0 < (colorPart c false).card := by
    obtain ⟨z,hz⟩ := hfalse
    exact Finset.card_pos.mpr ⟨z,by simp [colorPart,hz]⟩
  have hq : 0 < (colorPart c true).card := by
    obtain ⟨z,hz⟩ := htrue
    exact Finset.card_pos.mpr ⟨z,by simp [colorPart,hz]⟩
  refine ⟨c,hc,hp,hq,?_⟩
  simpa [hcard] using colorPart_card_sum c

/-- Any dense crossing subgraph contains every tree of the indicated size;
the ambient host may have arbitrary additional edges. -/
theorem dense_cross_contains_tree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (A B : Finset W) (hdis : Disjoint A B)
    (hdense : (k-1)*(A.card+B.card) < 2*cross G A B) : T.IsContained G := by
  classical
  obtain ⟨c,hc,hx,hy,hsum⟩ := tree_two_color_nonempty T k hk hcard hT
  let x := (colorPart c false).card
  let y := (colorPart c true).card
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hsum' : x+y = k+1 := hsum
  have hxy : (y-1)+(x-1) = k-1 := by omega
  have hcostsum : ((y-1)*A.card+(x-1)*B.card) +
      ((x-1)*A.card+(y-1)*B.card) = (k-1)*(A.card+B.card) := by
    calc
      ((y-1)*A.card+(x-1)*B.card) + ((x-1)*A.card+(y-1)*B.card) =
          ((y-1)+(x-1))*(A.card+B.card) := by ring
      _ = (k-1)*(A.card+B.card) := by rw [hxy]
  have hsplit : (y-1)*A.card+(x-1)*B.card < cross G A B ∨
      (x-1)*A.card+(y-1)*B.card < cross G A B := by omega
  rcases hsplit with hfirst | hsecond
  · apply weighted_cross_contains_colored_tree T G hT c hc A B hdis
    simpa [x,y] using hfirst
  · apply weighted_cross_contains_colored_tree T G hT c hc B A hdis.symm
    rw [cross_comm G B A]
    change (y-1)*B.card+(x-1)*A.card < cross G A B
    omega

/-- Strict Erdős--Sós for every bipartite host with displayed finite parts,
including disconnected hosts and isolated vertices outside the parts. -/
theorem bipartite_with_strict {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (A B : Finset W) (hbip : G.IsBipartiteWith (A : Set W) (B : Set W))
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card) : T.IsContained G := by
  classical
  have hdis : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  have hcross : cross G A B = G.edgeFinset.card := by
    unfold cross
    calc
      (∑ a ∈ A, (B.filter (G.Adj a)).card) = ∑ a ∈ A, G.degree a := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← isBipartiteWith_neighborFinset hbip ha, G.card_neighborFinset_eq_degree]
      _ = G.edgeFinset.card := isBipartiteWith_sum_degrees_eq_card_edges hbip
  have hcardAB : A.card+B.card ≤ Fintype.card W := by
    have hh := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdis] at hh
    exact hh
  have hcrossdense : (k-1)*(A.card+B.card) < 2*cross G A B := by
    calc
      (k-1)*(A.card+B.card) ≤ (k-1)*Fintype.card W := Nat.mul_le_mul_left _ hcardAB
      _ < 2*G.edgeFinset.card := hdense
      _ = 2*cross G A B := by rw [hcross]
  exact dense_cross_contains_tree T G k hk hcard hT A B hdis hcrossdense

/-- Strict Erdős--Sós for arbitrary bipartite hosts, not just semiregular ones. -/
theorem bipartite_strict {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hbip : G.IsBipartite)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card) : T.IsContained G := by
  classical
  obtain ⟨s,t,hst⟩ := hbip.exists_isBipartiteWith
  let A : Finset W := s.toFinset
  let B : Finset W := t.toFinset
  have hbip' : G.IsBipartiteWith (A : Set W) (B : Set W) := by
    simpa [A,B] using hst
  exact bipartite_with_strict T G k hk hcard hT A B hbip' hdense

/-- The exact source statement for every bipartite host, including k=0. -/
theorem source_bipartite (n k : ℕ) (hkn : k+1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (hG : ((k : ℚ)-1)/2*n+1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (hT : T.IsTree) : T.IsContained G := by
  classical
  by_cases hk0 : k = 0
  · subst k
    exact Erdos548Analysis.singleton_always_contained n (by omega) G T
  have hk : 1 ≤ k := by omega
  have hsub : ((k-1 : ℕ) : ℚ) = (k : ℚ)-1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hq : ((k-1 : ℕ) : ℚ)*n < 2*(G.edgeSet.ncard : ℚ) := by
    rw [hsub]
    linarith
  have hnat : (k-1)*n < 2*G.edgeSet.ncard := by exact_mod_cast hq
  have heq : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hdense : (k-1)*Fintype.card (Fin n) < 2*G.edgeFinset.card := by
    simpa [heq] using hnat
  exact bipartite_strict T G k hk (by simp) hT hbip hdense

/-- Every T-free host has the target-specific weighted bound on all disjoint
crossing pairs, regardless of edges inside the two host parts. -/
theorem tree_free_weighted_cross_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (c : V → Bool) (hcolor : ∀ x y, T.Adj x y → c x ≠ c y)
    (A B : Finset W) (hdis : Disjoint A B) (hfree : ¬ T.IsContained G) :
    cross G A B ≤ min
      (((colorPart c true).card-1)*A.card + ((colorPart c false).card-1)*B.card)
      (((colorPart c false).card-1)*A.card + ((colorPart c true).card-1)*B.card) := by
  apply le_min
  · by_contra hn
    have hcost : ((colorPart c true).card-1)*A.card +
        ((colorPart c false).card-1)*B.card < cross G A B := Nat.lt_of_not_ge hn
    exact hfree (weighted_cross_contains_colored_tree T G hT c hcolor A B hdis hcost)
  · by_contra hn
    have hcost : ((colorPart c false).card-1)*A.card +
        ((colorPart c true).card-1)*B.card < cross G A B := Nat.lt_of_not_ge hn
    apply hfree
    apply weighted_cross_contains_colored_tree T G hT c hcolor B A hdis.symm
    rw [cross_comm G B A]
    omega

/-- In particular, every disjoint crossing pair of a T-free graph has
average degree at most k-1. -/
theorem tree_free_cross_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (A B : Finset W) (hdis : Disjoint A B) (hfree : ¬ T.IsContained G) :
    2*cross G A B ≤ (k-1)*(A.card+B.card) := by
  by_contra hn
  have hdense : (k-1)*(A.card+B.card) < 2*cross G A B := Nat.lt_of_not_ge hn
  exact hfree (dense_cross_contains_tree T G k hk hcard hT A B hdis hdense)

/-- A crossing incidence count is at most the product of the part sizes. -/
theorem cross_le_product (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) :
    cross G A B ≤ A.card*B.card := by
  classical
  unfold cross
  calc
    (∑ a ∈ A, (B.filter (G.Adj a)).card) ≤ ∑ _a ∈ A, B.card := by
      apply Finset.sum_le_sum
      intro a ha
      exact Finset.card_filter_le B (G.Adj a)
    _ = A.card*B.card := by simp

/-- No graph on at most 2r vertices has a crossing subgraph of average
above r.  Thus the dense-crossing criterion cannot cover these hosts. -/
theorem order_blocks_dense_cross (G : SimpleGraph W) [DecidableRel G.Adj]
    (r : ℕ) (horder : Fintype.card W ≤ 2*r) (A B : Finset W)
    (hdis : Disjoint A B) : 2*cross G A B ≤ r*(A.card+B.card) := by
  classical
  have hcard : A.card+B.card ≤ Fintype.card W := by
    have hh := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdis] at hh
    exact hh
  have hsum : A.card+B.card ≤ 2*r := hcard.trans horder
  have hsq : 4*A.card*B.card ≤ (A.card+B.card)^2 := four_mul_le_sq_add _ _
  have hmul := Nat.mul_le_mul_right (A.card+B.card) hsum
  have hcross := cross_le_product G A B
  nlinarith

/-- If deleting D leaves a bipartite spanning subgraph of a T-free host,
then D contains at least half the density surplus. -/
theorem bipartizing_deletion_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hfree : ¬ T.IsContained G) (D : Finset (Sym2 W))
    (hbip : (G.deleteEdges (D : Set (Sym2 W))).IsBipartite) :
    2*G.edgeFinset.card ≤ (k-1)*Fintype.card W + 2*D.card := by
  classical
  let H : SimpleGraph W := G.deleteEdges (D : Set (Sym2 W))
  have hHG : H ≤ G := SimpleGraph.deleteEdges_le _
  have hbound : 2*H.edgeFinset.card ≤ (k-1)*Fintype.card W := by
    by_contra hn
    have hdense : (k-1)*Fintype.card W < 2*H.edgeFinset.card := Nat.lt_of_not_ge hn
    have hcopy : T.IsContained H := bipartite_strict T H k hk hcard hT hbip hdense
    exact hfree (hcopy.mono_right hHG)
  have heq : H.edgeFinset = G.edgeFinset \ D := SimpleGraph.edgeFinset_deleteEdges D
  have hsub : G.edgeFinset.card - H.edgeFinset.card ≤ D.card := by
    rw [heq, Finset.card_sdiff]
    have hi : (D ∩ G.edgeFinset).card ≤ D.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hle : H.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hHG)
  omega

#print axioms bipartizing_deletion_bound
#print axioms order_blocks_dense_cross
#print axioms cross_le_product
#print axioms source_bipartite
#print axioms tree_free_weighted_cross_bound
#print axioms tree_free_cross_bound
#print axioms bipartite_with_strict
#print axioms bipartite_strict
#print axioms dense_cross_contains_tree
#print axioms tree_two_color_nonempty
#print axioms weighted_cross_contains_colored_tree
#print axioms weighted_cross_core
#print axioms cross_comm
#print axioms cross_erase_left
#print axioms cross_erase_right

end Erdos548BipartiteGeneral
