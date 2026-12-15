import Submission.LargeIndependence

/-!
# Global-optimum swaps

A minimum-edge vertex set cannot be improved by an equal-size swap.  We record
its exact edge-count identity, and then average swaps between two independent
sets.  No triangle-freeness hypothesis or problem specification is needed.
-/

namespace GlobalSwap

open Finset
open scoped BigOperators
open LargeIndependence

variable {V : Type*}

/-- `A` has the fewest induced edges among all sets of its cardinality. -/
def IsGlobalMin (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ T : Finset V, T.card = A.card →
    (G.induce (A : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard


/-- For disjoint sets, `pairCount` really is the number of *unordered*
crossing edges, namely the edge count of mathlib's `SimpleGraph.between`. -/
theorem pairCount_eq_crossing_edges [Fintype V] (G : SimpleGraph V) (X Y : Finset V)
    (hdis : Disjoint X Y) :
    pairCount G X Y = (G.between (X : Set V) (Y : Set V)).edgeSet.ncard := by
  classical
  let H := G.between (X : Set V) (Y : Set V)
  have hbi : H.IsBipartiteWith (X : Set V) (Y : Set V) :=
    SimpleGraph.between_isBipartiteWith (Finset.disjoint_coe.mpr hdis)
  have hdeg (x : V) (hx : x ∈ X) : H.degree x = degreeIn G Y x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.isBipartiteWith_neighborFinset hbi hx]
    unfold degreeIn
    congr 1
    apply Finset.filter_congr
    intro y hy
    simp [H, SimpleGraph.between_adj, hx, hy]
  calc
    pairCount G X Y = ∑ x ∈ X, H.degree x := by
      unfold pairCount
      apply Finset.sum_congr rfl
      intro x hx
      exact (hdeg x hx).symm
    _ = H.edgeFinset.card := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbi
    _ = H.edgeSet.ncard := by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

open Classical in
/-- Exact edge accounting for removing `X` from `A` and adding `Y`.  No
independence or equality-of-sizes assumption is needed.  The counts on both
sides are natural numbers, so no truncated subtraction occurs. -/
theorem twiceEdges_swap_identity (G : SimpleGraph V) (A X Y : Finset V)
    (hX : X ⊆ A) (hY : Disjoint A Y) :
    twiceEdges G ((A \ X) ∪ Y) + 2 * pairCount G X A + 2 * pairCount G X Y =
      twiceEdges G A + twiceEdges G X + twiceEdges G Y + 2 * pairCount G Y A := by
  classical
  have hRX : Disjoint (A \ X) X := Finset.sdiff_disjoint
  have hRY : Disjoint (A \ X) Y := hY.mono_left Finset.sdiff_subset
  have hA := twiceEdges_union G (A \ X) X hRX
  rw [Finset.sdiff_union_of_subset hX, pairCount_comm G (A \ X) X] at hA
  have hS := twiceEdges_union G (A \ X) Y hRY
  rw [pairCount_comm G (A \ X) Y] at hS
  have hDX : pairCount G X A = pairCount G X (A \ X) + twiceEdges G X := by
    have h := pairCount_union_right G X (A \ X) X hRX
    rw [Finset.sdiff_union_of_subset hX] at h
    exact h
  have hDY : pairCount G Y A = pairCount G Y (A \ X) + pairCount G X Y := by
    have h := pairCount_union_right G Y (A \ X) X hRX
    rw [Finset.sdiff_union_of_subset hX, pairCount_comm G Y X] at h
    exact h
  omega


open Classical in
/-- The same swap identity with the usual (undoubled) induced-edge counts. -/
theorem induced_edges_swap_identity (G : SimpleGraph V) (A X Y : Finset V)
    (hX : X ⊆ A) (hY : Disjoint A Y) :
    (G.induce (((A \ X) ∪ Y : Finset V) : Set V)).edgeSet.ncard +
      pairCount G X A + pairCount G X Y =
      (G.induce (A : Set V)).edgeSet.ncard + (G.induce (X : Set V)).edgeSet.ncard +
        (G.induce (Y : Set V)).edgeSet.ncard + pairCount G Y A := by
  have h := twiceEdges_swap_identity G A X Y hX hY
  simp only [twiceEdges_eq_two_mul_induced] at h
  omega

open Classical in
/-- An equal-size swap preserves the cardinality. -/
theorem card_swap (A X Y : Finset V) (hX : X ⊆ A) (hY : Disjoint A Y)
    (hcard : X.card = Y.card) : ((A \ X) ∪ Y).card = A.card := by
  classical
  rw [Finset.card_union_of_disjoint (hY.mono_left Finset.sdiff_subset),
    Finset.card_sdiff_of_subset hX]
  have hle := Finset.card_le_card hX
  omega

open Classical in
/-- For independent swap sets, the exact identity has no internal-edge terms. -/
theorem independent_swap_identity (G : SimpleGraph V) (A X Y : Finset V)
    (hX : X ⊆ A) (hY : Disjoint A Y)
    (hXi : G.IsIndepSet (X : Set V)) (hYi : G.IsIndepSet (Y : Set V)) :
    twiceEdges G ((A \ X) ∪ Y) + 2 * pairCount G X A + 2 * pairCount G X Y =
      twiceEdges G A + 2 * pairCount G Y A := by
  have h := twiceEdges_swap_identity G A X Y hX hY
  rw [twiceEdges_eq_zero_of_indep G X hXi, twiceEdges_eq_zero_of_indep G Y hYi] at h
  simpa using h

/-- The pointwise equal-size swap inequality. -/
theorem global_min_swap (G : SimpleGraph V) (A X Y : Finset V)
    (hmin : IsGlobalMin G A) (hX : X ⊆ A) (hY : Disjoint A Y)
    (hXi : G.IsIndepSet (X : Set V)) (hYi : G.IsIndepSet (Y : Set V))
    (hcard : X.card = Y.card) :
    pairCount G X A + pairCount G X Y ≤ pairCount G Y A := by
  classical
  have hcard' := card_swap A X Y hX hY hcard
  have hopt := hmin ((A \ X) ∪ Y) hcard'
  have hopt' : twiceEdges G A ≤ twiceEdges G ((A \ X) ∪ Y) := by
    rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced]
    exact Nat.mul_le_mul_left 2 hopt
  have hid := independent_swap_identity G A X Y hX hY hXi hYi
  omega


/-- Exact sum of additive weights over the `r`-element subsets of `S`, for
positive `r`.  Each vertex occurs in exactly `choose (|S|-1) (r-1)` subsets. -/
theorem sum_powersetCard_weights_of_pos (S : Finset V) (r : ℕ) (w : V → ℕ)
    (hr : 0 < r) :
    (∑ T ∈ S.powersetCard r, ∑ x ∈ T, w x) =
      (S.card - 1).choose (r - 1) * ∑ x ∈ S, w x := by
  classical
  calc
    (∑ T ∈ S.powersetCard r, ∑ x ∈ T, w x) =
        ∑ T ∈ S.powersetCard r, ∑ x ∈ S, if x ∈ T then w x else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      have hsub : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
      rw [← Finset.sum_filter]
      congr 1
      exact (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)).symm
    _ = ∑ x ∈ S, ∑ T ∈ S.powersetCard r, if x ∈ T then w x else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ x ∈ S, (S.card - 1).choose (r - 1) * w x := by
      apply Finset.sum_congr rfl
      intro x hx
      have hc : ((S.powersetCard r).filter (fun T => x ∈ T)).card =
          (S.card - 1).choose (r - 1) := by
        have h := Finset.card_filter_powersetCard_subset {x} S r
          (Finset.singleton_subset_iff.mpr hx) (by simp; omega)
        simpa only [Finset.singleton_subset_iff, Finset.card_singleton] using h
      rw [← Finset.sum_filter]
      simp [hc, Nat.mul_comm]
    _ = _ := by rw [Finset.mul_sum]

/-- Division-free fixed-size subset averaging.  The identity also covers
`r = 0` and `r > |S|`. -/
theorem sum_powersetCard_weights (S : Finset V) (r : ℕ) (w : V → ℕ) :
    S.card * (∑ T ∈ S.powersetCard r, ∑ x ∈ T, w x) =
      S.card.choose r * (r * ∑ x ∈ S, w x) := by
  classical
  by_cases hr : r = 0
  · subst r
    simp
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    rw [sum_powersetCard_weights_of_pos S r w hrpos]
    have hc : S.card * (S.card - 1).choose (r - 1) = S.card.choose r * r := by
      have h := Nat.choose_mul (n := S.card) (k := r) (s := 1) (by omega)
      simpa only [Nat.choose_one_right] using h.symm
    rw [← Nat.mul_assoc, hc]
    ring

/-- The same exact average specialized to cross-edge counts. -/
theorem sum_powersetCard_pairCount (G : SimpleGraph V) (S D : Finset V) (r : ℕ) :
    S.card * (∑ T ∈ S.powersetCard r, pairCount G T D) =
      S.card.choose r * (r * pairCount G S D) := by
  simpa only [pairCount] using sum_powersetCard_weights S r (degreeIn G D)

/-- Averaging any pointwise additive inequality over all size-`r` subsets.
There is no division or positivity assumption on `|S|` or `r`. -/
theorem average_linear_bound (S : Finset V) (r : ℕ) (f g : V → ℕ) (c d : ℕ)
    (hr : r ≤ S.card)
    (h : ∀ T ∈ S.powersetCard r,
      c + (∑ x ∈ T, f x) ≤ d + (∑ x ∈ T, g x)) :
    S.card * c + r * (∑ x ∈ S, f x) ≤
      S.card * d + r * (∑ x ∈ S, g x) := by
  classical
  have hsum := Finset.sum_le_sum h
  have hmul := Nat.mul_le_mul_left S.card hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard] at hmul
  rw [Nat.mul_add, Nat.mul_add, sum_powersetCard_weights S r f,
    sum_powersetCard_weights S r g] at hmul
  have hchoose : 0 < S.card.choose r := Nat.choose_pos hr
  apply Nat.le_of_mul_le_mul_left ?_ hchoose
  calc
    S.card.choose r * (S.card * c + r * ∑ x ∈ S, f x) =
        S.card * (S.card.choose r * c) + S.card.choose r * (r * ∑ x ∈ S, f x) := by ring
    _ ≤ S.card * (S.card.choose r * d) + S.card.choose r * (r * ∑ x ∈ S, g x) := hmul
    _ = S.card.choose r * (S.card * d + r * ∑ x ∈ S, g x) := by ring


/-- When `|X| ≤ |Y|`, average all swaps removing `X` and adding a
`|X|`-element subset of `Y`. -/
theorem global_min_swap_of_card_le (G : SimpleGraph V) (A X Y : Finset V)
    (hmin : IsGlobalMin G A) (hX : X ⊆ A) (hY : Disjoint A Y)
    (hXi : G.IsIndepSet (X : Set V)) (hYi : G.IsIndepSet (Y : Set V))
    (hle : X.card ≤ Y.card) :
    Y.card * pairCount G X A + X.card * pairCount G X Y ≤
      X.card * pairCount G Y A := by
  classical
  have havg := average_linear_bound Y X.card
    (degreeIn G X) (degreeIn G A) (pairCount G X A) 0 hle (by
      intro T hT
      have hsub : T ⊆ Y := (Finset.mem_powersetCard.mp hT).1
      have hcard : X.card = T.card := (Finset.mem_powersetCard.mp hT).2.symm
      have hi : G.IsIndepSet (T : Set V) := by
        intro x hx y hy hne
        exact hYi (hsub hx) (hsub hy) hne
      have hswap := global_min_swap G A X T hmin hX (hY.mono_right hsub) hXi hi hcard
      rw [pairCount_comm G X T] at hswap
      simpa only [zero_add, pairCount] using hswap)
  simp only [mul_zero, zero_add] at havg
  change Y.card * pairCount G X A + X.card * pairCount G Y X ≤
    X.card * pairCount G Y A at havg
  rw [pairCount_comm G Y X] at havg
  exact havg

/-- When `|Y| ≤ |X|`, average all swaps removing a `|Y|`-element subset of
`X` and adding `Y`. -/
theorem global_min_swap_of_card_ge (G : SimpleGraph V) (A X Y : Finset V)
    (hmin : IsGlobalMin G A) (hX : X ⊆ A) (hY : Disjoint A Y)
    (hXi : G.IsIndepSet (X : Set V)) (hYi : G.IsIndepSet (Y : Set V))
    (hle : Y.card ≤ X.card) :
    Y.card * pairCount G X A + Y.card * pairCount G X Y ≤
      X.card * pairCount G Y A := by
  classical
  have havg := average_linear_bound X Y.card
    (fun x => degreeIn G A x + degreeIn G Y x) (fun _ => 0)
    0 (pairCount G Y A) hle (by
      intro T hT
      have hsub : T ⊆ X := (Finset.mem_powersetCard.mp hT).1
      have hcard : T.card = Y.card := (Finset.mem_powersetCard.mp hT).2
      have hi : G.IsIndepSet (T : Set V) := by
        intro x hx y hy hne
        exact hXi (hsub hx) (hsub hy) hne
      have hswap := global_min_swap G A T Y hmin (hsub.trans hX) hY hi hYi hcard
      simpa only [zero_add, add_zero, Finset.sum_add_distrib, Finset.sum_const_zero,
        pairCount] using hswap)
  simp only [mul_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const_zero,
    add_zero] at havg
  change Y.card * (pairCount G X A + pairCount G X Y) ≤
    X.card * pairCount G Y A at havg
  simpa only [Nat.mul_add] using havg

/-- **Exact global-optimum swap inequality.**  Here `pairCount G X A` is
`∑ x ∈ X, d_A(x)`, `pairCount G Y A` is `∑ y ∈ Y, d_A(y)`, and the pair
count from `X` to `Y` is the number of crossing edges (the sets are disjoint).
The sizes may even be zero, and the ambient vertex type need not be finite.
The usual formulation is
`|X| DY - |Y| DX ≥ min(|X|, |Y|) E(X,Y)`; this statement avoids natural-number
subtraction. -/
theorem global_min_swap_inequality (G : SimpleGraph V) (A X Y : Finset V)
    (hmin : IsGlobalMin G A) (hX : X ⊆ A) (hY : Disjoint A Y)
    (hXi : G.IsIndepSet (X : Set V)) (hYi : G.IsIndepSet (Y : Set V)) :
    Y.card * pairCount G X A + min X.card Y.card * pairCount G X Y ≤
      X.card * pairCount G Y A := by
  rcases le_total X.card Y.card with hle | hge
  · simpa only [min_eq_left hle] using
      global_min_swap_of_card_le G A X Y hmin hX hY hXi hYi hle
  · simpa only [min_eq_right hge] using
      global_min_swap_of_card_ge G A X Y hmin hX hY hXi hYi hge

open Classical in
/-- The same inequality using an explicit globally minimal `k`-set and
`Y ⊆ univ \ A`.  This form displays the two degree sums directly. -/
theorem global_min_k_set_swap_inequality [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (A X Y : Finset V) (hA : A.card = k)
    (hmin : ∀ T : Finset V, T.card = k →
      (G.induce (A : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard)
    (hX : X ⊆ A) (hY : Y ⊆ (Finset.univ \ A))
    (hXi : G.IsIndepSet (X : Set V)) (hYi : G.IsIndepSet (Y : Set V)) :
    Y.card * (∑ x ∈ X, degreeIn G A x) + min X.card Y.card * pairCount G X Y ≤
      X.card * (∑ y ∈ Y, degreeIn G A y) := by
  classical
  have hmin' : IsGlobalMin G A := by
    intro T hT
    exact hmin T (hT.trans hA)
  have hdis : Disjoint A Y := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxY
    exact (Finset.mem_sdiff.mp (hY hxY)).2 hxA
  change Y.card * pairCount G X A + min X.card Y.card * pairCount G X Y ≤
    X.card * pairCount G Y A
  exact global_min_swap_inequality G A X Y hmin' hX hdis hXi hYi


open Classical in
/-- The `k`-set inequality with `E(X,Y)` expressed as the ordinary unordered
edge count of the crossing-edge subgraph. -/
theorem global_min_k_set_swap_between_inequality [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (A X Y : Finset V) (hA : A.card = k)
    (hmin : ∀ T : Finset V, T.card = k →
      (G.induce (A : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard)
    (hX : X ⊆ A) (hY : Y ⊆ (Finset.univ \ A))
    (hXi : G.IsIndepSet (X : Set V)) (hYi : G.IsIndepSet (Y : Set V)) :
    Y.card * (∑ x ∈ X, degreeIn G A x) +
      min X.card Y.card * (G.between (X : Set V) (Y : Set V)).edgeSet.ncard ≤
      X.card * (∑ y ∈ Y, degreeIn G A y) := by
  classical
  have hdis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hxX hxY
    exact (Finset.mem_sdiff.mp (hY hxY)).2 (hX hxX)
  rw [← pairCount_eq_crossing_edges G X Y hdis]
  exact global_min_k_set_swap_inequality G k A X Y hA hmin hX hY hXi hYi

end GlobalSwap

#print axioms GlobalSwap.pairCount_eq_crossing_edges
#print axioms GlobalSwap.twiceEdges_swap_identity
#print axioms GlobalSwap.induced_edges_swap_identity
#print axioms GlobalSwap.global_min_swap
#print axioms GlobalSwap.sum_powersetCard_weights
#print axioms GlobalSwap.average_linear_bound
#print axioms GlobalSwap.global_min_swap_inequality
#print axioms GlobalSwap.global_min_k_set_swap_inequality
#print axioms GlobalSwap.global_min_k_set_swap_between_inequality
