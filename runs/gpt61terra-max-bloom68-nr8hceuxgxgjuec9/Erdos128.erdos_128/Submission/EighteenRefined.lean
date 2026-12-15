import Submission.Eighteen

/-!
# Further structural results at order eighteen

The high-degree induced graph has minimum degree at least four. On nine
vertices it is bipartite by the Andrásfai–Erdős–Sós theorem; its two sides
then force a forbidden complete bipartite four-by-four subgraph. Thus there
are at least ten degree-six vertices and at least 46 edges.

The ten-high-vertex case is further constrained: it requires at least four
degree-five vertices. In particular, the degree-sum identity and a second
four-by-four argument exclude 46 and 47 edges, improving the edge lower bound
to 48. These are partial structural results, not a complete order-18 theorem.
-/

namespace Erdos128Eighteen

open Finset LargeIndependence
open scoped BigOperators

variable {V : Type} [Fintype V]

open Classical in
omit [Fintype V] in
/-- Induced degree is the number of neighbors in the inducing set. -/
theorem induced_degree_eq_degreeIn (G : SimpleGraph V) (B : Finset V)
    (x : ↥(B : Set V)) : (G.induce (B : Set V)).degree x = degreeIn G B x := by
  classical
  have h := (G.induce (B : Set V)).degree_eq_sum_if_adj (R := ℕ) x
  simp only [Nat.cast_id, SimpleGraph.induce_adj] at h
  have hs : (∑ y : ↥(B : Set V), if G.Adj x y then (1 : ℕ) else 0) =
      ∑ y ∈ B, if G.Adj x y then (1 : ℕ) else 0 := by
    exact (Finset.sum_subtype (F := inferInstanceAs (Fintype ↥(B : Set V))) B
      (fun _ => Iff.rfl) (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm
  rw [hs] at h
  simpa only [degreeIn, Finset.card_eq_sum_ones, Finset.sum_filter] using h

open Classical in
/-- A two-colorable graph of minimum degree `d ≥ 4` and at most `2d+1`
vertices contains a complete four-by-four bipartite subgraph. -/
theorem colorable_small_min_degree_has_four_four (J : SimpleGraph V) (d : ℕ)
    (hd : 4 ≤ d) (hpos : 0 < Fintype.card V) (hcard : Fintype.card V ≤ 2 * d + 1)
    (hdeg : ∀ v, d ≤ J.degree v) (hcolor : J.Colorable 2) :
    ∃ A B : Finset V, A.card = 4 ∧ B.card = 4 ∧
      J.IsIndepSet (A : Set V) ∧ J.IsIndepSet (B : Set V) ∧
      Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, J.Adj a b := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨c⟩ := hcolor
  let P : Finset V := Finset.univ.filter (fun x => c x = 0)
  let Q : Finset V := Pᶜ
  have hPcolor (x : V) (hx : x ∈ P) : c x = 0 := by
    simpa [P] using hx
  have hQcolor (x : V) (hx : x ∈ Q) : c x = 1 := by
    have hn : c x ≠ 0 := by simpa [Q, P] using hx
    exact Fin.eq_one_of_ne_zero (c x) hn
  have hPi : J.IsIndepSet (P : Set V) := by
    intro x hx y hy _ hxy
    exact c.valid hxy ((hPcolor x hx).trans (hPcolor y hy).symm)
  have hQi : J.IsIndepSet (Q : Set V) := by
    intro x hx y hy _ hxy
    exact c.valid hxy ((hQcolor x hx).trans (hQcolor y hy).symm)
  have hdis : Disjoint P Q := disjoint_compl_right
  have hNQ (x : V) (hx : x ∈ P) : J.neighborFinset x ⊆ Q := by
    intro y hy
    by_contra hn
    have hyP : y ∈ P := by simpa [Q] using hn
    have hxy := (J.mem_neighborFinset x y).mp hy
    exact hPi hx hyP hxy.ne hxy
  have hNP (x : V) (hx : x ∈ Q) : J.neighborFinset x ⊆ P := by
    intro y hy
    by_contra hn
    have hyQ : y ∈ Q := by simpa [Q] using hn
    have hxy := (J.mem_neighborFinset x y).mp hy
    exact hQi hx hyQ hxy.ne hxy
  have hQbound (x : V) (hx : x ∈ P) : d ≤ Q.card := by
    have h := Finset.card_le_card (hNQ x hx)
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using (hdeg x).trans h
  have hPbound (x : V) (hx : x ∈ Q) : d ≤ P.card := by
    have h := Finset.card_le_card (hNP x hx)
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using (hdeg x).trans h
  obtain ⟨r⟩ := ‹Nonempty V›
  have hrpos : 0 < (J.neighborFinset r).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have h := hdeg r
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hrpos
  have hPQbound : d ≤ P.card ∧ d ≤ Q.card := by
    by_cases hrP : r ∈ P
    · have haQ := hNQ r hrP ha
      exact ⟨hPbound a haQ, hQbound r hrP⟩
    · have hrQ : r ∈ Q := by simp [Q, hrP]
      have haP := hNP r hrQ ha
      exact ⟨hPbound r hrQ, hQbound a haP⟩
  have hsum : P.card + Q.card ≤ 2 * d + 1 := by
    have h := Finset.card_add_card_compl P
    simp only [← h] at hcard
    simpa [Q] using hcard
  have hcomplete (p : V) (hp : p ∈ P) (q : V) (hq : q ∈ Q) : J.Adj p q := by
    by_cases hP4 : P.card = d
    · have heq : J.neighborFinset q = P :=
        Finset.eq_of_subset_of_card_le (hNP q hq) (by
          rw [hP4, SimpleGraph.card_neighborFinset_eq_degree]
          exact hdeg q)
      have hpN : p ∈ J.neighborFinset q := by rw [heq]; exact hp
      exact ((J.mem_neighborFinset q p).mp hpN).symm
    · have hQ4 : Q.card = d := by omega
      have heq : J.neighborFinset p = Q :=
        Finset.eq_of_subset_of_card_le (hNQ p hp) (by
          rw [hQ4, SimpleGraph.card_neighborFinset_eq_degree]
          exact hdeg p)
      have hqN : q ∈ J.neighborFinset p := by rw [heq]; exact hq
      exact (J.mem_neighborFinset p q).mp hqN
  obtain ⟨A, hAP, hA⟩ := Finset.exists_subset_card_eq (show 4 ≤ P.card by omega)
  obtain ⟨B, hBQ, hB⟩ := Finset.exists_subset_card_eq (show 4 ≤ Q.card by omega)
  refine ⟨A, B, hA, hB, ?_, ?_, hdis.mono hAP hBQ, ?_⟩
  · exact Set.Pairwise.mono (by simpa using hAP) hPi
  · exact Set.Pairwise.mono (by simpa using hBQ) hQi
  · intro a ha b hb
    exact hcomplete a (hAP ha) b (hBQ hb)

open Classical in
/-- Every triangle-free graph on nine vertices with minimum degree at least
four contains a complete bipartite subgraph with independent sides of size four. -/
theorem nine_min_degree_four_has_four_four (J : SimpleGraph V)
    (hfree : J.CliqueFree 3) (hV : Fintype.card V = 9)
    (hdeg : ∀ v, 4 ≤ J.degree v) :
    ∃ A B : Finset V, A.card = 4 ∧ B.card = 4 ∧
      J.IsIndepSet (A : Set V) ∧ J.IsIndepSet (B : Set V) ∧
      Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, J.Adj a b := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin : 4 ≤ J.minDegree := J.le_minDegree_of_forall_le_degree 4 hdeg
  have hcolor : J.Colorable 2 := by
    apply J.colorable_of_cliqueFree_lt_minDegree (r := 2) hfree
    simp only [hV]
    norm_num
    omega
  exact colorable_small_min_degree_has_four_four J 4 (by omega) (by omega)
    (by omega) hdeg hcolor

/-- A forbidden four-by-four subgraph remains forbidden inside every induced graph. -/
theorem no_induced_four_four_complete (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (H : Finset V) (A B : Finset ↥(H : Set V))
    (hA : A.card = 4) (hB : B.card = 4)
    (hAi : (G.induce (H : Set V)).IsIndepSet (A : Set ↥(H : Set V)))
    (hBi : (G.induce (H : Set V)).IsIndepSet (B : Set ↥(H : Set V)))
    (hdis : Disjoint A B)
    (hab : ∀ a ∈ A, ∀ b ∈ B, (G.induce (H : Set V)).Adj a b) : False := by
  classical
  let e : ↥(H : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A' := A.map e
  let B' := B.map e
  have hA' : A'.card = 4 := by simpa [A'] using hA
  have hB' : B'.card = 4 := by simpa [B'] using hB
  have hAi' : G.IsIndepSet (A' : Set V) := by
    intro x hx y hy hxy hadj
    change x ∈ A.map e at hx
    change y ∈ A.map e at hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hAi hu hv (fun h => hxy (congrArg Subtype.val h)) hadj
  have hBi' : G.IsIndepSet (B' : Set V) := by
    intro x hx y hy hxy hadj
    change x ∈ B.map e at hx
    change y ∈ B.map e at hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hBi hu hv (fun h => hxy (congrArg Subtype.val h)) hadj
  have hdis' : Disjoint A' B' := (Finset.disjoint_map e).mpr hdis
  have hab' (a : V) (ha : a ∈ A') (b : V) (hb : b ∈ B') : G.Adj a b := by
    change a ∈ A.map e at ha
    change b ∈ B.map e at hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    exact hab u hu v hv
  exact no_independent_four_four_complete G hfree hV hd A' B' hA' hB' hAi' hBi' hdis' hab'

/-- The degree-six vertices cannot be exactly nine. -/
theorem six_degree_vertices_card_ne_nine (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    (sixDegreeVertices G).card ≠ 9 := by
  classical
  intro hH
  let H := sixDegreeVertices G
  let J := G.induce (H : Set V)
  have hJfree : J.CliqueFree 3 := by
    exact (G.cliqueFree_induce_iff (H : Set V) 3).mpr hfree.cliqueFreeOn
  have hJcard : Fintype.card (H : Set V) = 9 := by
    calc
      _ = H.card := by simp
      _ = 9 := hH
  have hJdeg (x : ↥(H : Set V)) : 4 ≤ J.degree x := by
    change 4 ≤ (G.induce (H : Set V)).degree x
    rw [induced_degree_eq_degreeIn]
    have hx : G.degree x = 6 := (mem_sixDegreeVertices G x).mp x.property
    exact six_degree_has_four_six_neighbors G hfree hV hd x hx
  obtain ⟨A, B, hA, hB, hAi, hBi, hdis, hab⟩ :=
    nine_min_degree_four_has_four_four J hJfree hJcard hJdeg
  exact no_induced_four_four_complete G hfree hV hd H A B hA hB hAi hBi hdis hab

/-- A putative dense counterexample has at least ten vertices of degree six. -/
theorem six_degree_vertices_card_ge_ten (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    10 ≤ (sixDegreeVertices G).card := by
  have hlo := six_degree_vertices_card_ge_nine G hfree hV hd
  have hne := six_degree_vertices_card_ne_nine G hfree hV hd
  omega

open Classical in
/-- A six-degree root with no five-degree neighbor has at least five
six-degree neighbors.  Its six neighbors have total degree at least 34. -/
theorem six_degree_has_five_six_neighbors_without_five_neighbors (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (r : V) (hr : G.degree r = 6)
    (hn : ∀ x ∈ G.neighborFinset r, G.degree x ≠ 5) :
    5 ≤ degreeIn G (sixDegreeVertices G) r := by
  classical
  let A := G.neighborFinset r
  let H := sixDegreeVertices G
  let P := A.filter (fun v => G.degree v = 6)
  have hA : A.card = 6 := by simp [A, hr]
  have hP : P = H.filter (G.Adj r) := by
    ext x
    simp [P, H, sixDegreeVertices, A, G.mem_neighborFinset, and_comm]
  have hpoint (x : V) (hx : x ∈ A) :
      G.degree x ≤ 4 + (if G.degree x = 6 then 2 else 0) := by
    have hu := degree_le_six G hfree hV hd x
    have hn5 := hn x hx
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hpoint
  have hind : (∑ x ∈ A, if G.degree x = 6 then (2 : ℕ) else 0) = 2 * P.card := by
    rw [← Finset.sum_filter]
    simp [P, Nat.mul_comm]
  have hconst : (∑ _x ∈ A, (4 : ℕ)) = 24 := by simp [hA]
  simp only [Finset.sum_add_distrib] at hsum
  rw [hconst, hind] at hsum
  have hroot := degree_six_root_neighbor_sum G hfree hV hd r hr
  change 34 ≤ ∑ x ∈ A, G.degree x at hroot
  have hPsize : 5 ≤ P.card := by omega
  rw [hP] at hPsize
  exact hPsize

open Classical in
/-- If there are at most eleven degree-six vertices, some vertex has degree
five.  Otherwise the induced high-degree graph is too dense and bipartite,
which yields the forbidden four-by-four graph. -/
theorem degree_five_exists_of_high_card_le_eleven (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (hHupper : (sixDegreeVertices G).card ≤ 11) :
    ∃ x : V, G.degree x = 5 := by
  classical
  by_contra hn
  have hno (x : V) : G.degree x ≠ 5 := fun h => hn ⟨x, h⟩
  let H := sixDegreeVertices G
  let J := G.induce (H : Set V)
  have hHlower : 10 ≤ H.card := six_degree_vertices_card_ge_ten G hfree hV hd
  have hJcard : Fintype.card (H : Set V) = H.card := by simp
  have hJfree : J.CliqueFree 3 :=
    (G.cliqueFree_induce_iff (H : Set V) 3).mpr hfree.cliqueFreeOn
  have hJdeg (x : ↥(H : Set V)) : 5 ≤ J.degree x := by
    change 5 ≤ (G.induce (H : Set V)).degree x
    rw [induced_degree_eq_degreeIn]
    have hx : G.degree x = 6 := (mem_sixDegreeVertices G x).mp x.property
    exact six_degree_has_five_six_neighbors_without_five_neighbors G hfree hV hd x hx
      (fun y _ => hno y)
  have : Nonempty ↥(H : Set V) := Fintype.card_pos_iff.mp (by rw [hJcard]; omega)
  have hmin : 5 ≤ J.minDegree := J.le_minDegree_of_forall_le_degree 5 hJdeg
  have hcolor : J.Colorable 2 := by
    apply J.colorable_of_cliqueFree_lt_minDegree (r := 2) hJfree
    norm_num
    change H.card ≤ 11 at hHupper
    omega
  obtain ⟨A, B, hA, hB, hAi, hBi, hdis, hab⟩ :=
    colorable_small_min_degree_has_four_four J 5 (by omega)
      (by rw [hJcard]; omega) (by rw [hJcard]; change H.card ≤ 11 at hHupper; omega)
      hJdeg hcolor
  exact no_induced_four_four_complete G hfree hV hd H A B hA hB hAi hBi hdis hab

open Classical in
/-- The edge count lies between 46 and 54. -/
theorem edge_interval_forty_six_fifty_four (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    46 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 54 := by
  classical
  let H := sixDegreeVertices G
  have hH : 10 ≤ H.card := six_degree_vertices_card_ge_ten G hfree hV hd
  have hpoint (x : V) : 4 + (if x ∈ H then 2 else 0) ≤ G.degree x := by
    by_cases hx : x ∈ H
    · have hh : G.degree x = 6 := (mem_sixDegreeVertices G x).mp hx
      simp [hx, hh]
    · have hh := degree_ge_four G hfree hV hd x
      simpa [hx] using hh
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset V)) => hpoint x)
  simp only [Finset.sum_add_distrib] at hs
  have hc : (∑ _x : V, (4 : ℕ)) = 72 := by simp [hV]
  have hhigh : (∑ x : V, if x ∈ H then (2 : ℕ) else 0) = 2 * H.card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [hc, hhigh] at hs
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hdegree := G.sum_degrees_eq_twice_card_edges
  rw [he] at hdegree
  have hu := (edge_interval G hfree hV hd).2
  constructor <;> omega

open Classical in
/-- The exact degree sum, separated into degree-four, degree-five, and
degree-six contributions. -/
theorem degree_sum_from_five_six_counts (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    2 * G.edgeSet.ncard = 72 + 2 * (sixDegreeVertices G).card +
      ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card := by
  classical
  let H := sixDegreeVertices G
  let F : Finset V := Finset.univ.filter (fun x => G.degree x = 5)
  have hpoint (x : V) : G.degree x =
      4 + (if x ∈ H then 2 else 0) + (if G.degree x = 5 then 1 else 0) := by
    have hlo := degree_ge_four G hfree hV hd x
    have hhi := degree_le_six G hfree hV hd x
    by_cases hx : x ∈ H
    · have hx6 : G.degree x = 6 := (mem_sixDegreeVertices G x).mp hx
      simp [hx, hx6]
    · have hx6 : G.degree x ≠ 6 := by
        intro h
        exact hx ((mem_sixDegreeVertices G x).mpr h)
      by_cases hx5 : G.degree x = 5
      · simp [hx, hx5]
      · simp [hx, hx5]
        omega
  have hs : (∑ x : V, G.degree x) =
      ∑ x : V, (4 + (if x ∈ H then 2 else 0) + (if G.degree x = 5 then 1 else 0)) :=
    Finset.sum_congr rfl (fun x _ => hpoint x)
  simp only [Finset.sum_add_distrib] at hs
  have hc : (∑ _x : V, (4 : ℕ)) = 72 := by simp [hV]
  have hhigh : (∑ x : V, if x ∈ H then (2 : ℕ) else 0) = 2 * H.card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  have hfive : (∑ x : V, if G.degree x = 5 then (1 : ℕ) else 0) = F.card := by
    rw [← Finset.sum_filter]
    simp [F]
  rw [hc, hhigh, hfive] at hs
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hdegree := G.sum_degrees_eq_twice_card_edges
  rw [he] at hdegree
  change 2 * G.edgeSet.ncard = 72 + 2 * H.card + F.card
  omega

open Classical in
/-- The edge lower bound improves to 47: at 46 edges there would be exactly
ten degree-six vertices and no degree-five vertex, which is impossible. -/
theorem edge_interval_forty_seven_fifty_four (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    47 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 54 := by
  classical
  have hs := degree_sum_from_five_six_counts G hfree hV hd
  have hlo := six_degree_vertices_card_ge_ten G hfree hV hd
  have hu := (edge_interval G hfree hV hd).2
  have hlow : 47 ≤ G.edgeSet.ncard := by
    by_contra hn
    have hH : (sixDegreeVertices G).card ≤ 11 := by omega
    obtain ⟨x, hx⟩ := degree_five_exists_of_high_card_le_eleven G hfree hV hd hH
    have hf : 1 ≤ ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card := by
      apply Finset.card_pos.mpr
      exact ⟨x, by simp [hx]⟩
    omega
  exact ⟨hlow, hu⟩

open Classical in
/-- If the edge count is at most 47, the degree-six class has exactly ten
vertices and the degree-five class has exactly two. -/
theorem degree_counts_of_at_most_forty_seven_edges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (he : G.edgeSet.ncard ≤ 47) :
    (sixDegreeVertices G).card = 10 ∧
      ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card = 2 := by
  classical
  have hs := degree_sum_from_five_six_counts G hfree hV hd
  have hlo := six_degree_vertices_card_ge_ten G hfree hV hd
  have hH : (sixDegreeVertices G).card ≤ 11 := by omega
  obtain ⟨x, hx⟩ := degree_five_exists_of_high_card_le_eleven G hfree hV hd hH
  have hf : 1 ≤ ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, by simp [hx]⟩
  omega

open Classical in
/-- If there are exactly two degree-five vertices, then every six-degree
vertex with only four six-degree neighbors is adjacent to both of them. -/
theorem high_four_neighbors_sees_all_five_vertices (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (hF : ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card = 2)
    (r : V) (hr : G.degree r = 6) (hrH : degreeIn G (sixDegreeVertices G) r = 4)
    (a : V) (ha : G.degree a = 5) : G.Adj r a := by
  classical
  let A := G.neighborFinset r
  let H := sixDegreeVertices G
  let P := A.filter (fun x => G.degree x = 6)
  let Q := A.filter (fun x => G.degree x ≠ 6)
  let F : Finset V := Finset.univ.filter (fun x => G.degree x = 5)
  have hA : A.card = 6 := by simp [A, hr]
  have hPeq : P = H.filter (G.Adj r) := by
    ext x
    simp [P, H, sixDegreeVertices, A, G.mem_neighborFinset, and_comm]
  have hP : P.card = 4 := by
    rw [hPeq]
    exact hrH
  have hQ : Q.card = 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (fun x => G.degree x = 6)
    change P.card + Q.card = A.card at h
    omega
  have hQfive (x : V) (hx : x ∈ Q) : G.degree x = 5 := by
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
    have hx6 : G.degree x ≠ 6 := (Finset.mem_filter.mp hx).2
    have hxup := degree_le_six G hfree hV hd x
    have hxlo := degree_ge_four G hfree hV hd x
    by_contra hn
    have hx4 : G.degree x = 4 := by omega
    have hpoint (y : V) (hy : y ∈ A) :
        G.degree y + (if y = x then 1 else 0) ≤
          5 + (if G.degree y = 6 then 1 else 0) := by
      by_cases hyx : y = x
      · subst y
        simp [hx4]
      · have hmax := degree_le_six G hfree hV hd y
        simp only [hyx, ↓reduceIte, add_zero]
        split_ifs <;> omega
    have hs := Finset.sum_le_sum hpoint
    have hone : (∑ y ∈ A, if y = x then (1 : ℕ) else 0) = 1 := by simp [hxA]
    have hind : (∑ y ∈ A, if G.degree y = 6 then (1 : ℕ) else 0) = P.card := by
      rw [← Finset.sum_filter]
      simp [P]
    have hconst : (∑ _y ∈ A, (5 : ℕ)) = 30 := by simp [hA]
    simp only [Finset.sum_add_distrib] at hs
    rw [hone, hconst, hind, hP] at hs
    have hroot := degree_six_root_neighbor_sum G hfree hV hd r hr
    change 34 ≤ ∑ y ∈ A, G.degree y at hroot
    omega
  have hQF : Q ⊆ F := by
    intro x hx
    simp [F, hQfive x hx]
  have hQeq : Q = F := Finset.eq_of_subset_of_card_le hQF (by
    change F.card = 2 at hF
    omega)
  have haQ : a ∈ Q := by rw [hQeq]; simp [F, ha]
  exact (G.mem_neighborFinset r a).mp (Finset.mem_filter.mp haQ).1

open Classical in
/-- With only two degree-five vertices, the high vertices having exactly
four high neighbors form an independent set of size at most five. -/
theorem high_four_neighbor_class_independent (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (hF : ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card = 2) :
    let H := sixDegreeVertices G
    let R := H.filter (fun x => degreeIn G H x = 4)
    G.IsIndepSet (R : Set V) ∧ R.card ≤ 5 := by
  classical
  let H := sixDegreeVertices G
  let R := H.filter (fun x => degreeIn G H x = 4)
  change G.IsIndepSet (R : Set V) ∧ R.card ≤ 5
  let F : Finset V := Finset.univ.filter (fun x => G.degree x = 5)
  have hF' : F.card = 2 := hF
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have ha5 : G.degree a = 5 := (Finset.mem_filter.mp ha).2
  have hRsub : R ⊆ G.neighborFinset a := by
    intro x hx
    have hxH : x ∈ H := (Finset.mem_filter.mp hx).1
    have hx4 : degreeIn G H x = 4 := (Finset.mem_filter.mp hx).2
    have hx6 : G.degree x = 6 := (mem_sixDegreeVertices G x).mp hxH
    have hax := high_four_neighbors_sees_all_five_vertices G hfree hV hd hF x hx6 hx4 a ha5
    exact (G.mem_neighborFinset a x).mpr hax.symm
  have hi : G.IsIndepSet (R : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree a)
    intro x hx
    exact (G.mem_neighborFinset a x).mp (hRsub hx)
  have hc := Finset.card_le_card hRsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, ha5] at hc
  exact ⟨hi, hc⟩

open Classical in
/-- On ten vertices, minimum degree four together with an independent
four-degree class of size at most five already forces a four-by-four biclique. -/
theorem ten_min_four_independent_four_class_has_four_four (J : SimpleGraph V)
    (hfree : J.CliqueFree 3) (hcard : Fintype.card V = 10)
    (hdeg : ∀ x, 4 ≤ J.degree x)
    (hind : J.IsIndepSet (((Finset.univ : Finset V).filter (fun x => J.degree x = 4)) : Set V))
    (hrcard : ((Finset.univ : Finset V).filter (fun x => J.degree x = 4)).card ≤ 5) :
    ∃ A B : Finset V, A.card = 4 ∧ B.card = 4 ∧
      J.IsIndepSet (A : Set V) ∧ J.IsIndepSet (B : Set V) ∧
      Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, J.Adj a b := by
  classical
  let R : Finset V := Finset.univ.filter (fun x => J.degree x = 4)
  let S : Finset V := Rᶜ
  have hRc : R.card ≤ 5 := hrcard
  have hRi : J.IsIndepSet (R : Set V) := hind
  have hsum : R.card + S.card = 10 := by
    simp [S, hcard]
  have hS : 5 ≤ S.card := by omega
  have hSdeg (x : V) (hx : x ∈ S) : 5 ≤ J.degree x := by
    have hne : J.degree x ≠ 4 := by simpa [S, R] using hx
    have h := hdeg x
    omega
  have hhigh_edge : ∃ r ∈ S, ∃ a ∈ S, J.Adj r a := by
    by_contra hn
    have hSi : J.IsIndepSet (S : Set V) := by
      intro x hx y hy _ hadj
      exact hn ⟨x, hx, y, hy, hadj⟩
    have hNR (x : V) (hx : x ∈ S) : J.neighborFinset x ⊆ R := by
      intro y hy
      by_contra hny
      have hyS : y ∈ S := by simpa [S] using hny
      have hxy := (J.mem_neighborFinset x y).mp hy
      exact hSi hx hyS hxy.ne hxy
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hRge := Finset.card_le_card (hNR x hx)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hRge
    have hxdeg := hSdeg x hx
    have hR5 : R.card = 5 := by omega
    have hNRequal (y : V) (hy : y ∈ S) : J.neighborFinset y = R :=
      Finset.eq_of_subset_of_card_le (hNR y hy) (by
        rw [hR5, SimpleGraph.card_neighborFinset_eq_degree]
        exact hSdeg y hy)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
    have hz4 : J.degree z = 4 := (Finset.mem_filter.mp hz).2
    have hSN : S ⊆ J.neighborFinset z := by
      intro y hy
      have hzN : z ∈ J.neighborFinset y := by rw [hNRequal y hy]; exact hz
      exact (J.mem_neighborFinset z y).mpr ((J.mem_neighborFinset y z).mp hzN).symm
    have hh := Finset.card_le_card hSN
    rw [SimpleGraph.card_neighborFinset_eq_degree, hz4] at hh
    omega
  obtain ⟨r, hrS, a, haS, hra⟩ := hhigh_edge
  let P := J.neighborFinset r
  let Q := J.neighborFinset a
  have hPlo : 5 ≤ P.card := hSdeg r hrS
  have hQlo : 5 ≤ Q.card := hSdeg a haS
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hzP hzQ
    have hrz := (J.mem_neighborFinset r z).mp hzP
    have haz := (J.mem_neighborFinset a z).mp hzQ
    exact (J.isIndepSet_neighborSet_of_triangleFree hfree z) hrz.symm haz.symm hra.ne hra
  have hPQsum : P.card + Q.card ≤ 10 := by
    have hh := Finset.card_le_card (Finset.subset_univ (P ∪ Q))
    rw [Finset.card_union_of_disjoint hPQ, Finset.card_univ, hcard] at hh
    exact hh
  have hP : P.card = 5 := by omega
  have hQ : Q.card = 5 := by omega
  have hfull : P ∪ Q = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hPQ, hP, hQ])
  have hPi : J.IsIndepSet (P : Set V) := by
    simpa [P] using J.isIndepSet_neighborSet_of_triangleFree hfree r
  have hQi : J.IsIndepSet (Q : Set V) := by
    simpa [Q] using J.isIndepSet_neighborSet_of_triangleFree hfree a
  have hPN (x : V) (hx : x ∈ P) : J.neighborFinset x ⊆ Q := by
    intro y hy
    have hyPQ : y ∈ P ∪ Q := by rw [hfull]; simp
    rcases Finset.mem_union.mp hyPQ with hyP | hyQ
    · have hxy := (J.mem_neighborFinset x y).mp hy
      exact (hPi hx hyP hxy.ne hxy).elim
    · exact hyQ
  have hQN (x : V) (hx : x ∈ Q) : J.neighborFinset x ⊆ P := by
    intro y hy
    have hyPQ : y ∈ P ∪ Q := by rw [hfull]; simp
    rcases Finset.mem_union.mp hyPQ with hyP | hyQ
    · exact hyP
    · have hxy := (J.mem_neighborFinset x y).mp hy
      exact (hQi hx hyQ hxy.ne hxy).elim
  have hbuild (P Q : Finset V) (hP : P.card = 5) (hQ : Q.card = 5)
      (hPi : J.IsIndepSet (P : Set V)) (hQi : J.IsIndepSet (Q : Set V))
      (hdis : Disjoint P Q)
      (hPN : ∀ x ∈ P, J.neighborFinset x ⊆ Q)
      (hQN : ∀ x ∈ Q, J.neighborFinset x ⊆ P)
      (p : V) (hp : p ∈ P) (hp4 : J.degree p = 4) :
      ∃ A B : Finset V, A.card = 4 ∧ B.card = 4 ∧
        J.IsIndepSet (A : Set V) ∧ J.IsIndepSet (B : Set V) ∧
        Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, J.Adj a b := by
    let B := J.neighborFinset p
    have hB : B.card = 4 := hp4
    have hBQ : B ⊆ Q := hPN p hp
    have hpR : p ∈ R := by simp [R, hp4]
    have hcomplete (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ B) : J.Adj x y := by
      have hyQ : y ∈ Q := hBQ hy
      have hpy := (J.mem_neighborFinset p y).mp hy
      have hyne4 : J.degree y ≠ 4 := by
        intro hy4
        have hyR : y ∈ R := by simp [R, hy4]
        exact hRi hpR hyR hpy.ne hpy
      have hyle := Finset.card_le_card (hQN y hyQ)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hP] at hyle
      have hyge := hdeg y
      have hy5 : J.degree y = 5 := by omega
      have heq : J.neighborFinset y = P := Finset.eq_of_subset_of_card_le (hQN y hyQ) (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hP, hy5])
      have hxN : x ∈ J.neighborFinset y := by rw [heq]; exact hx
      exact ((J.mem_neighborFinset y x).mp hxN).symm
    obtain ⟨A, hAP, hA⟩ := Finset.exists_subset_card_eq (show 4 ≤ P.card by omega)
    refine ⟨A, B, hA, hB, ?_, ?_, hdis.mono hAP hBQ, ?_⟩
    · exact Set.Pairwise.mono (by simpa using hAP) hPi
    · exact Set.Pairwise.mono (by simpa using hBQ) hQi
    · intro x hx y hy
      exact hcomplete x (hAP hx) y hy
  by_cases hRempty : R.Nonempty
  · obtain ⟨p, hpR⟩ := hRempty
    have hp4 : J.degree p = 4 := (Finset.mem_filter.mp hpR).2
    have hpPQ : p ∈ P ∪ Q := by rw [hfull]; simp
    rcases Finset.mem_union.mp hpPQ with hpP | hpQ
    · exact hbuild P Q hP hQ hPi hQi hPQ hPN hQN p hpP hp4
    · exact hbuild Q P hQ hP hQi hPi hPQ.symm hQN hPN p hpQ hp4
  · have hRzero : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRempty
    have h5 (x : V) : 5 ≤ J.degree x := by
      have hne : J.degree x ≠ 4 := by
        intro hx
        have hxR : x ∈ R := by simp [R, hx]
        rw [hRzero] at hxR
        exact Finset.notMem_empty x hxR
      have h := hdeg x
      omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hmin : 5 ≤ J.minDegree := J.le_minDegree_of_forall_le_degree 5 h5
    have hc : J.Colorable 2 := by
      apply J.colorable_of_cliqueFree_lt_minDegree (r := 2) hfree
      simp only [hcard]
      norm_num
      omega
    exact colorable_small_min_degree_has_four_four J 5 (by omega) (by omega)
      (by omega) h5 hc

open Classical in
/-- Ten degree-six vertices and exactly two degree-five vertices cannot
occur together in a putative dense counterexample. -/
theorem not_ten_high_with_two_fives (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (hH : (sixDegreeVertices G).card = 10)
    (hF : ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card = 2) : False := by
  classical
  let H := sixDegreeVertices G
  let J := G.induce (H : Set V)
  let R := H.filter (fun x => degreeIn G H x = 4)
  let RJ : Finset ↥(H : Set V) := Finset.univ.filter (fun x => J.degree x = 4)
  let e : ↥(H : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hJcard : Fintype.card (H : Set V) = 10 := by
    calc
      _ = H.card := by simp
      _ = 10 := hH
  have hJfree : J.CliqueFree 3 :=
    (G.cliqueFree_induce_iff (H : Set V) 3).mpr hfree.cliqueFreeOn
  have hJdeg (x : ↥(H : Set V)) : 4 ≤ J.degree x := by
    change 4 ≤ (G.induce (H : Set V)).degree x
    rw [induced_degree_eq_degreeIn]
    have hx6 : G.degree x = 6 := (mem_sixDegreeVertices G x).mp x.property
    exact six_degree_has_four_six_neighbors G hfree hV hd x hx6
  have hRprops := high_four_neighbor_class_independent G hfree hV hd hF
  change G.IsIndepSet (R : Set V) ∧ R.card ≤ 5 at hRprops
  have hsub : RJ.map e ⊆ R := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    have hu4 : J.degree u = 4 := (Finset.mem_filter.mp hu).2
    have hu4' : degreeIn G H u = 4 := by
      rw [← induced_degree_eq_degreeIn G H u]
      exact hu4
    exact Finset.mem_filter.mpr ⟨u.property, hu4'⟩
  have hRJcard : RJ.card ≤ 5 := by
    have hh := Finset.card_le_card hsub
    rw [Finset.card_map] at hh
    omega
  have hRJind : J.IsIndepSet (RJ : Set ↥(H : Set V)) := by
    intro x hx y hy hxy hadj
    have hxR : x.val ∈ R := hsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    have hyR : y.val ∈ R := hsub (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
    exact hRprops.1 hxR hyR (fun h => hxy (Subtype.ext h)) hadj
  have hind : J.IsIndepSet
      (((Finset.univ : Finset ↥(H : Set V)).filter (fun x => J.degree x = 4)) :
        Set ↥(H : Set V)) := hRJind
  have hrcard : ((Finset.univ : Finset ↥(H : Set V)).filter
      (fun x => J.degree x = 4)).card ≤ 5 := hRJcard
  obtain ⟨A, B, hA, hB, hAi, hBi, hdis, hab⟩ :=
    ten_min_four_independent_four_class_has_four_four J hJfree hJcard hJdeg hind hrcard
  exact no_induced_four_four_complete G hfree hV hd H A B hA hB hAi hBi hdis hab

open Classical in
/-- At least four degree-five vertices accompany a high class of size ten. -/
theorem four_five_vertices_of_ten_high (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (hH : (sixDegreeVertices G).card = 10) :
    4 ≤ ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card := by
  classical
  by_contra hn
  have hsum := degree_sum_from_five_six_counts G hfree hV hd
  obtain ⟨x, hx⟩ := degree_five_exists_of_high_card_le_eleven G hfree hV hd (by omega)
  have hFpos : 1 ≤ ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, by simp [hx]⟩
  have hF2 : ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card = 2 := by omega
  exact not_ten_high_with_two_fives G hfree hV hd hH hF2

/-- Every putative dense eighteen-vertex counterexample has at least 48 edges. -/
theorem edge_interval_forty_eight_fifty_four (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    48 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 54 := by
  have hu := (edge_interval G hfree hV hd).2
  have hl : 48 ≤ G.edgeSet.ncard := by
    by_contra hn
    have he : G.edgeSet.ncard ≤ 47 := by omega
    obtain ⟨hH, hF⟩ := degree_counts_of_at_most_forty_seven_edges G hfree hV hd he
    exact not_ten_high_with_two_fives G hfree hV hd hH hF
  exact ⟨hl, hu⟩

open Classical in
/-- The number of degree-five vertices is even, by the degree-sum identity. -/
theorem degree_five_count_even (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card % 2 = 0 := by
  have hs := degree_sum_from_five_six_counts G hfree hV hd
  omega

open Classical in
/-- The three possible degree distributions at the new lower edge bound. -/
theorem degree_counts_of_forty_eight_edges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (he : G.edgeSet.ncard = 48) :
    ((sixDegreeVertices G).card = 10 ∧
      ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card = 4) ∨
    ((sixDegreeVertices G).card = 11 ∧
      ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card = 2) ∨
    ((sixDegreeVertices G).card = 12 ∧
      ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card = 0) := by
  have hs := degree_sum_from_five_six_counts G hfree hV hd
  have hlo := six_degree_vertices_card_ge_ten G hfree hV hd
  omega

open Classical in
/-- In the improved edge and high-degree ranges, the sparse nine-set exists. -/
theorem sparse_nine_of_at_most_forty_five_edges_or_nine_six_degree (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (hcase : G.edgeSet.ncard ≤ 45 ∨ (sixDegreeVertices G).card ≤ 9) :
    ∃ S : Set V, S.ncard = 9 ∧ (G.induce S).edgeSet.ncard ≤ 6 := by
  apply sparse_nine_of_not_nineDense G
  intro hd
  rcases hcase with he | hh
  · have hlo := (edge_interval_forty_six_fifty_four G hfree hV hd).1
    omega
  · have hlo := six_degree_vertices_card_ge_ten G hfree hV hd
    omega

open Classical in
/-- A sparse nine-set exists for at most 47 edges, for at most nine
six-degree vertices, or when exactly ten such vertices coexist with fewer
than four degree-five vertices. -/
theorem sparse_nine_of_stronger_structural_case (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (hcase : G.edgeSet.ncard ≤ 47 ∨ (sixDegreeVertices G).card ≤ 9 ∨
      ((sixDegreeVertices G).card = 10 ∧
        ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card ≤ 3)) :
    ∃ S : Set V, S.ncard = 9 ∧ (G.induce S).edgeSet.ncard ≤ 6 := by
  apply sparse_nine_of_not_nineDense G
  intro hd
  rcases hcase with he | hh | ⟨hH, hF⟩
  · have hlo := (edge_interval_forty_eight_fifty_four G hfree hV hd).1
    omega
  · have hlo := six_degree_vertices_card_ge_ten G hfree hV hd
    omega
  · have hlo := four_five_vertices_of_ten_high G hfree hV hd hH
    omega

open Classical in
/-- The same strengthened structural case in the floor-half formulation. -/
theorem sparse_floor_half_of_stronger_structural_case (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (hcase : G.edgeSet.ncard ≤ 47 ∨ (sixDegreeVertices G).card ≤ 9 ∨
      ((sixDegreeVertices G).card = 10 ∧
        ((Finset.univ : Finset V).filter (fun x => G.degree x = 5)).card ≤ 3)) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hS, he⟩ := sparse_nine_of_stronger_structural_case G hfree hV hcase
  refine ⟨S, by simpa [hV] using hS, ?_⟩
  rw [hV]
  norm_num
  omega

end Erdos128Eighteen
