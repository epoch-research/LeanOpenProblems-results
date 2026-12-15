import Submission.BipartiteCut

/-!
# Degree and Codegree Moment Identities for Triangle-Free Graphs

This module establishes the fundamental degree and codegree double-counting identities
for triangle-free simple graphs, together with the global consequences of:
1. The Empty/Greedy Cut Bound (`2 * monoEdges G L ≤ m`), settling `m ≤ 2 * n^2`.
2. The 1-Vertex Neighborhood Cut Bound (`monoEdges G (N(v)) + ∑ u ∈ N(v), d(u) = m`),
   settling `4 * m ≤ 5 * n^2` and `m ≥ 5 * n^2` unconditionally.
3. The Opposite-Neighborhood 4-Cycle Identity:
   `∑ w ∈ N(u), cutPairs G (N(u)) (N(w)) = ∑ y : V, codegree G u y ^ 2`,
   yielding `4 * m * monoEdges G L + ∑ u, ∑ y, codegree G u y ^ 2 ≤ 2 * m ^ 2`.
-/

open SimpleGraph Finset BigOperators

namespace Erdos23

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The codegree `|N_G(u) ∩ N_G(v)|` of two vertices `u, v` in `G`. -/
def codegree (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (G.neighborFinset u ∩ G.neighborFinset v).card

lemma codegree_comm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    codegree G u v = codegree G v u := by
  unfold codegree
  rw [inter_comm]

lemma codegree_self (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    codegree G u u = G.degree u := by
  unfold codegree
  rw [inter_self, card_neighborFinset_eq_degree]

lemma disjoint_neighborFinset_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {u v : V} (hadj : G.Adj u v) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact isIndepFinset_neighborFinset_of_cliqueFree_three G hcf u
    v ((G.mem_neighborFinset u v).mpr hadj) w hwu ((G.mem_neighborFinset v w).mp hwv)

lemma codegree_eq_zero_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {u v : V} (hadj : G.Adj u v) :
    codegree G u v = 0 := by
  unfold codegree
  rw [disjoint_iff_inter_eq_empty.mp (disjoint_neighborFinset_of_adj G hcf hadj), card_empty]

lemma degree_add_degree_le_card_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {u v : V} (hadj : G.Adj u v) :
    G.degree u + G.degree v ≤ Fintype.card V := by
  have hu := (card_neighborFinset_eq_degree G u).symm
  have hv := (card_neighborFinset_eq_degree G v).symm
  rw [hu, hv, ← card_union_of_disjoint (disjoint_neighborFinset_of_adj G hcf hadj)]
  exact card_le_univ _

lemma cutPairs_univ_right (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutPairs G A univ = ∑ u ∈ A, G.degree u := by
  unfold cutPairs
  refine sum_congr rfl fun u _ => ?_
  rw [inter_univ, card_neighborFinset_eq_degree]

lemma sum_codegree_eq_sum_degree_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ y : V, codegree G u y = ∑ w ∈ G.neighborFinset u, G.degree w := by
  rw [← cutPairs_univ_right G (G.neighborFinset u), cutPairs_comm, cutPairs]
  refine sum_congr rfl fun y _ => ?_
  unfold codegree
  rw [inter_comm]

omit [DecidableEq V] in
lemma sum_sum_degree_neighborFinset_eq_sum_degree_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ v : V, G.degree v ^ 2 := by
  have h1 : ∑ v : V, ∑ u ∈ G.neighborFinset v, G.degree u =
      ∑ v : V, ∑ u : V, if G.Adj v u then G.degree u else 0 := by
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter]
    congr 1
    ext u
    simp [mem_neighborFinset]
  rw [h1, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have h2 : (∑ v : V, if G.Adj v u then G.degree u else 0) =
      (∑ v : V, if G.Adj u v then 1 else 0) * G.degree u := by
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  rw [h2, sum_boole, Nat.cast_id]
  have hcard : (univ.filter (fun v => G.Adj u v)).card = G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [mem_neighborFinset]
  rw [hcard, sq]

/-- **4-Cycle Double-Counting Identity**:
For every vertex `u : V`, the sum of `cutPairs G (N(u)) (N(w))` over `w ∈ N(u)` equals
the second codegree moment `∑ y : V, (codegree G u y) ^ 2`. -/
theorem sum_cutPairs_neighborFinset_eq_sum_codegree_sq
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ w ∈ G.neighborFinset u, cutPairs G (G.neighborFinset u) (G.neighborFinset w) =
      ∑ y : V, codegree G u y ^ 2 := by
  have hL : ∀ w : V, cutPairs G (G.neighborFinset u) (G.neighborFinset w) =
      ∑ y : V, if w ∈ G.neighborFinset y then codegree G u y else 0 := by
    intro w
    rw [cutPairs_comm]
    unfold cutPairs codegree
    rw [← sum_filter]
    have h_eq : univ.filter (fun y => w ∈ G.neighborFinset y) = G.neighborFinset w := by
      ext y
      simp [mem_neighborFinset, G.adj_comm]
    rw [h_eq]
    refine sum_congr rfl fun y _ => ?_
    rw [inter_comm]
  simp_rw [hL]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter]
  have h_inter : (G.neighborFinset u).filter (fun w => w ∈ G.neighborFinset y) =
      G.neighborFinset u ∩ G.neighborFinset y := by
    ext w
    simp
  rw [h_inter, sum_const, smul_eq_mul, sq]
  rfl

/-- **Global MaxCut / Empty Independent Set Bound**:
In any simple graph `G`, there exists a cut `L : Finset V` with `2 * monoEdges G L ≤ m`. -/
theorem exists_cut_two_mul_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ L : Finset V, 2 * monoEdges G L ≤ G.edgeFinset.card := by
  have hA : IsIndepFinset G ∅ := fun _ hu => (notMem_empty _ hu).elim
  rcases exists_cut_le_of_disjoint_indep G (disjoint_empty_left ∅) hA hA with ⟨L, hL⟩
  rw [cutPairs_empty_left, add_zero] at hL
  exact ⟨L, hL⟩

/-- **Discrete Cauchy-Schwarz Inequality on `Finset`**:
`(∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (f i : ℝ))
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  exact_mod_cast h

/-- **1-Vertex Neighborhood Average Bound**:
In any triangle-free graph `G` on a nonempty vertex type `V`, there exists a vertex `v : V`
such that `|V| ^ 2 * monoEdges G (G.neighborFinset v) + 4 * m ^ 2 ≤ |V| ^ 2 * m`. -/
theorem exists_neighborFinset_cut_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] (hcf : G.CliqueFree 3) :
    ∃ v : V,
      Fintype.card V ^ 2 * monoEdges G (G.neighborFinset v) + 4 * G.edgeFinset.card ^ 2 ≤
        Fintype.card V ^ 2 * G.edgeFinset.card := by
  have hcs := sq_sum_le_card_mul_sum_sq (univ : Finset V) (fun v => G.degree v)
  rw [card_univ, G.sum_degrees_eq_twice_card_edges,
      ← sum_sum_degree_neighborFinset_eq_sum_degree_sq] at hcs
  by_contra! h_all
  have h_each : ∀ v : V,
      Fintype.card V ^ 2 * (∑ u ∈ G.neighborFinset v, G.degree u) <
        4 * G.edgeFinset.card ^ 2 := by
    intro v
    have h1 := monoEdges_neighborFinset G hcf v
    have h2 := h_all v
    nlinarith
  have h_sum := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset V).Nonempty)
    (fun v _ => h_each v)
  rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at h_sum
  nlinarith

/-- **Opposite-Neighborhood Average Cut Bound**:
In any triangle-free graph `G`, either `G.edgeFinset.card = 0` or there exists a cut `L : Finset V`
such that `4 * m * monoEdges G L + ∑ u : V, ∑ y : V, codegree G u y ^ 2 ≤ 2 * m ^ 2`. -/
theorem exists_cut_opposite_codegree_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) :
    ∃ L : Finset V,
      4 * G.edgeFinset.card * monoEdges G L +
        ∑ u : V, ∑ y : V, codegree G u y ^ 2 ≤ 2 * G.edgeFinset.card ^ 2 := by
  by_cases hm : G.edgeFinset.card = 0
  · refine ⟨∅, ?_⟩
    have hdeg0 : ∀ u : V, G.degree u = 0 := by
      intro u
      have hsum := G.sum_degrees_eq_twice_card_edges
      rw [hm, mul_zero, sum_eq_zero_iff] at hsum
      exact hsum u (mem_univ u)
    have hcod0 : ∑ u : V, ∑ y : V, codegree G u y ^ 2 = 0 := by
      apply sum_eq_zero; intro u _
      apply sum_eq_zero; intro y _
      have hle : codegree G u y ≤ G.degree u := by
        unfold codegree
        rw [← card_neighborFinset_eq_degree]
        exact card_le_card inter_subset_left
      rw [hdeg0 u] at hle
      have h0 : codegree G u y = 0 := Nat.eq_zero_of_le_zero hle
      simp [h0]
    simp [hm, hcod0]
  · -- Choose an edge (u, w) maximizing `cutPairs G (N(u)) (N(w))`
    by_contra! h_all
    have h_edge : ∀ u : V, ∀ w ∈ G.neighborFinset u,
        2 * G.edgeFinset.card * cutPairs G (G.neighborFinset u) (G.neighborFinset w) <
          ∑ x : V, ∑ y : V, codegree G x y ^ 2 := by
      intro u w hw
      have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      have hdisj := disjoint_neighborFinset_of_adj G hcf hadj
      have hA := isIndepFinset_neighborFinset_of_cliqueFree_three G hcf u
      have hB := isIndepFinset_neighborFinset_of_cliqueFree_three G hcf w
      rcases exists_cut_le_of_disjoint_indep G hdisj hA hB with ⟨L, hL⟩
      have hL2 := h_all L
      nlinarith
    have h_sum_u : ∀ u : V,
        2 * G.edgeFinset.card *
          (∑ w ∈ G.neighborFinset u, cutPairs G (G.neighborFinset u) (G.neighborFinset w)) ≤
          G.degree u * (∑ x : V, ∑ y : V, codegree G x y ^ 2) := by
      intro u
      rw [mul_sum]
      have hle := sum_le_sum (fun w hw => le_of_lt (h_edge u w hw))
      rw [sum_const, card_neighborFinset_eq_degree, smul_eq_mul] at hle
      exact hle
    obtain ⟨u₀, w₀, hadj₀⟩ : ∃ u w : V, G.Adj u w := by
      by_contra! hno
      apply hm
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b => exact hno a b he
    have hw₀ : w₀ ∈ G.neighborFinset u₀ := (G.mem_neighborFinset u₀ w₀).mpr hadj₀
    have h_strict_u₀ :
        2 * G.edgeFinset.card *
          (∑ w ∈ G.neighborFinset u₀, cutPairs G (G.neighborFinset u₀) (G.neighborFinset w)) <
          G.degree u₀ * (∑ x : V, ∑ y : V, codegree G x y ^ 2) := by
      rw [mul_sum]
      have hlt := sum_lt_sum_of_nonempty ⟨w₀, hw₀⟩ (fun w hw => h_edge u₀ w hw)
      rw [sum_const, card_neighborFinset_eq_degree, smul_eq_mul] at hlt
      exact hlt
    have h_tot_lt :
        ∑ u : V, 2 * G.edgeFinset.card *
          (∑ w ∈ G.neighborFinset u, cutPairs G (G.neighborFinset u) (G.neighborFinset w)) <
          ∑ u : V, G.degree u * (∑ x : V, ∑ y : V, codegree G x y ^ 2) :=
      sum_lt_sum (fun u _ => h_sum_u u) ⟨u₀, mem_univ u₀, h_strict_u₀⟩
    rw [← mul_sum, ← sum_mul, G.sum_degrees_eq_twice_card_edges] at h_tot_lt
    simp_rw [sum_cutPairs_neighborFinset_eq_sum_codegree_sq] at h_tot_lt
    exact (lt_irrefl _ h_tot_lt).elim

/-- If `G.edgeFinset.card ≤ 2 * n ^ 2`, there exists a cut `L` with `monoEdges G L ≤ n ^ 2`. -/
theorem exists_cut_le_sq_of_le_two_mul_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hm : G.edgeFinset.card ≤ 2 * n ^ 2) :
    ∃ L : Finset V, monoEdges G L ≤ n ^ 2 := by
  rcases exists_cut_two_mul_le_card_edgeFinset G with ⟨L, hL⟩
  refine ⟨L, by omega⟩

/-- If `Fintype.card V = 5 * n` and either `4 * m ≤ 5 * n ^ 2` or `5 * n ^ 2 ≤ m`,
then in any triangle-free graph `G` there exists a cut `L` with `monoEdges G L ≤ n ^ 2`. -/
theorem exists_cut_le_sq_of_outer_regimes (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = 5 * n) (hcf : G.CliqueFree 3)
    (h_outer : 4 * G.edgeFinset.card ≤ 5 * n ^ 2 ∨ 5 * n ^ 2 ≤ G.edgeFinset.card) :
    ∃ L : Finset V, monoEdges G L ≤ n ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨∅, ?_⟩
    have hempty : G.edgeFinset = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u _ =>
        have h0 : Fintype.card V = 0 := by omega
        exact (Fintype.card_pos_iff.mpr ⟨u⟩).ne' h0
    unfold monoEdges
    simp [hempty]
  · have hV_pos : 0 < Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp hV_pos
    rcases exists_neighborFinset_cut_bound G hcf with ⟨v, hv⟩
    rw [hcard] at hv
    refine ⟨G.neighborFinset v, ?_⟩
    rcases h_outer with hle | hge
    · nlinarith
    · nlinarith

/-- The 3-way common neighborhood size `b_v(x, z) = |N_G(v) ∩ N_G(x) ∩ N_G(z)|`. -/
def commonNeighbors3 (G : SimpleGraph V) [DecidableRel G.Adj] (v x z : V) : ℕ :=
  (G.neighborFinset v ∩ (G.neighborFinset x ∩ G.neighborFinset z)).card

lemma commonNeighbors3_self_right (G : SimpleGraph V) [DecidableRel G.Adj] (v x : V) :
    commonNeighbors3 G v x x = codegree G v x := by
  unfold commonNeighbors3 codegree
  rw [inter_self]

/-- **1-Pair Inclusion-Exclusion Bound**:
For any `v, x, z : V`, `codegree G v x + codegree G v z ≤ G.degree v + commonNeighbors3 G v x z`. -/
lemma codegree_add_codegree_le_degree_add_commonNeighbors3
    (G : SimpleGraph V) [DecidableRel G.Adj] (v x z : V) :
    codegree G v x + codegree G v z ≤ G.degree v + commonNeighbors3 G v x z := by
  let Ux := G.neighborFinset v ∩ G.neighborFinset x
  let Uz := G.neighborFinset v ∩ G.neighborFinset z
  have h_ie := card_union_add_card_inter Ux Uz
  have h_inter : Ux ∩ Uz = G.neighborFinset v ∩ (G.neighborFinset x ∩ G.neighborFinset z) := by
    ext u; simp [Ux, Uz, and_left_comm]
  have h_sub : Ux ∪ Uz ⊆ G.neighborFinset v :=
    union_subset inter_subset_left inter_subset_left
  have h_le : (Ux ∪ Uz).card ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card h_sub
  change Ux.card + Uz.card ≤ G.degree v + (G.neighborFinset v ∩ (G.neighborFinset x ∩ G.neighborFinset z)).card
  rw [← h_inter]
  omega

/-- **2-Path Codegree Lower Bound Lemma**:
In a triangle-free graph `G`, if `w` is adjacent to both `x` and `z`, then for any `v : V`,
`codegree G v x + codegree G v z + codegree G v w ≤ G.degree v + commonNeighbors3 G v x z`. -/
theorem codegree_two_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v w x z : V) (hwx : G.Adj w x) (hwz : G.Adj w z) :
    codegree G v x + codegree G v z + codegree G v w ≤
      G.degree v + commonNeighbors3 G v x z := by
  let Ux := G.neighborFinset v ∩ G.neighborFinset x
  let Uz := G.neighborFinset v ∩ G.neighborFinset z
  let Uw := G.neighborFinset v ∩ G.neighborFinset w
  have h_ie := card_union_add_card_inter Ux Uz
  have h_inter : Ux ∩ Uz = G.neighborFinset v ∩ (G.neighborFinset x ∩ G.neighborFinset z) := by
    ext u; simp [Ux, Uz, and_left_comm]
  have h_disj_x : Disjoint Ux Uw := by
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    exact disjoint_neighborFinset_of_adj G hcf hwx.symm
  have h_disj_z : Disjoint Uz Uw := by
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    exact disjoint_neighborFinset_of_adj G hcf hwz.symm
  have h_disj : Disjoint (Ux ∪ Uz) Uw := disjoint_union_left.mpr ⟨h_disj_x, h_disj_z⟩
  have h_sub : (Ux ∪ Uz) ∪ Uw ⊆ G.neighborFinset v :=
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have h_le : (Ux ∪ Uz).card + Uw.card ≤ G.degree v := by
    rw [← card_union_of_disjoint h_disj, ← card_neighborFinset_eq_degree]
    exact card_le_card h_sub
  change Ux.card + Uz.card + Uw.card ≤ G.degree v + (G.neighborFinset v ∩ (G.neighborFinset x ∩ G.neighborFinset z)).card
  rw [← h_inter]
  omega

/-- **Universal Quadruple Codegree Inequality**:
In a triangle-free graph `G`, if `x₁, x₂` are both adjacent to `z₁, z₂`, then for any `v : V`,
`codegree G v x₁ + codegree G v x₂ + codegree G v z₁ + codegree G v z₂ ≤
  G.degree v + commonNeighbors3 G v x₁ x₂ + commonNeighbors3 G v z₁ z₂`. -/
theorem quadruple_codegree_ineq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v x₁ x₂ z₁ z₂ : V)
    (h11 : G.Adj x₁ z₁) (h12 : G.Adj x₁ z₂) (h21 : G.Adj x₂ z₁) (h22 : G.Adj x₂ z₂) :
    codegree G v x₁ + codegree G v x₂ + codegree G v z₁ + codegree G v z₂ ≤
      G.degree v + commonNeighbors3 G v x₁ x₂ + commonNeighbors3 G v z₁ z₂ := by
  let Ux₁ := G.neighborFinset v ∩ G.neighborFinset x₁
  let Ux₂ := G.neighborFinset v ∩ G.neighborFinset x₂
  let Uz₁ := G.neighborFinset v ∩ G.neighborFinset z₁
  let Uz₂ := G.neighborFinset v ∩ G.neighborFinset z₂
  have h_ie_x := card_union_add_card_inter Ux₁ Ux₂
  have h_ie_z := card_union_add_card_inter Uz₁ Uz₂
  have h_inter_x : Ux₁ ∩ Ux₂ = G.neighborFinset v ∩ (G.neighborFinset x₁ ∩ G.neighborFinset x₂) := by
    ext u; simp [Ux₁, Ux₂, and_left_comm]
  have h_inter_z : Uz₁ ∩ Uz₂ = G.neighborFinset v ∩ (G.neighborFinset z₁ ∩ G.neighborFinset z₂) := by
    ext u; simp [Uz₁, Uz₂, and_left_comm]
  have hd11 : Disjoint Ux₁ Uz₁ := Disjoint.mono inter_subset_right inter_subset_right (disjoint_neighborFinset_of_adj G hcf h11)
  have hd12 : Disjoint Ux₁ Uz₂ := Disjoint.mono inter_subset_right inter_subset_right (disjoint_neighborFinset_of_adj G hcf h12)
  have hd21 : Disjoint Ux₂ Uz₁ := Disjoint.mono inter_subset_right inter_subset_right (disjoint_neighborFinset_of_adj G hcf h21)
  have hd22 : Disjoint Ux₂ Uz₂ := Disjoint.mono inter_subset_right inter_subset_right (disjoint_neighborFinset_of_adj G hcf h22)
  have h_disj : Disjoint (Ux₁ ∪ Ux₂) (Uz₁ ∪ Uz₂) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd11, hd12⟩, disjoint_union_right.mpr ⟨hd21, hd22⟩⟩
  have h_sub : (Ux₁ ∪ Ux₂) ∪ (Uz₁ ∪ Uz₂) ⊆ G.neighborFinset v :=
    union_subset (union_subset inter_subset_left inter_subset_left)
      (union_subset inter_subset_left inter_subset_left)
  have h_le : (Ux₁ ∪ Ux₂).card + (Uz₁ ∪ Uz₂).card ≤ G.degree v := by
    rw [← card_union_of_disjoint h_disj, ← card_neighborFinset_eq_degree]
    exact card_le_card h_sub
  change Ux₁.card + Ux₂.card + Uz₁.card + Uz₂.card ≤
    G.degree v + (G.neighborFinset v ∩ (G.neighborFinset x₁ ∩ G.neighborFinset x₂)).card +
      (G.neighborFinset v ∩ (G.neighborFinset z₁ ∩ G.neighborFinset z₂)).card
  rw [← h_inter_x, ← h_inter_z]
  omega

lemma codegree_eq_sum_indicator (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    codegree G u₁ u₂ =
      ∑ x : V, if u₁ ∈ G.neighborFinset x ∧ u₂ ∈ G.neighborFinset x then 1 else 0 := by
  unfold codegree
  rw [sum_boole, Nat.cast_id]
  congr 1; ext x
  simp [mem_neighborFinset, adj_comm]

/-- **Global Third-Moment Double-Counting Identity (Per-Vertex)**:
For every vertex `v : V`, `∑ x : V, ∑ z : V, (commonNeighbors3 G v x z) ^ 2` equals
`∑ u₁ ∈ G.neighborFinset v, ∑ u₂ ∈ G.neighborFinset v, (codegree G u₁ u₂) ^ 2`. -/
theorem sum_commonNeighbors3_sq_eq_sum_codegree_sq_neighborFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ x : V, ∑ z : V, commonNeighbors3 G v x z ^ 2 =
      ∑ u₁ ∈ G.neighborFinset v, ∑ u₂ ∈ G.neighborFinset v, codegree G u₁ u₂ ^ 2 := by
  let I (x u₁ u₂ : V) : ℕ := if u₁ ∈ G.neighborFinset x ∧ u₂ ∈ G.neighborFinset x then 1 else 0
  have h_lhs : ∀ x z : V, commonNeighbors3 G v x z ^ 2 =
      ∑ u₁ ∈ G.neighborFinset v, ∑ u₂ ∈ G.neighborFinset v, I x u₁ u₂ * I z u₁ u₂ := by
    intro x z
    unfold commonNeighbors3
    have h_card : (G.neighborFinset v ∩ (G.neighborFinset x ∩ G.neighborFinset z)).card =
        ∑ u ∈ G.neighborFinset v, if u ∈ G.neighborFinset x ∧ u ∈ G.neighborFinset z then 1 else 0 := by
      rw [sum_boole, Nat.cast_id]
      congr 1; ext u; simp
    rw [h_card, sq, sum_mul]
    refine sum_congr rfl fun u₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u₂ _ => ?_
    dsimp [I]
    by_cases hx1 : u₁ ∈ G.neighborFinset x <;>
    by_cases hz1 : u₁ ∈ G.neighborFinset z <;>
    by_cases hx2 : u₂ ∈ G.neighborFinset x <;>
    by_cases hz2 : u₂ ∈ G.neighborFinset z <;>
    simp [hx1, hz1, hx2, hz2]
  have h_z : ∀ x : V, ∑ z : V, commonNeighbors3 G v x z ^ 2 =
      ∑ u₁ ∈ G.neighborFinset v, ∑ u₂ ∈ G.neighborFinset v, I x u₁ u₂ * codegree G u₁ u₂ := by
    intro x
    simp_rw [h_lhs x]
    rw [sum_comm]
    refine sum_congr rfl fun u₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u₂ _ => ?_
    rw [← mul_sum, ← codegree_eq_sum_indicator]
  simp_rw [h_z]
  rw [sum_comm]
  refine sum_congr rfl fun u₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u₂ _ => ?_
  rw [← sum_mul, ← codegree_eq_sum_indicator, ← sq]

/-- **Global Third-Moment Double-Counting Identity**:
Summing `(commonNeighbors3 G v x z) ^ 2` over all `v, x, z : V` equals the sum of cubes
of all pairwise codegrees `∑ u₁ : V, ∑ u₂ : V, (codegree G u₁ u₂) ^ 3`. -/
theorem sum_sum_commonNeighbors3_sq_eq_sum_codegree_cube
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, ∑ x : V, ∑ z : V, commonNeighbors3 G v x z ^ 2 =
      ∑ u₁ : V, ∑ u₂ : V, codegree G u₁ u₂ ^ 3 := by
  simp_rw [sum_commonNeighbors3_sq_eq_sum_codegree_sq_neighborFinset]
  let I (v u₁ u₂ : V) : ℕ := if u₁ ∈ G.neighborFinset v ∧ u₂ ∈ G.neighborFinset v then 1 else 0
  have h_v : ∀ v : V,
      ∑ u₁ ∈ G.neighborFinset v, ∑ u₂ ∈ G.neighborFinset v, codegree G u₁ u₂ ^ 2 =
        ∑ u₁ : V, ∑ u₂ : V, I v u₁ u₂ * codegree G u₁ u₂ ^ 2 := by
    intro v
    have h_ite : ∀ (s : Finset V) (f : V → ℕ), ∑ x ∈ s, f x = ∑ x : V, if x ∈ s then f x else 0 := by
      intro s f
      rw [← sum_filter]
      congr 1; ext x; simp
    rw [h_ite (G.neighborFinset v)]
    refine sum_congr rfl fun u₁ _ => ?_
    rw [h_ite (G.neighborFinset v)]
    by_cases hu1 : u₁ ∈ G.neighborFinset v
    · simp only [hu1, ↓reduceIte]
      refine sum_congr rfl fun u₂ _ => ?_
      dsimp [I]
      by_cases hu2 : u₂ ∈ G.neighborFinset v <;> simp [hu1, hu2]
    · simp only [hu1, ↓reduceIte]
      symm
      refine sum_eq_zero fun u₂ _ => ?_
      dsimp [I]
      simp [hu1]
  simp_rw [h_v]
  rw [sum_comm]
  refine sum_congr rfl fun u₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u₂ _ => ?_
  rw [← sum_mul, ← codegree_eq_sum_indicator]
  ring

/-- The number of common neighbors of `x` and `z` inside a subset `S : Finset V`:
`b_S(x, z) = |S ∩ N_G(x) ∩ N_G(z)|`. -/
def commonNeighborsIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x z : V) : ℕ :=
  (S ∩ (G.neighborFinset x ∩ G.neighborFinset z)).card

lemma commonNeighborsIn_eq_sum_indicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x z : V) :
    commonNeighborsIn G S x z =
      ∑ u ∈ S, if x ∈ G.neighborFinset u ∧ z ∈ G.neighborFinset u then 1 else 0 := by
  unfold commonNeighborsIn
  rw [sum_boole, Nat.cast_id]
  congr 1; ext u
  simp [mem_neighborFinset, adj_comm]

/-- **Bipartite 4-Cycle Switching Identity (`sum_commonNeighborsIn_mul_comm`)**:
For any four subsets `A, B, S₁, S₂ : Finset V`,
`∑ z₁ ∈ S₁, ∑ z₂ ∈ S₂, b_A(z₁, z₂) * b_B(z₁, z₂) = ∑ x₁ ∈ A, ∑ x₂ ∈ B, b_{S₁}(x₁, x₂) * b_{S₂}(x₁, x₂)`. -/
theorem sum_commonNeighborsIn_mul_comm
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B S₁ S₂ : Finset V) :
    ∑ z₁ ∈ S₁, ∑ z₂ ∈ S₂, commonNeighborsIn G A z₁ z₂ * commonNeighborsIn G B z₁ z₂ =
      ∑ x₁ ∈ A, ∑ x₂ ∈ B, commonNeighborsIn G S₁ x₁ x₂ * commonNeighborsIn G S₂ x₁ x₂ := by
  let I (u z₁ z₂ : V) : ℕ := if z₁ ∈ G.neighborFinset u ∧ z₂ ∈ G.neighborFinset u then 1 else 0
  have h_prod : ∀ z₁ z₂ : V,
      commonNeighborsIn G A z₁ z₂ * commonNeighborsIn G B z₁ z₂ =
        ∑ x₁ ∈ A, ∑ x₂ ∈ B, I z₁ x₁ x₂ * I z₂ x₁ x₂ := by
    intro z₁ z₂
    rw [commonNeighborsIn_eq_sum_indicator G A z₁ z₂, commonNeighborsIn_eq_sum_indicator G B z₁ z₂, sum_mul]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x₂ _ => ?_
    dsimp [I]
    by_cases h11 : z₁ ∈ G.neighborFinset x₁ <;>
    by_cases h12 : z₂ ∈ G.neighborFinset x₁ <;>
    by_cases h21 : z₁ ∈ G.neighborFinset x₂ <;>
    by_cases h22 : z₂ ∈ G.neighborFinset x₂ <;>
    simp [mem_neighborFinset, adj_comm] at h11 h12 h21 h22 ⊢ <;>
    simp [h11, h12, h21, h22]
  have h_z2 : ∀ z₁ : V,
      ∑ z₂ ∈ S₂, commonNeighborsIn G A z₁ z₂ * commonNeighborsIn G B z₁ z₂ =
        ∑ x₁ ∈ A, ∑ x₂ ∈ B, I z₁ x₁ x₂ * commonNeighborsIn G S₂ x₁ x₂ := by
    intro z₁
    simp_rw [h_prod z₁]
    rw [sum_comm]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x₂ _ => ?_
    rw [← mul_sum, ← commonNeighborsIn_eq_sum_indicator]
  simp_rw [h_z2]
  rw [sum_comm]
  refine sum_congr rfl fun x₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x₂ _ => ?_
  rw [← sum_mul, ← commonNeighborsIn_eq_sum_indicator]

/-- **Diagonal Bipartite Wedge Identity**:
For any three subsets `A, B, S : Finset V`,
`∑ z ∈ S, b_A(z, z) * b_B(z, z) = ∑ x₁ ∈ A, ∑ x₂ ∈ B, b_S(x₁, x₂)`. -/
theorem sum_diag_commonNeighborsIn_mul_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) :
    ∑ z ∈ S, commonNeighborsIn G A z z * commonNeighborsIn G B z z =
      ∑ x₁ ∈ A, ∑ x₂ ∈ B, commonNeighborsIn G S x₁ x₂ := by
  let I (z x₁ x₂ : V) : ℕ := if x₁ ∈ G.neighborFinset z ∧ x₂ ∈ G.neighborFinset z then 1 else 0
  have h_prod : ∀ z : V,
      commonNeighborsIn G A z z * commonNeighborsIn G B z z =
        ∑ x₁ ∈ A, ∑ x₂ ∈ B, I z x₁ x₂ := by
    intro z
    rw [commonNeighborsIn_eq_sum_indicator G A z z, commonNeighborsIn_eq_sum_indicator G B z z, sum_mul]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x₂ _ => ?_
    dsimp [I]
    by_cases h1 : z ∈ G.neighborFinset x₁ <;>
    by_cases h2 : z ∈ G.neighborFinset x₂ <;>
    simp [mem_neighborFinset, adj_comm] at h1 h2 ⊢ <;>
    simp [h1, h2]
  simp_rw [h_prod]
  rw [sum_comm]
  refine sum_congr rfl fun x₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x₂ _ => ?_
  rw [← commonNeighborsIn_eq_sum_indicator]

/-- **Off-Diagonal 4-Cycle Switching Identity (`sum_erase_commonNeighborsIn_mul_eq`)**:
For any three subsets `A, B, S : Finset V`,
`∑ z₁ ∈ S, ∑ z₂ ∈ S.erase z₁, b_A(z₁, z₂) * b_B(z₁, z₂) =
  ∑ x₁ ∈ A, ∑ x₂ ∈ B, b_S(x₁, x₂) * (b_S(x₁, x₂) - 1)`. -/
theorem sum_erase_commonNeighborsIn_mul_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) :
    ∑ z₁ ∈ S, ∑ z₂ ∈ S.erase z₁, commonNeighborsIn G A z₁ z₂ * commonNeighborsIn G B z₁ z₂ =
      ∑ x₁ ∈ A, ∑ x₂ ∈ B, commonNeighborsIn G S x₁ x₂ * (commonNeighborsIn G S x₁ x₂ - 1) := by
  have h_split :
      (∑ z₁ ∈ S, ∑ z₂ ∈ S.erase z₁, commonNeighborsIn G A z₁ z₂ * commonNeighborsIn G B z₁ z₂) +
      (∑ z ∈ S, commonNeighborsIn G A z z * commonNeighborsIn G B z z) =
      ∑ z₁ ∈ S, ∑ z₂ ∈ S, commonNeighborsIn G A z₁ z₂ * commonNeighborsIn G B z₁ z₂ := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z₁ hz₁ => ?_
    exact sum_erase_add S (fun z₂ => commonNeighborsIn G A z₁ z₂ * commonNeighborsIn G B z₁ z₂) hz₁
  have h_rhs :
      (∑ x₁ ∈ A, ∑ x₂ ∈ B, commonNeighborsIn G S x₁ x₂ * (commonNeighborsIn G S x₁ x₂ - 1)) +
      (∑ x₁ ∈ A, ∑ x₂ ∈ B, commonNeighborsIn G S x₁ x₂) =
      ∑ x₁ ∈ A, ∑ x₂ ∈ B, commonNeighborsIn G S x₁ x₂ * commonNeighborsIn G S x₁ x₂ := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x₂ _ => ?_
    set k := commonNeighborsIn G S x₁ x₂
    cases k with
    | zero => rfl
    | succ n => simp [Nat.succ_mul, Nat.mul_succ]
  refine Nat.add_right_cancel (m := ∑ z ∈ S, commonNeighborsIn G A z z * commonNeighborsIn G B z z) ?_
  rw [h_split, sum_commonNeighborsIn_mul_comm G A B S S, sum_diag_commonNeighborsIn_mul_eq G A B S, h_rhs]

/-- **First-Moment Off-Diagonal Wedge Identity (`sum_erase_commonNeighborsIn_eq`)**:
For any two subsets `H, S : Finset V`,
`∑ z₁ ∈ S, ∑ z₂ ∈ S.erase z₁, b_H(z₁, z₂) = ∑ x ∈ H, b_S(x, x) * (b_S(x, x) - 1)`. -/
theorem sum_erase_commonNeighborsIn_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (H S : Finset V) :
    ∑ z₁ ∈ S, ∑ z₂ ∈ S.erase z₁, commonNeighborsIn G H z₁ z₂ =
      ∑ x ∈ H, commonNeighborsIn G S x x * (commonNeighborsIn G S x x - 1) := by
  have h_pt : ∀ z₁ z₂ : V,
      commonNeighborsIn G H z₁ z₂ =
        ∑ x ∈ H, commonNeighborsIn G {x} z₁ z₂ * commonNeighborsIn G {x} z₁ z₂ := by
    intro z₁ z₂
    rw [commonNeighborsIn_eq_sum_indicator G H z₁ z₂]
    refine sum_congr rfl fun x _ => ?_
    rw [commonNeighborsIn_eq_sum_indicator G {x} z₁ z₂, sum_singleton]
    by_cases h : z₁ ∈ G.neighborFinset x ∧ z₂ ∈ G.neighborFinset x <;> simp [h]
  have h_z2 : ∀ z₁ : V,
      ∑ z₂ ∈ S.erase z₁, commonNeighborsIn G H z₁ z₂ =
        ∑ x ∈ H, ∑ z₂ ∈ S.erase z₁, commonNeighborsIn G {x} z₁ z₂ * commonNeighborsIn G {x} z₁ z₂ := by
    intro z₁
    simp_rw [h_pt z₁]
    rw [sum_comm]
  simp_rw [h_z2]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simpa using sum_erase_commonNeighborsIn_mul_eq G {x} {x} S

/-- **Symmetric Off-Diagonal 4-Cycle Switching Identity (`sum_erase_commonNeighborsIn_sq_eq`)**:
For any two subsets `H, S : Finset V`,
`∑ z₁ ∈ S, ∑ z₂ ∈ S.erase z₁, (b_H(z₁, z₂)) ^ 2 =
  (∑ z₁ ∈ S, ∑ z₂ ∈ S.erase z₁, b_H(z₁, z₂)) +
  ∑ x₁ ∈ H, ∑ x₂ ∈ H.erase x₁, b_S(x₁, x₂) * (b_S(x₁, x₂) - 1)`. -/
theorem sum_erase_commonNeighborsIn_sq_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (H S : Finset V) :
    ∑ z₁ ∈ S, ∑ z₂ ∈ S.erase z₁, commonNeighborsIn G H z₁ z₂ ^ 2 =
      (∑ z₁ ∈ S, ∑ z₂ ∈ S.erase z₁, commonNeighborsIn G H z₁ z₂) +
      ∑ x₁ ∈ H, ∑ x₂ ∈ H.erase x₁, commonNeighborsIn G S x₁ x₂ * (commonNeighborsIn G S x₁ x₂ - 1) := by
  simp_rw [sq]
  rw [sum_erase_commonNeighborsIn_mul_eq G H H S, sum_erase_commonNeighborsIn_eq G H S, ← sum_add_distrib]
  refine sum_congr rfl fun x₁ hx₁ => ?_
  exact (add_sum_erase H (fun x₂ => commonNeighborsIn G S x₁ x₂ * (commonNeighborsIn G S x₁ x₂ - 1)) hx₁).symm

/-- **Universal 2-Vertex `(1, 4)` Combined Cut Bound**:
In a triangle-free graph `G`, for ANY two vertices `u, v : V` (whether `u = v`, adjacent, or non-adjacent),
there exists a cut `L : Finset V` such that
`5 * monoEdges G L + ∑ w ∈ G.neighborFinset v ∪ G.neighborFinset u, G.degree w ≤ 3 * G.edgeFinset.card`. -/
theorem exists_cut_five_mul_le_neighborFinset_union
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (u v : V) :
    ∃ L : Finset V,
      5 * monoEdges G L + (∑ w ∈ G.neighborFinset v ∪ G.neighborFinset u, G.degree w) ≤
        3 * G.edgeFinset.card := by
  let A := G.neighborFinset v
  let B := G.neighborFinset u \ G.neighborFinset v
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hA : IsIndepFinset G A := isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v
  have hB : IsIndepFinset G B :=
    isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf u) sdiff_subset
  rcases exists_cut_five_mul_le_of_disjoint_indep G hdisj hA hB with ⟨L, hL⟩
  have h_sum : (∑ y ∈ A, G.degree y) + (∑ x ∈ B, G.degree x) =
      ∑ w ∈ G.neighborFinset v ∪ G.neighborFinset u, G.degree w := by
    rw [← sum_union hdisj]
    congr 1
    exact union_sdiff_self_eq_union
  refine ⟨L, ?_⟩
  omega

/-- **Universal 2-Vertex Refined Cut Bound (`L₁(u, v)`)**:
In a triangle-free graph `G`, for ANY two vertices `u, v : V`, there exists a cut `L : Finset V`
such that
`monoEdges G L + (∑ y ∈ G.neighborFinset v, G.degree y) +
  (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) =
  G.edgeFinset.card`. -/
theorem exists_cut_refined_one_neighborFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (u v : V) :
    ∃ L : Finset V,
      monoEdges G L + (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) =
        G.edgeFinset.card := by
  let A₀ := G.neighborFinset v
  let B₀ := G.neighborFinset u \ G.neighborFinset v
  have hdisj : Disjoint A₀ B₀ := disjoint_sdiff_self_right
  have hA₀ : IsIndepFinset G A₀ := isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v
  have hB₀ : IsIndepFinset G B₀ :=
    isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf u) sdiff_subset
  have h1 := monoEdges_refined_one G hdisj hA₀ hB₀
  dsimp only at h1
  let B₁ := B₀.filter (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)
  refine ⟨A₀ ∪ B₁, ?_⟩
  have h_cod : ∀ x : V, (G.neighborFinset x ∩ A₀).card = codegree G v x := by
    intro x
    unfold codegree A₀
    rw [inter_comm]
  simp_rw [← h_cod]
  exact h1

/-- **Universal 2-Vertex Double-Refined Cut Bound (`L₂(u, v)`)**:
In a triangle-free graph `G`, for ANY two vertices `u, v : V`, let
`B₁ = (G.neighborFinset u \ G.neighborFinset v).filter (fun x => 2 * codegree G v x ≤ G.degree x)`.
Then there exists a cut `L : Finset V` such that
`monoEdges G L + (∑ y ∈ G.neighborFinset v, G.degree y) +
  (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) +
  (∑ y ∈ G.neighborFinset v, (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) =
  G.edgeFinset.card`. -/
theorem exists_cut_refined_two_neighborFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (u v : V) :
    let B₁ := (G.neighborFinset u \ G.neighborFinset v).filter (fun x => 2 * codegree G v x ≤ G.degree x)
    ∃ L : Finset V,
      monoEdges G L + (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) +
        (∑ y ∈ G.neighborFinset v, (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) =
        G.edgeFinset.card := by
  intro B₁
  let A₀ := G.neighborFinset v
  let B₀ := G.neighborFinset u \ G.neighborFinset v
  have hdisj : Disjoint A₀ B₀ := disjoint_sdiff_self_right
  have hA₀ : IsIndepFinset G A₀ := isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v
  have hB₀ : IsIndepFinset G B₀ :=
    isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf u) sdiff_subset
  have h1 := monoEdges_refined_two G hdisj hA₀ hB₀
  dsimp only at h1
  have h_cod : ∀ x : V, (G.neighborFinset x ∩ A₀).card = codegree G v x := by
    intro x
    unfold codegree A₀
    rw [inter_comm]
  let B₁' := B₀.filter (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)
  let A₁ := A₀.filter (fun y => 2 * (G.neighborFinset y ∩ B₁').card ≤ G.degree y)
  have hB₁_eq : B₁' = B₁ := by
    dsimp [B₁', B₁, B₀]
    simp_rw [h_cod]
  refine ⟨A₁ ∪ B₁', ?_⟩
  rw [← hB₁_eq]
  simp_rw [← h_cod]
  exact h1

/-- **Combined Cut Certificate Theorem**:
In a triangle-free graph `G` on `5 * n` vertices, `∃ L : Finset V, monoEdges G L ≤ n ^ 2` holds
whenever ANY of the following holds:
1. `4 * m ≤ 5 * n ^ 2` or `5 * n ^ 2 ≤ m`,
2. `∃ v : V, m ≤ n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u` (`L₀(v)`),
3. `∃ u v : V, 3 * m ≤ 5 * n ^ 2 + ∑ w ∈ G.neighborFinset v ∪ G.neighborFinset u, G.degree w` (`L_{1,4}(u, v)`),
4. `∃ u v : V, m ≤ n ^ 2 + (∑ y ∈ G.neighborFinset v, G.degree y) + ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)` (`L₁(u, v)`),
5. `∃ u v : V`, the 2-step refined cut `L₂(u, v)` has `monoEdges ≤ n ^ 2`,
6. `2 * m ^ 2 ≤ 4 * m * n ^ 2 + ∑ u : V, ∑ y ∈ G.neighborFinset u, codegree G u y ^ 2` (when `m > 0`). -/
theorem exists_cut_le_sq_of_certificates (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = 5 * n) (hcf : G.CliqueFree 3)
    (h_cert :
      (4 * G.edgeFinset.card ≤ 5 * n ^ 2 ∨ 5 * n ^ 2 ≤ G.edgeFinset.card) ∨
      (∃ v : V, G.edgeFinset.card ≤ n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u) ∨
      (∃ u v : V, 3 * G.edgeFinset.card ≤ 5 * n ^ 2 + ∑ w ∈ G.neighborFinset v ∪ G.neighborFinset u, G.degree w) ∨
      (∃ u v : V, G.edgeFinset.card ≤ n ^ 2 + (∑ y ∈ G.neighborFinset v, G.degree y) +
        ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) ∨
      (∃ u v : V,
        let B₁ := (G.neighborFinset u \ G.neighborFinset v).filter (fun x => 2 * codegree G v x ≤ G.degree x)
        G.edgeFinset.card ≤ n ^ 2 + (∑ y ∈ G.neighborFinset v, G.degree y) +
          (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) +
          (∑ y ∈ G.neighborFinset v, (2 * (G.neighborFinset y ∩ B₁).card - G.degree y))) ∨
      (0 < G.edgeFinset.card ∧
        2 * G.edgeFinset.card ^ 2 ≤ 4 * G.edgeFinset.card * n ^ 2 +
          ∑ u : V, ∑ y : V, codegree G u y ^ 2) ∨
      (∃ A₀ B₀ : Finset V, Disjoint A₀ B₀ ∧ IsIndepFinset G A₀ ∧ IsIndepFinset G B₀ ∧
        let B₁ := B₀.filter (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)
        let A₁ := A₀.filter (fun y => 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y)
        (G.edgeFinset.card ≤ n ^ 2 + (∑ y ∈ A₀, G.degree y) +
          (∑ x ∈ B₀, (G.degree x - 2 * (G.neighborFinset x ∩ A₀).card)) +
          (∑ y ∈ A₀, (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) ∨
        3 * G.edgeFinset.card ≤ 5 * n ^ 2 +
          (∑ y ∈ A₁, G.degree y) + (∑ x ∈ B₁, G.degree x)))) :
    ∃ L : Finset V, monoEdges G L ≤ n ^ 2 := by
  rcases h_cert with h1 | ⟨v, h2⟩ | ⟨u, v, h3⟩ | ⟨u, v, h4⟩ | ⟨u, v, h5⟩ | ⟨hm, h6⟩ |
    ⟨A₀, B₀, hdisj, hA₀, hB₀, h7⟩
  · exact exists_cut_le_sq_of_outer_regimes G hcard hcf h1
  · refine ⟨G.neighborFinset v, ?_⟩
    have h := monoEdges_neighborFinset G hcf v
    omega
  · rcases exists_cut_five_mul_le_neighborFinset_union G hcf u v with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    omega
  · rcases exists_cut_refined_one_neighborFinset G hcf u v with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    omega
  · rcases exists_cut_refined_two_neighborFinset G hcf u v with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    dsimp only at h5
    omega
  · rcases exists_cut_opposite_codegree_bound G hcf with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    nlinarith
  · dsimp only at h7
    let B₁ := B₀.filter (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)
    let A₁ := A₀.filter (fun y => 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y)
    rcases h7 with h7a | h7b
    · have h := monoEdges_refined_two G hdisj hA₀ hB₀
      dsimp only at h
      refine ⟨A₁ ∪ B₁, ?_⟩
      dsimp only [A₁, B₁]
      omega
    · have hB₁_sub : B₁ ⊆ B₀ := filter_subset _ B₀
      have hA₁_sub : A₁ ⊆ A₀ := filter_subset _ A₀
      have hdisj' : Disjoint A₁ B₁ := Disjoint.mono hA₁_sub hB₁_sub hdisj
      have hA₁ : IsIndepFinset G A₁ := isIndepFinset_subset G hA₀ hA₁_sub
      have hB₁ : IsIndepFinset G B₁ := isIndepFinset_subset G hB₀ hB₁_sub
      rcases exists_cut_five_mul_le_of_disjoint_indep G hdisj' hA₁ hB₁ with ⟨L, hL⟩
      change 3 * G.edgeFinset.card ≤ 5 * n ^ 2 + (∑ y ∈ A₁, G.degree y) + (∑ x ∈ B₁, G.degree x) at h7b
      refine ⟨L, ?_⟩
      omega

lemma card_sdiff_univ_eq_five_mul_sub {n k : ℕ} (hcard : Fintype.card V = 5 * n)
    {T : Finset V} (hT_card : T.card = 5 * k) :
    Fintype.card ↥(univ \ T : Finset V) = 5 * (n - k) := by
  rw [Fintype.card_coe, card_sdiff, inter_univ, card_univ, hcard, hT_card]
  omega

/-- **Inductive Subgraph Peeling Certificate**:
If `T : Finset V` is partitioned into `A ∪ B = T` (`Disjoint A B`)
such that `G.induce (univ \ T)` has a cut `L'` with `monoEdges ≤ (n - k) ^ 2` and
`∑ v ∈ T, G.degree v ≤ 2 * (n ^ 2 - (n - k) ^ 2) + 2 * cutPairs G A B`,
then `G` has a cut `L : Finset V` with `monoEdges G L ≤ n ^ 2`. -/
theorem exists_cut_le_sq_of_inductive_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k : ℕ}
    {T A B : Finset V} (hAB : Disjoint A B) (hT : A ∪ B = T)
    (h_ind : ∃ L' : Finset ↥(univ \ T),
      monoEdges (G.induce (↑(univ \ T) : Set V)) L' ≤ (n - k) ^ 2)
    (h_deg : ∑ v ∈ T, G.degree v ≤ 2 * (n ^ 2 - (n - k) ^ 2) + 2 * cutPairs G A B) :
    ∃ L : Finset V, monoEdges G L ≤ n ^ 2 := by
  rcases h_ind with ⟨L', hL'⟩
  rcases exists_cut_extension_of_induce G hAB hT L' with ⟨L, hL⟩
  refine ⟨L, ?_⟩
  have h_le : (n - k) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.sub_le n k) 2
  omega

lemma codegree_le_degree_left (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    codegree G u v ≤ G.degree u := by
  unfold codegree
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card inter_subset_left

lemma codegree_le_degree_right (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    codegree G u v ≤ G.degree v := by
  unfold codegree
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card inter_subset_right

/-- **Universal Truncated Quadratic Inequality in `ℕ`**:
For all `c ≤ d` in `ℕ`, `4 * d ^ 2 + 8 * c ^ 2 ≤ 4 * (d - c) * (d - 2 * c) + 12 * d * c`,
with exact equality whenever `2 * c ≤ d` or `c = d`. -/
lemma four_mul_sub_mul_sub_two_add_twelve_ge {c d : ℕ} (hcd : c ≤ d) :
    4 * d ^ 2 + 8 * c ^ 2 ≤ 4 * (d - c) * (d - 2 * c) + 12 * d * c := by
  by_cases h : 2 * c ≤ d
  · zify [hcd, h]
    linarith
  · have h0 : d - 2 * c = 0 := by omega
    rw [h0, mul_zero, zero_add]
    nlinarith

/-- **Global Double-Counting of `N_G(u) \ N_G(v)` Sums Over All `u : V`**:
For any `v : V` and `f : V → ℕ`,
`∑ u : V, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x =
  ∑ x ∈ univ \ G.neighborFinset v, G.degree x * f x`. -/
theorem sum_sum_neighborFinset_sdiff_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (f : V → ℕ) :
    ∑ u : V, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x =
      ∑ x ∈ univ \ G.neighborFinset v, G.degree x * f x := by
  have h_ite : ∀ (s : Finset V) (g : V → ℕ), ∑ x ∈ s, g x = ∑ x : V, if x ∈ s then g x else 0 := by
    intro s g; rw [← sum_filter]; congr 1; ext x; simp
  simp_rw [h_ite (G.neighborFinset _ \ G.neighborFinset v) f]
  rw [sum_comm, h_ite (univ \ G.neighborFinset v)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hxv : x ∈ G.neighborFinset v
  · simp [hxv]
  · simp only [mem_sdiff, mem_univ, hxv, not_false_eq_true, and_true, ↓reduceIte]
    have h_deg : G.degree x = ∑ u : V, if x ∈ G.neighborFinset u then 1 else 0 := by
      rw [← card_neighborFinset_eq_degree, sum_boole, Nat.cast_id]
      congr 1; ext u; simp [mem_neighborFinset, adj_comm]
    rw [h_deg, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    by_cases hxu : x ∈ G.neighborFinset u <;> simp [hxu]

/-- **Double-Counting of `N_G(u) \ N_G(v)` Sums Over `u ∈ N_G(v)`**:
In a triangle-free graph `G`, for any `v : V` and `f : V → ℕ`,
`∑ u ∈ G.neighborFinset v, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x =
  ∑ x ∈ univ \ G.neighborFinset v, codegree G v x * f x`. -/
theorem sum_neighborFinset_sum_sdiff_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) (f : V → ℕ) :
    ∑ u ∈ G.neighborFinset v, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x =
      ∑ x ∈ univ \ G.neighborFinset v, codegree G v x * f x := by
  have h_sdiff : ∀ u ∈ G.neighborFinset v,
      G.neighborFinset u \ G.neighborFinset v = G.neighborFinset u := by
    intro u hu
    rw [mem_neighborFinset] at hu
    exact sdiff_eq_self_of_disjoint (disjoint_neighborFinset_of_adj G hcf hu.symm)
  have h1 : ∑ u ∈ G.neighborFinset v, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x =
      ∑ u ∈ G.neighborFinset v, ∑ x ∈ G.neighborFinset u, f x :=
    sum_congr rfl fun u hu => by rw [h_sdiff u hu]
  rw [h1]
  have h_ite : ∀ (s : Finset V) (g : V → ℕ), ∑ x ∈ s, g x = ∑ x : V, if x ∈ s then g x else 0 := by
    intro s g; rw [← sum_filter]; congr 1; ext x; simp
  simp_rw [h_ite (G.neighborFinset _) f]
  rw [sum_comm, h_ite (univ \ G.neighborFinset v)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hxv : x ∈ G.neighborFinset v
  · simp only [mem_sdiff, mem_univ, hxv, not_true_eq_false, and_false, ↓reduceIte]
    refine sum_eq_zero fun u hu => ?_
    rw [mem_neighborFinset] at hu
    have hdisj := disjoint_neighborFinset_of_adj G hcf hu
    have hnot : x ∉ G.neighborFinset u := Finset.disjoint_left.mp hdisj hxv
    simp [hnot]
  · simp only [mem_sdiff, mem_univ, hxv, not_false_eq_true, and_true, ↓reduceIte]
    have h_cod : codegree G v x = ∑ u ∈ G.neighborFinset v, if x ∈ G.neighborFinset u then 1 else 0 := by
      unfold codegree
      rw [sum_boole, Nat.cast_id]
      congr 1; ext u; simp [mem_neighborFinset, adj_comm]
    rw [h_cod, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    by_cases hxu : x ∈ G.neighborFinset u <;> simp [hxu]

/-- **Double-Counting of `N_G(u) \ N_G(v)` Sums Over `u ∈ univ \ N_G(v)`**:
In a triangle-free graph `G`, for any `v : V` and `f : V → ℕ`,
`∑ u ∈ univ \ G.neighborFinset v, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x =
  ∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) * f x`. -/
theorem sum_compl_neighborFinset_sum_sdiff_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) (f : V → ℕ) :
    ∑ u ∈ univ \ G.neighborFinset v, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x =
      ∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) * f x := by
  have h_part :
      (∑ u ∈ univ \ G.neighborFinset v, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x) +
      (∑ u ∈ G.neighborFinset v, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x) =
      ∑ u : V, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x :=
    sum_sdiff (subset_univ (G.neighborFinset v))
  have h_rhs :
      (∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) * f x) +
      (∑ x ∈ univ \ G.neighborFinset v, codegree G v x * f x) =
      ∑ x ∈ univ \ G.neighborFinset v, G.degree x * f x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hle := codegree_le_degree_right G v x
    rw [← add_mul, Nat.sub_add_cancel hle]
  refine Nat.add_right_cancel (m := ∑ u ∈ G.neighborFinset v, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, f x) ?_
  rw [h_part, sum_sum_neighborFinset_sdiff_eq G v f, sum_neighborFinset_sum_sdiff_eq G hcf v f, h_rhs]

/-- **Codegree Pigeonhole Non-Adjacency Lemma**:
In a triangle-free graph `G`, if `G.degree v < codegree G v x + codegree G v y`, then `¬ G.Adj x y`. -/
theorem not_adj_of_degree_lt_codegree_add_codegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {v x y : V}
    (hlt : G.degree v < codegree G v x + codegree G v y) :
    ¬ G.Adj x y := by
  intro hxy
  have h_ie := codegree_add_codegree_le_degree_add_commonNeighbors3 G v x y
  have h_pos : 0 < commonNeighbors3 G v x y := by omega
  rcases card_pos.mp h_pos with ⟨u, hu⟩
  have hux : u ∈ G.neighborFinset x := (mem_inter.mp (mem_inter.mp hu).2).1
  have huy : u ∈ G.neighborFinset y := (mem_inter.mp (mem_inter.mp hu).2).2
  exact Finset.disjoint_left.mp (disjoint_neighborFinset_of_adj G hcf hxy) hux huy

/-- **Independence of High-Codegree Set `H_{>0.5}(v)`**:
In a triangle-free graph `G`, for every vertex `v : V`, the set of vertices
`{x ∈ univ \ G.neighborFinset v | G.degree v < 2 * codegree G v x}` is an independent set in `G`. -/
theorem isIndepFinset_highCodegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    IsIndepFinset G ((univ \ G.neighborFinset v).filter (fun x => G.degree v < 2 * codegree G v x)) := by
  intro x hx y hy
  have hx' : G.degree v < 2 * codegree G v x := (mem_filter.mp hx).2
  have hy' : G.degree v < 2 * codegree G v y := (mem_filter.mp hy).2
  exact not_adj_of_degree_lt_codegree_add_codegree G hcf (v := v) (by omega)

/-- **Averaged 1-Step Refined Cut Bound Over `u ∈ S`**:
In a triangle-free graph `G`, for any `v : V` and any subset `S : Finset V`, there exists a cut
`L : Finset V` such that
`S.card * monoEdges G L + S.card * (∑ y ∈ G.neighborFinset v, G.degree y) +
  ∑ u ∈ S, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x) ≤
  S.card * G.edgeFinset.card`. -/
theorem exists_cut_refined_one_sum_finset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) (S : Finset V) :
    ∃ L : Finset V,
      S.card * monoEdges G L + S.card * (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ u ∈ S, ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) ≤
        S.card * G.edgeFinset.card := by
  by_cases hS : S.Nonempty
  · choose Lf hLf using fun u => exists_cut_refined_one_neighborFinset G hcf u v
    have h_sum := sum_congr rfl fun u (_ : u ∈ S) => hLf u
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h_sum
    have h_min : ∃ u ∈ S, ∀ u' ∈ S, monoEdges G (Lf u) ≤ monoEdges G (Lf u') :=
      exists_min_image S (fun u => monoEdges G (Lf u)) hS
    rcases h_min with ⟨u₀, _, hu₀⟩
    have h_le : ∑ u ∈ S, monoEdges G (Lf u₀) ≤ ∑ u ∈ S, monoEdges G (Lf u) := sum_le_sum hu₀
    rw [sum_const, smul_eq_mul] at h_le
    refine ⟨Lf u₀, ?_⟩
    omega
  · rw [not_nonempty_iff_eq_empty.mp hS]
    refine ⟨∅, ?_⟩
    simp

/-- **Averaged 1-Step Refined Cut Bound Over `u : V`**:
In a triangle-free graph `G`, for any `v : V`, there exists a cut `L : Finset V` such that
`Fintype.card V * monoEdges G L + Fintype.card V * (∑ y ∈ G.neighborFinset v, G.degree y) +
  ∑ x ∈ univ \ G.neighborFinset v, G.degree x * (G.degree x - 2 * codegree G v x) ≤
  Fintype.card V * G.edgeFinset.card`. -/
theorem exists_cut_refined_one_sum_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    ∃ L : Finset V,
      Fintype.card V * monoEdges G L + Fintype.card V * (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ x ∈ univ \ G.neighborFinset v, G.degree x * (G.degree x - 2 * codegree G v x)) ≤
        Fintype.card V * G.edgeFinset.card := by
  rcases exists_cut_refined_one_sum_finset G hcf v univ with ⟨L, hL⟩
  rw [card_univ, sum_sum_neighborFinset_sdiff_eq] at hL
  exact ⟨L, hL⟩

/-- **Averaged 1-Step Refined Cut Bound Over `u ∈ N_G(v)`**:
In a triangle-free graph `G`, for any `v : V`, there exists a cut `L : Finset V` such that
`G.degree v * monoEdges G L + G.degree v * (∑ y ∈ G.neighborFinset v, G.degree y) +
  ∑ x ∈ univ \ G.neighborFinset v, codegree G v x * (G.degree x - 2 * codegree G v x) ≤
  G.degree v * G.edgeFinset.card`. -/
theorem exists_cut_refined_one_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    ∃ L : Finset V,
      G.degree v * monoEdges G L + G.degree v * (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ x ∈ univ \ G.neighborFinset v, codegree G v x * (G.degree x - 2 * codegree G v x)) ≤
        G.degree v * G.edgeFinset.card := by
  rcases exists_cut_refined_one_sum_finset G hcf v (G.neighborFinset v) with ⟨L, hL⟩
  rw [card_neighborFinset_eq_degree, sum_neighborFinset_sum_sdiff_eq G hcf] at hL
  exact ⟨L, hL⟩

/-- **Averaged 1-Step Refined Cut Bound Over `u ∈ univ \ N_G(v)`**:
In a triangle-free graph `G`, for any `v : V`, there exists a cut `L : Finset V` such that
`4 * (Fintype.card V - G.degree v) * monoEdges G L +
  4 * (Fintype.card V - G.degree v) * (∑ y ∈ G.neighborFinset v, G.degree y) +
  4 * (∑ x ∈ univ \ G.neighborFinset v, G.degree x ^ 2) +
  8 * (∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2) ≤
  4 * (Fintype.card V - G.degree v) * G.edgeFinset.card +
  12 * (∑ x ∈ univ \ G.neighborFinset v, G.degree x * codegree G v x)`. -/
theorem exists_cut_refined_one_sum_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    ∃ L : Finset V,
      4 * (Fintype.card V - G.degree v) * monoEdges G L +
        4 * (Fintype.card V - G.degree v) * (∑ y ∈ G.neighborFinset v, G.degree y) +
        4 * (∑ x ∈ univ \ G.neighborFinset v, G.degree x ^ 2) +
        8 * (∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2) ≤
        4 * (Fintype.card V - G.degree v) * G.edgeFinset.card +
        12 * (∑ x ∈ univ \ G.neighborFinset v, G.degree x * codegree G v x) := by
  rcases exists_cut_refined_one_sum_finset G hcf v (univ \ G.neighborFinset v) with ⟨L, hL⟩
  have hcard_compl : (univ \ G.neighborFinset v).card = Fintype.card V - G.degree v := by
    rw [card_sdiff, inter_univ, card_univ, card_neighborFinset_eq_degree]
  rw [hcard_compl, sum_compl_neighborFinset_sum_sdiff_eq G hcf] at hL
  have h_pt :
      4 * (∑ x ∈ univ \ G.neighborFinset v, G.degree x ^ 2) +
      8 * (∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2) ≤
      4 * (∑ x ∈ univ \ G.neighborFinset v,
        (G.degree x - codegree G v x) * (G.degree x - 2 * codegree G v x)) +
      12 * (∑ x ∈ univ \ G.neighborFinset v, G.degree x * codegree G v x) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hcd := codegree_le_degree_right G v x
    have h4 := four_mul_sub_mul_sub_two_add_twelve_ge hcd
    linarith
  refine ⟨L, ?_⟩
  linarith

/-- **Universal Independent-Set Cut Refinement Identity (`monoEdges_refine_indep`)**:
For ANY cut `L : Finset V` and ANY independent set `I₀ : Finset V` disjoint from `L`, let
`I₁ = I₀.filter (fun z => 2 * (G.neighborFinset z ∩ L).card ≤ G.degree z)`.
Then in `ℕ` (where `-` is truncated subtraction):
`monoEdges G (L ∪ I₁) + ∑ z ∈ I₀, (G.degree z - 2 * (G.neighborFinset z ∩ L).card) = monoEdges G L`. -/
theorem monoEdges_refine_indep (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) {I₀ : Finset V} (hdisj : Disjoint L I₀) (hI₀ : IsIndepFinset G I₀) :
    let I₁ := I₀.filter (fun z => 2 * (G.neighborFinset z ∩ L).card ≤ G.degree z)
    monoEdges G (L ∪ I₁) + (∑ z ∈ I₀, (G.degree z - 2 * (G.neighborFinset z ∩ L).card)) =
      monoEdges G L := by
  intro I₁
  have hI₁_sub : I₁ ⊆ I₀ := filter_subset _ I₀
  have hdisj₁ : Disjoint L I₁ := Disjoint.mono_right hI₁_sub hdisj
  have hI₁ : IsIndepFinset G I₁ := isIndepFinset_subset G hI₀ hI₁_sub
  have hL := monoEdges_add_sum_degree G L
  have hLI := monoEdges_add_sum_degree G (L ∪ I₁)
  rw [sum_union hdisj₁,
      cutPairs_union_left G (L ∪ I₁) hdisj₁,
      cutPairs_union_right G L hdisj₁,
      cutPairs_union_right G I₁ hdisj₁,
      cutPairs_self_eq_zero_of_isIndepFinset G hI₁,
      cutPairs_comm G L I₁] at hLI
  have hI_sum : ∑ z ∈ I₀, (G.degree z - 2 * (G.neighborFinset z ∩ L).card) +
      2 * cutPairs G I₁ L = ∑ z ∈ I₁, G.degree z := by
    unfold cutPairs
    rw [← sum_filter_add_sum_filter_not I₀ (fun z => 2 * (G.neighborFinset z ∩ L).card ≤ G.degree z)]
    have hnot : ∑ z ∈ I₀.filter (fun z => ¬ 2 * (G.neighborFinset z ∩ L).card ≤ G.degree z),
        (G.degree z - 2 * (G.neighborFinset z ∩ L).card) = 0 := by
      apply sum_eq_zero
      intro z hz
      have hlt : ¬ 2 * (G.neighborFinset z ∩ L).card ≤ G.degree z := (mem_filter.mp hz).2
      omega
    rw [hnot, add_zero, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    have hle : 2 * (G.neighborFinset z ∩ L).card ≤ G.degree z := (mem_filter.mp hz).2
    omega
  omega

theorem sum_sum_neighborFinset_sdiff_finset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (f : V → ℕ) :
    ∑ u : V, ∑ x ∈ G.neighborFinset u \ L, f x =
      ∑ x ∈ univ \ L, G.degree x * f x := by
  have h_ite : ∀ (s : Finset V) (g : V → ℕ), ∑ x ∈ s, g x = ∑ x : V, if x ∈ s then g x else 0 := by
    intro s g; rw [← sum_filter]; congr 1; ext x; simp
  simp_rw [h_ite (G.neighborFinset _ \ L) f]
  rw [sum_comm, h_ite (univ \ L)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hxv : x ∈ L
  · simp [hxv]
  · simp only [mem_sdiff, mem_univ, hxv, not_false_eq_true, and_true, ↓reduceIte]
    have h_deg : G.degree x = ∑ u : V, if x ∈ G.neighborFinset u then 1 else 0 := by
      rw [← card_neighborFinset_eq_degree, sum_boole, Nat.cast_id]
      congr 1; ext u; simp [mem_neighborFinset, adj_comm]
    rw [h_deg, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    by_cases hxu : x ∈ G.neighborFinset u <;> simp [hxu]

/-- **Universal Averaged Cut Refinement Inequality (`exists_cut_refine_sum_univ`)**:
In a triangle-free graph `G`, for ANY cut `L : Finset V`, there exists a refined cut `L' : Finset V`
such that
`Fintype.card V * monoEdges G L' +
  ∑ z ∈ univ \ L, G.degree z * (G.degree z - 2 * (G.neighborFinset z ∩ L).card) ≤
  Fintype.card V * monoEdges G L`. -/
theorem exists_cut_refine_sum_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (L : Finset V) :
    ∃ L' : Finset V,
      Fintype.card V * monoEdges G L' +
        (∑ z ∈ univ \ L, G.degree z * (G.degree z - 2 * (G.neighborFinset z ∩ L).card)) ≤
        Fintype.card V * monoEdges G L := by
  by_cases hV : (univ : Finset V).Nonempty
  · let Lf (w : V) : Finset V :=
      L ∪ (G.neighborFinset w \ L).filter (fun z => 2 * (G.neighborFinset z ∩ L).card ≤ G.degree z)
    have hLf : ∀ w : V,
        monoEdges G (Lf w) +
          (∑ z ∈ G.neighborFinset w \ L, (G.degree z - 2 * (G.neighborFinset z ∩ L).card)) =
          monoEdges G L := by
      intro w
      have hdisj : Disjoint L (G.neighborFinset w \ L) := disjoint_sdiff_self_right
      have hI₀ : IsIndepFinset G (G.neighborFinset w \ L) :=
        isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf w) sdiff_subset
      exact monoEdges_refine_indep G L hdisj hI₀
    have h_sum := sum_congr rfl fun w (_ : w ∈ (univ : Finset V)) => hLf w
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul,
        sum_sum_neighborFinset_sdiff_finset_eq G L] at h_sum
    rcases exists_min_image univ (fun w => monoEdges G (Lf w)) hV with ⟨w₀, _, hw₀⟩
    have h_le : ∑ w : V, monoEdges G (Lf w₀) ≤ ∑ w : V, monoEdges G (Lf w) := sum_le_sum hw₀
    rw [sum_const, card_univ, smul_eq_mul] at h_le
    refine ⟨Lf w₀, ?_⟩
    omega
  · have hcard : Fintype.card V = 0 := by
      rw [← card_univ, not_nonempty_iff_eq_empty.mp hV, card_empty]
    refine ⟨L, ?_⟩
    rw [hcard, not_nonempty_iff_eq_empty.mp hV]
    simp

lemma mul_sub_two_add_two_mul_ge_sq (c d : ℕ) :
    d ^ 2 ≤ d * (d - 2 * c) + 2 * d * c := by
  have h : d ≤ (d - 2 * c) + 2 * c := by omega
  nlinarith

/-- **Quadratic Form of Universal Averaged Cut Refinement (`exists_cut_refine_sum_univ_quadratic`)**:
In a triangle-free graph `G`, for ANY cut `L : Finset V`, there exists a refined cut `L' : Finset V`
such that
`Fintype.card V * monoEdges G L' + ∑ z ∈ univ \ L, G.degree z ^ 2 ≤
  Fintype.card V * monoEdges G L + 2 * ∑ z ∈ univ \ L, G.degree z * (G.neighborFinset z ∩ L).card`. -/
theorem exists_cut_refine_sum_univ_quadratic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (L : Finset V) :
    ∃ L' : Finset V,
      Fintype.card V * monoEdges G L' + (∑ z ∈ univ \ L, G.degree z ^ 2) ≤
        Fintype.card V * monoEdges G L +
        2 * (∑ z ∈ univ \ L, G.degree z * (G.neighborFinset z ∩ L).card) := by
  rcases exists_cut_refine_sum_univ G hcf L with ⟨L', hL'⟩
  have h_pt : (∑ z ∈ univ \ L, G.degree z ^ 2) ≤
      (∑ z ∈ univ \ L, G.degree z * (G.degree z - 2 * (G.neighborFinset z ∩ L).card)) +
      2 * (∑ z ∈ univ \ L, G.degree z * (G.neighborFinset z ∩ L).card) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have h := mul_sub_two_add_two_mul_ge_sq (G.neighborFinset z ∩ L).card (G.degree z)
    linarith
  refine ⟨L', ?_⟩
  linarith

/-- **Double-Counting of `N_G(w) \ L` Sums Over `w ∈ univ \ L`**:
For any cut `L : Finset V` and any `f : V → ℕ`,
`∑ w ∈ univ \ L, ∑ z ∈ G.neighborFinset w \ L, f z =
  ∑ z ∈ univ \ L, (G.degree z - (G.neighborFinset z ∩ L).card) * f z`. -/
theorem sum_compl_sum_neighborFinset_sdiff_finset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (f : V → ℕ) :
    ∑ w ∈ univ \ L, ∑ z ∈ G.neighborFinset w \ L, f z =
      ∑ z ∈ univ \ L, (G.degree z - (G.neighborFinset z ∩ L).card) * f z := by
  have h_ite : ∀ (s : Finset V) (g : V → ℕ), ∑ x ∈ s, g x = ∑ x : V, if x ∈ s then g x else 0 := by
    intro s g; rw [← sum_filter]; congr 1; ext x; simp
  simp_rw [h_ite (G.neighborFinset _ \ L) f]
  rw [sum_comm, h_ite (univ \ L)]
  refine sum_congr rfl fun z _ => ?_
  by_cases hzL : z ∈ L
  · simp [hzL]
  · simp only [mem_sdiff, mem_univ, hzL, not_false_eq_true, and_true, ↓reduceIte]
    have h_deg := neighborFinset_inter_union_compl G L z
    have h_compl : (G.neighborFinset z ∩ (univ \ L)).card =
        ∑ w ∈ univ \ L, if z ∈ G.neighborFinset w then 1 else 0 := by
      rw [sum_boole, Nat.cast_id]
      congr 1; ext w
      simp [mem_neighborFinset, adj_comm, and_comm]
    have h_sub : G.degree z - (G.neighborFinset z ∩ L).card =
        (G.neighborFinset z ∩ (univ \ L)).card := by omega
    rw [h_sub, h_compl, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    by_cases hzw : z ∈ G.neighborFinset w <;> simp [hzw]

/-- **Universal Complement-Averaged Cut Refinement Inequality (`exists_cut_refine_sum_compl_quadratic`)**:
In a triangle-free graph `G`, for ANY cut `L : Finset V` with `R = univ \ L` and `F = monoEdges G L`,
there exists a refined cut `L' : Finset V` such that
`4 * R.card ^ 2 * monoEdges G L' + 4 * R.card * (∑ z ∈ R, G.degree z ^ 2) +
  8 * (G.edgeFinset.card - F) ^ 2 ≤
  4 * R.card ^ 2 * F + 12 * R.card * (∑ z ∈ R, G.degree z * (G.neighborFinset z ∩ L).card)`. -/
theorem exists_cut_refine_sum_compl_quadratic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (L : Finset V) :
    let R := univ \ L
    ∃ L' : Finset V,
      4 * R.card ^ 2 * monoEdges G L' +
        4 * R.card * (∑ z ∈ R, G.degree z ^ 2) +
        8 * (G.edgeFinset.card - monoEdges G L) ^ 2 ≤
        4 * R.card ^ 2 * monoEdges G L +
        12 * R.card * (∑ z ∈ R, G.degree z * (G.neighborFinset z ∩ L).card) := by
  intro R
  by_cases hR : R.Nonempty
  · let Lf (w : V) : Finset V :=
      L ∪ (G.neighborFinset w \ L).filter (fun z => 2 * (G.neighborFinset z ∩ L).card ≤ G.degree z)
    have hLf : ∀ w : V,
        monoEdges G (Lf w) +
          (∑ z ∈ G.neighborFinset w \ L, (G.degree z - 2 * (G.neighborFinset z ∩ L).card)) =
          monoEdges G L := by
      intro w
      have hdisj : Disjoint L (G.neighborFinset w \ L) := disjoint_sdiff_self_right
      have hI₀ : IsIndepFinset G (G.neighborFinset w \ L) :=
        isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf w) sdiff_subset
      exact monoEdges_refine_indep G L hdisj hI₀
    have h_sum := sum_congr rfl fun w (_ : w ∈ R) => hLf w
    rw [sum_add_distrib, sum_const, smul_eq_mul,
        sum_compl_sum_neighborFinset_sdiff_finset_eq G L] at h_sum
    rcases exists_min_image R (fun w => monoEdges G (Lf w)) hR with ⟨w₀, _, hw₀⟩
    have h_le : ∑ w ∈ R, monoEdges G (Lf w₀) ≤ ∑ w ∈ R, monoEdges G (Lf w) := sum_le_sum hw₀
    rw [sum_const, smul_eq_mul] at h_le
    have h_pt :
        4 * (∑ z ∈ R, G.degree z ^ 2) +
        8 * (∑ z ∈ R, (G.neighborFinset z ∩ L).card ^ 2) ≤
        4 * (∑ z ∈ R,
          (G.degree z - (G.neighborFinset z ∩ L).card) * (G.degree z - 2 * (G.neighborFinset z ∩ L).card)) +
        12 * (∑ z ∈ R, G.degree z * (G.neighborFinset z ∩ L).card) := by
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      have hcd : (G.neighborFinset z ∩ L).card ≤ G.degree z := by
        rw [← card_neighborFinset_eq_degree]
        exact card_le_card inter_subset_left
      have h4 := four_mul_sub_mul_sub_two_add_twelve_ge hcd
      linarith
    have h_cs := sq_sum_le_card_mul_sum_sq R (fun z => (G.neighborFinset z ∩ L).card)
    have h_cut : ∑ z ∈ R, (G.neighborFinset z ∩ L).card = G.edgeFinset.card - monoEdges G L := by
      have hm := monoEdges_add_cutPairs G L
      rw [cutPairs_comm G L R] at hm
      unfold cutPairs at hm
      omega
    rw [h_cut] at h_cs
    refine ⟨Lf w₀, ?_⟩
    nlinarith
  · have hR0 : R.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hR)
    have hL_univ : L = univ := by
      ext x
      simp only [mem_univ, iff_true]
      by_contra hx
      have hxR : x ∈ R := mem_sdiff.mpr ⟨mem_univ x, hx⟩
      exact hR ⟨x, hxR⟩
    have h_mono : monoEdges G L = G.edgeFinset.card := by
      have hm := monoEdges_add_cutPairs G L
      have hR_empty : univ \ L = ∅ := not_nonempty_iff_eq_empty.mp hR
      rw [hR_empty] at hm
      unfold cutPairs at hm
      simp at hm
      omega
    refine ⟨L, ?_⟩
    rw [hR0, h_mono]
    simp

/-- **Complete Resolution for `n ≤ 1` (`N ≤ 5`)**:
Every triangle-free graph `G` on `5 * n` vertices with `n ≤ 1` has a cut `L : Finset V`
with `monoEdges G L ≤ n ^ 2`. -/
theorem exists_cut_le_sq_of_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = 5 * n) (hcf : G.CliqueFree 3) (hn : n ≤ 1) :
    ∃ L : Finset V, monoEdges G L ≤ n ^ 2 := by
  by_cases h_outer : 4 * G.edgeFinset.card ≤ 5 * n ^ 2 ∨ 5 * n ^ 2 ≤ G.edgeFinset.card
  · exact exists_cut_le_sq_of_outer_regimes G hcard hcf h_outer
  · have hn1 : n = 1 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exfalso; apply h_outer; right; simp
      · omega
    subst hn1
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases exists_neighborFinset_cut_bound G hcf with ⟨v, hv⟩
    rw [hcard] at hv
    refine ⟨G.neighborFinset v, ?_⟩
    have hm_cases : G.edgeFinset.card = 2 ∨ G.edgeFinset.card = 3 ∨ G.edgeFinset.card = 4 := by
      omega
    rcases hm_cases with hm | hm | hm <;> (rw [hm] at hv; omega)

/-- **Adjacent-Pair `(1, 4)` Combined Cut Bound (`exists_cut_five_mul_le_of_adj`)**:
In a triangle-free graph `G`, for any adjacent vertices `u, v : V` (`G.Adj u v`), since
`N_G(v)` and `N_G(u)` are disjoint, there exists a cut `L : Finset V` such that
`5 * monoEdges G L + (∑ w ∈ G.neighborFinset v, G.degree w) +
  (∑ w ∈ G.neighborFinset u, G.degree w) ≤ 3 * G.edgeFinset.card`. -/
theorem exists_cut_five_mul_le_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {u v : V} (hadj : G.Adj u v) :
    ∃ L : Finset V,
      5 * monoEdges G L + (∑ w ∈ G.neighborFinset v, G.degree w) +
        (∑ w ∈ G.neighborFinset u, G.degree w) ≤ 3 * G.edgeFinset.card := by
  rcases exists_cut_five_mul_le_neighborFinset_union G hcf u v with ⟨L, hL⟩
  have hdisj := disjoint_neighborFinset_of_adj G hcf hadj.symm
  rw [sum_union hdisj] at hL
  refine ⟨L, ?_⟩
  omega

/-- **Universal Difference-of-Squares Truncated Subtraction Inequality**:
For all `c ≤ d` in `ℕ`, `(d - c) ^ 2 ≤ d * (d - 2 * c) + c ^ 2`, with exact equality whenever
`2 * c ≤ d`. -/
lemma sub_sq_le_mul_sub_two_add_sq {c d : ℕ} (hcd : c ≤ d) :
    (d - c) ^ 2 ≤ d * (d - 2 * c) + c ^ 2 := by
  by_cases h : 2 * c ≤ d
  · zify [hcd, h]
    linarith
  · have h0 : d - 2 * c = 0 := by omega
    rw [h0, mul_zero, zero_add]
    have hlt : d - c < c := by omega
    exact Nat.pow_le_pow_left (le_of_lt hlt) 2

/-- **Difference-of-Squares Form of Averaged 1-Step Refined Cut Bound**:
In a triangle-free graph `G`, for any `v : V`, there exists a cut `L : Finset V` such that
`Fintype.card V * monoEdges G L + Fintype.card V * (∑ y ∈ G.neighborFinset v, G.degree y) +
  ∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) ^ 2 ≤
  Fintype.card V * G.edgeFinset.card + ∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2`. -/
theorem exists_cut_refined_one_sum_univ_diff_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    ∃ L : Finset V,
      Fintype.card V * monoEdges G L + Fintype.card V * (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) ^ 2) ≤
        Fintype.card V * G.edgeFinset.card +
        (∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2) := by
  rcases exists_cut_refined_one_sum_univ G hcf v with ⟨L, hL⟩
  have h_pt :
      (∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) ^ 2) ≤
      (∑ x ∈ univ \ G.neighborFinset v, G.degree x * (G.degree x - 2 * codegree G v x)) +
      (∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    exact sub_sq_le_mul_sub_two_add_sq (codegree_le_degree_right G v x)
  refine ⟨L, ?_⟩
  omega

/-- **Step-2 Pointwise Truncated Quadratic Inequality**:
For any `b ≤ k` and `d` in `ℕ`, `2 * b ^ 2 ≤ k * (2 * b - d) + b * d`. -/
lemma two_mul_sq_le_mul_sub_add_mul {b k d : ℕ} (hbk : b ≤ k) :
    2 * b ^ 2 ≤ k * (2 * b - d) + b * d := by
  have h1 : 2 * b ≤ (2 * b - d) + d := by omega
  have h2 : b * (2 * b - d) ≤ k * (2 * b - d) := Nat.mul_le_mul_right _ hbk
  nlinarith

/-- **Step-2 Quadratic Lower Bound on `L₂(u, v)` (`exists_cut_refined_two_quadratic`)**:
In a triangle-free graph `G`, for any two vertices `u, v : V`, let
`B₁ = (G.neighborFinset u \ G.neighborFinset v).filter (fun x => 2 * codegree G v x ≤ G.degree x)`.
Then there exists a cut `L : Finset V` such that
`B₁.card * monoEdges G L + B₁.card * (∑ y ∈ G.neighborFinset v, G.degree y) +
  B₁.card * (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) +
  2 * (∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card ^ 2) ≤
  B₁.card * G.edgeFinset.card +
  ∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card * G.degree y`. -/
theorem exists_cut_refined_two_quadratic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (u v : V) :
    let B₁ := (G.neighborFinset u \ G.neighborFinset v).filter (fun x => 2 * codegree G v x ≤ G.degree x)
    ∃ L : Finset V,
      B₁.card * monoEdges G L + B₁.card * (∑ y ∈ G.neighborFinset v, G.degree y) +
        B₁.card * (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) +
        2 * (∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card ^ 2) ≤
        B₁.card * G.edgeFinset.card +
        (∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card * G.degree y) := by
  intro B₁
  rcases exists_cut_refined_two_neighborFinset G hcf u v with ⟨L, hL⟩
  have h_pt :
      2 * (∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card ^ 2) ≤
      B₁.card * (∑ y ∈ G.neighborFinset v, (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) +
      (∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card * G.degree y) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hbk : (G.neighborFinset y ∩ B₁).card ≤ B₁.card := card_le_card inter_subset_right
    exact two_mul_sq_le_mul_sub_add_mul hbk
  change monoEdges G L + (∑ y ∈ G.neighborFinset v, G.degree y) +
    (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) +
    (∑ y ∈ G.neighborFinset v, (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) =
    G.edgeFinset.card at hL
  refine ⟨L, ?_⟩
  nlinarith

/-- **Step-2 Wedge-to-CommonNeighbors3 Identity (`sum_sq_card_inter_eq_sum_commonNeighbors3`)**:
For any vertex `v : V` and any subset `B : Finset V`,
`∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B).card ^ 2 =
  ∑ x₁ ∈ B, ∑ x₂ ∈ B, commonNeighbors3 G v x₁ x₂`. -/
theorem sum_sq_card_inter_eq_sum_commonNeighbors3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (B : Finset V) :
    ∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B).card ^ 2 =
      ∑ x₁ ∈ B, ∑ x₂ ∈ B, commonNeighbors3 G v x₁ x₂ := by
  have h := sum_diag_commonNeighborsIn_mul_eq G B B (G.neighborFinset v)
  have h_lhs : ∀ y : V,
      commonNeighborsIn G B y y * commonNeighborsIn G B y y = (G.neighborFinset y ∩ B).card ^ 2 := by
    intro y
    unfold commonNeighborsIn
    rw [inter_self, inter_comm, sq]
  simp_rw [h_lhs] at h
  exact h

/-- **2-Path Lower Bound on Step-2 Wedge Sum (`two_mul_card_mul_sum_codegree_le_sum_sq_inter`)**:
In a triangle-free graph `G`, for any `u, v : V` and any subset `B ⊆ G.neighborFinset u`,
`2 * B.card * (∑ x ∈ B, codegree G v x) + B.card ^ 2 * codegree G v u ≤
  B.card ^ 2 * G.degree v + ∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B).card ^ 2`. -/
theorem two_mul_card_mul_sum_codegree_le_sum_sq_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (u v : V) {B : Finset V} (hB : B ⊆ G.neighborFinset u) :
    2 * B.card * (∑ x ∈ B, codegree G v x) + B.card ^ 2 * codegree G v u ≤
      B.card ^ 2 * G.degree v + ∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B).card ^ 2 := by
  rw [sum_sq_card_inter_eq_sum_commonNeighbors3]
  have h_pt : ∀ x₁ ∈ B, ∀ x₂ ∈ B,
      codegree G v x₁ + codegree G v x₂ + codegree G v u ≤
        G.degree v + commonNeighbors3 G v x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂
    exact codegree_two_path_bound G hcf v u x₁ x₂
      ((G.mem_neighborFinset u x₁).mp (hB hx₁))
      ((G.mem_neighborFinset u x₂).mp (hB hx₂))
  have h_sum1 : ∀ x₁ ∈ B,
      ∑ x₂ ∈ B, (codegree G v x₁ + codegree G v x₂ + codegree G v u) ≤
        ∑ x₂ ∈ B, (G.degree v + commonNeighbors3 G v x₁ x₂) :=
    fun x₁ hx₁ => sum_le_sum (fun x₂ hx₂ => h_pt x₁ hx₁ x₂ hx₂)
  have h_sum2 := sum_le_sum h_sum1
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h_sum2
  rw [← mul_sum] at h_sum2
  nlinarith

/-- **High-Codegree Opposite Cut Bound (`exists_cut_le_of_highCodegree`)**:
In a triangle-free graph `G`, for every vertex `v : V`, let
`H = (univ \ G.neighborFinset v).filter (fun x => G.degree v < 2 * codegree G v x)`.
Then there exists a cut `L : Finset V` such that
`2 * monoEdges G L + ∑ x ∈ H, codegree G v x ≤ G.edgeFinset.card`. -/
theorem exists_cut_le_of_highCodegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    let H := (univ \ G.neighborFinset v).filter (fun x => G.degree v < 2 * codegree G v x)
    ∃ L : Finset V,
      2 * monoEdges G L + (∑ x ∈ H, codegree G v x) ≤ G.edgeFinset.card := by
  intro H
  have hdisj : Disjoint (G.neighborFinset v) H :=
    Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right
  have hNv : IsIndepFinset G (G.neighborFinset v) :=
    isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v
  have hH : IsIndepFinset G H := isIndepFinset_highCodegree G hcf v
  rcases exists_cut_le_of_disjoint_indep G hdisj hNv hH with ⟨L, hL⟩
  have h_cut : cutPairs G (G.neighborFinset v) H = ∑ x ∈ H, codegree G v x := by
    rw [cutPairs_comm]
    unfold cutPairs codegree
    refine sum_congr rfl fun x _ => ?_
    rw [inter_comm]
  rw [h_cut] at hL
  exact ⟨L, hL⟩

/-- **High-Codegree `(1, 4)` Combined Cut Bound (`exists_cut_five_mul_le_of_highCodegree`)**:
In a triangle-free graph `G`, for every vertex `v : V`, let
`H = (univ \ G.neighborFinset v).filter (fun x => G.degree v < 2 * codegree G v x)`.
Then there exists a cut `L : Finset V` such that
`5 * monoEdges G L + (∑ y ∈ G.neighborFinset v, G.degree y) + (∑ x ∈ H, G.degree x) ≤
  3 * G.edgeFinset.card`. -/
theorem exists_cut_five_mul_le_of_highCodegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    let H := (univ \ G.neighborFinset v).filter (fun x => G.degree v < 2 * codegree G v x)
    ∃ L : Finset V,
      5 * monoEdges G L + (∑ y ∈ G.neighborFinset v, G.degree y) + (∑ x ∈ H, G.degree x) ≤
        3 * G.edgeFinset.card := by
  intro H
  have hdisj : Disjoint (G.neighborFinset v) H :=
    Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right
  have hNv : IsIndepFinset G (G.neighborFinset v) :=
    isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v
  have hH : IsIndepFinset G H := isIndepFinset_highCodegree G hcf v
  exact exists_cut_five_mul_le_of_disjoint_indep G hdisj hNv hH

/-- **Low-Codegree Support Bound on `monoEdges G (N_G(v))` (`monoEdges_neighborFinset_le_sum_lowCodegree`)**:
In a triangle-free graph `G`, for every vertex `v : V`, because the high-codegree set
`H = (univ \ G.neighborFinset v).filter (fun x => G.degree v < 2 * codegree G v x)` is an independent
set, every monochromatic edge of the cut `N_G(v)` has at least one endpoint in the low-codegree set
`S = (univ \ G.neighborFinset v).filter (fun z => ¬ G.degree v < 2 * codegree G v z)`, so:
`monoEdges G (G.neighborFinset v) ≤ ∑ z ∈ S, (G.degree z - codegree G v z)`. -/
theorem monoEdges_neighborFinset_le_sum_lowCodegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    let S := (univ \ G.neighborFinset v).filter (fun z => ¬ G.degree v < 2 * codegree G v z)
    monoEdges G (G.neighborFinset v) ≤ ∑ z ∈ S, (G.degree z - codegree G v z) := by
  intro S
  let R := univ \ G.neighborFinset v
  let H := R.filter (fun x => G.degree v < 2 * codegree G v x)
  have hHS_disj : Disjoint H S := by
    rw [Finset.disjoint_left]
    intro x hxH hxS
    exact (mem_filter.mp hxS).2 (mem_filter.mp hxH).2
  have hHS_union : H ∪ S = R := filter_union_filter_not_eq _ R
  have hNv : IsIndepFinset G (G.neighborFinset v) :=
    isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v
  have hH : IsIndepFinset G H := isIndepFinset_highCodegree G hcf v
  have h_mono := two_mul_monoEdges_eq G (G.neighborFinset v)
  rw [cutPairs_self_eq_zero_of_isIndepFinset G hNv, zero_add] at h_mono
  change 2 * monoEdges G (G.neighborFinset v) = cutPairs G R R at h_mono
  rw [← hHS_union,
      cutPairs_union_left G (H ∪ S) hHS_disj,
      cutPairs_union_right G H hHS_disj,
      cutPairs_union_right G S hHS_disj,
      cutPairs_self_eq_zero_of_isIndepFinset G hH,
      cutPairs_comm G S H] at h_mono
  have h_SR : cutPairs G S R = ∑ z ∈ S, (G.degree z - codegree G v z) := by
    unfold cutPairs
    refine sum_congr rfl fun z _ => ?_
    have h_part := neighborFinset_inter_union_compl G (G.neighborFinset v) z
    have h_cod : (G.neighborFinset z ∩ G.neighborFinset v).card = codegree G v z := by
      unfold codegree; rw [inter_comm]
    change (G.neighborFinset z ∩ (univ \ G.neighborFinset v)).card = G.degree z - codegree G v z
    omega
  rw [← hHS_union, cutPairs_union_right G S hHS_disj, cutPairs_comm G S H] at h_SR
  omega

/-- **Universal Subset Edge Degree Sum Bound (`card_inter_add_card_inter_le_of_adj`)**:
In a triangle-free graph `G`, for ANY subset `A : Finset V` and any adjacent vertices `x, y : V`,
`(G.neighborFinset x ∩ A).card + (G.neighborFinset y ∩ A).card ≤ A.card`. -/
theorem card_inter_add_card_inter_le_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (A : Finset V) {x y : V} (hadj : G.Adj x y) :
    (G.neighborFinset x ∩ A).card + (G.neighborFinset y ∩ A).card ≤ A.card := by
  have hdisj : Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset y ∩ A) :=
    Disjoint.mono inter_subset_left inter_subset_left (disjoint_neighborFinset_of_adj G hcf hadj)
  rw [← card_union_of_disjoint hdisj]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

/-- **Universal Subset Majority Independence Theorem (`isIndepFinset_majority`)**:
In a triangle-free graph `G`, for ANY subset `A : Finset V` and any `S : Finset V`,
the set `{z ∈ S | A.card < 2 * (G.neighborFinset z ∩ A).card}` is an independent set in `G`. -/
theorem isIndepFinset_majority (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (A S : Finset V) :
    IsIndepFinset G (S.filter (fun z => A.card < 2 * (G.neighborFinset z ∩ A).card)) := by
  intro x hx y hy hadj
  have hx' : A.card < 2 * (G.neighborFinset x ∩ A).card := (mem_filter.mp hx).2
  have hy' : A.card < 2 * (G.neighborFinset y ∩ A).card := (mem_filter.mp hy).2
  have hle := card_inter_add_card_inter_le_of_adj G hcf A hadj
  omega

/-- **Step-2 Combined 2-Path & Quadratic Bound (`exists_cut_refined_two_combined`)**:
In a triangle-free graph `G`, for any two vertices `u, v : V`, let
`B₁ = (G.neighborFinset u \ G.neighborFinset v).filter (fun x => 2 * codegree G v x ≤ G.degree x)`.
Then there exists a cut `L : Finset V` such that
`B₁.card * monoEdges G L + B₁.card * (∑ y ∈ G.neighborFinset v, G.degree y) +
  B₁.card * (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) +
  4 * B₁.card * (∑ x ∈ B₁, codegree G v x) + 2 * B₁.card ^ 2 * codegree G v u ≤
  B₁.card * G.edgeFinset.card +
  (∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card * G.degree y) +
  2 * B₁.card ^ 2 * G.degree v`. -/
theorem exists_cut_refined_two_combined (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (u v : V) :
    let B₁ := (G.neighborFinset u \ G.neighborFinset v).filter (fun x => 2 * codegree G v x ≤ G.degree x)
    ∃ L : Finset V,
      B₁.card * monoEdges G L + B₁.card * (∑ y ∈ G.neighborFinset v, G.degree y) +
        B₁.card * (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) +
        4 * B₁.card * (∑ x ∈ B₁, codegree G v x) + 2 * B₁.card ^ 2 * codegree G v u ≤
        B₁.card * G.edgeFinset.card +
        (∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card * G.degree y) +
        2 * B₁.card ^ 2 * G.degree v := by
  intro B₁
  rcases exists_cut_refined_two_quadratic G hcf u v with ⟨L, hL⟩
  change B₁.card * monoEdges G L + B₁.card * (∑ y ∈ G.neighborFinset v, G.degree y) +
      B₁.card * (∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree x - 2 * codegree G v x)) +
      2 * (∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card ^ 2) ≤
      B₁.card * G.edgeFinset.card +
      (∑ y ∈ G.neighborFinset v, (G.neighborFinset y ∩ B₁).card * G.degree y) at hL
  have hB₁_sub : B₁ ⊆ G.neighborFinset u :=
    Subset.trans (filter_subset _ _) sdiff_subset
  have h2p := two_mul_card_mul_sum_codegree_le_sum_sq_inter G hcf u v hB₁_sub
  refine ⟨L, ?_⟩
  linarith

/-- **Universal Difference-of-Squares Identity in `ℕ` (`sq_le_add_two_mul_mul_sub_two_add_four_mul_sq`)**:
For all `c, d : ℕ`, `d ^ 2 ≤ (d + 2 * c) * (d - 2 * c) + 4 * c ^ 2`, with exact equality whenever
`2 * c ≤ d`. -/
lemma sq_le_add_two_mul_mul_sub_two_add_four_mul_sq (c d : ℕ) :
    d ^ 2 ≤ (d + 2 * c) * (d - 2 * c) + 4 * c ^ 2 := by
  by_cases h : 2 * c ≤ d
  · zify [h]
    linarith
  · have h0 : d - 2 * c = 0 := by omega
    rw [h0, mul_zero, zero_add]
    nlinarith

/-- **Zero-Slack Combined Step-1 Bound on `S(v) ⊔ H(v)` (`exists_cut_refined_one_low_high_codegree`)**:
In a triangle-free graph `G`, for every vertex `v : V`, let
`H = (univ \ G.neighborFinset v).filter (fun x => G.degree v < 2 * codegree G v x)` and
`S = (univ \ G.neighborFinset v).filter (fun z => ¬ G.degree v < 2 * codegree G v z)`.
Then there exists a cut `L : Finset V` such that
`(Fintype.card V + 2 * G.degree v) * monoEdges G L +
  Fintype.card V * (∑ y ∈ G.neighborFinset v, G.degree y) +
  (∑ z ∈ S, G.degree z ^ 2) + 2 * G.degree v * (∑ x ∈ H, codegree G v x) ≤
  (Fintype.card V + 2 * G.degree v) * G.edgeFinset.card`. -/
theorem exists_cut_refined_one_low_high_codegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    let H := (univ \ G.neighborFinset v).filter (fun x => G.degree v < 2 * codegree G v x)
    let S := (univ \ G.neighborFinset v).filter (fun z => ¬ G.degree v < 2 * codegree G v z)
    ∃ L : Finset V,
      (Fintype.card V + 2 * G.degree v) * monoEdges G L +
        Fintype.card V * (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ z ∈ S, G.degree z ^ 2) + 2 * G.degree v * (∑ x ∈ H, codegree G v x) ≤
        (Fintype.card V + 2 * G.degree v) * G.edgeFinset.card := by
  intro H S
  rcases exists_cut_refined_one_sum_univ G hcf v with ⟨L₁, hL₁⟩
  rcases exists_cut_refined_one_sum_neighborFinset G hcf v with ⟨L₂, hL₂⟩
  have h_cod_sdiff : ∑ x ∈ univ \ G.neighborFinset v, codegree G v x =
      ∑ y ∈ G.neighborFinset v, G.degree y := by
    rw [← sum_codegree_eq_sum_degree_neighborFinset G v,
        ← sum_sdiff (subset_univ (G.neighborFinset v))]
    have h_zero : ∑ y ∈ G.neighborFinset v, codegree G v y = 0 :=
      sum_eq_zero fun y hy => codegree_eq_zero_of_adj G hcf ((G.mem_neighborFinset v y).mp hy)
    rw [h_zero, add_zero]
  have h_cod_sum : ∑ y ∈ G.neighborFinset v, G.degree y =
      (∑ x ∈ H, codegree G v x) + (∑ z ∈ S, codegree G v z) := by
    rw [← h_cod_sdiff,
        ← sum_filter_add_sum_filter_not (univ \ G.neighborFinset v)
          (fun x => G.degree v < 2 * codegree G v x)]
  have h_S_bound :
      ∑ z ∈ S, G.degree z ^ 2 ≤
        (∑ z ∈ S, G.degree z * (G.degree z - 2 * codegree G v z)) +
        2 * (∑ z ∈ S, codegree G v z * (G.degree z - 2 * codegree G v z)) +
        2 * G.degree v * (∑ z ∈ S, codegree G v z) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have hz_le : 2 * codegree G v z ≤ G.degree v := by
      have hnot := (mem_filter.mp hz).2
      omega
    have h_sq := sq_le_add_two_mul_mul_sub_two_add_four_mul_sq (codegree G v z) (G.degree z)
    have h_mul : 4 * codegree G v z ^ 2 ≤ 2 * G.degree v * codegree G v z := by nlinarith
    linarith
  have h₁_sub : ∑ z ∈ S, G.degree z * (G.degree z - 2 * codegree G v z) ≤
      ∑ x ∈ univ \ G.neighborFinset v, G.degree x * (G.degree x - 2 * codegree G v x) :=
    sum_le_sum_of_subset (filter_subset _ (univ \ G.neighborFinset v))
  have h₂_sub : ∑ z ∈ S, codegree G v z * (G.degree z - 2 * codegree G v z) ≤
      ∑ x ∈ univ \ G.neighborFinset v, codegree G v x * (G.degree x - 2 * codegree G v x) :=
    sum_le_sum_of_subset (filter_subset _ (univ \ G.neighborFinset v))
  by_cases h_cmp : monoEdges G L₁ ≤ monoEdges G L₂
  · refine ⟨L₁, ?_⟩
    nlinarith
  · refine ⟨L₂, ?_⟩
    nlinarith

/-- **Adjacent Codegree Sum Bound (`codegree_add_codegree_le_degree_of_adj`)**:
In a triangle-free graph `G`, for any vertex `v : V` and any adjacent vertices `x, y : V`,
`codegree G v x + codegree G v y ≤ G.degree v`. -/
theorem codegree_add_codegree_le_degree_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) {x y : V} (hadj : G.Adj x y) :
    codegree G v x + codegree G v y ≤ G.degree v := by
  by_contra! hlt
  exact not_adj_of_degree_lt_codegree_add_codegree G hcf hlt hadj

/-- **Exact Degree-Minus-Codegree Sum for `monoEdges G (N_G(v))`**:
In a triangle-free graph `G`, for every vertex `v : V`,
`∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) =
  2 * monoEdges G (G.neighborFinset v)`. -/
theorem sum_sub_codegree_eq_two_mul_monoEdges_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    ∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) =
      2 * monoEdges G (G.neighborFinset v) := by
  have hNv : IsIndepFinset G (G.neighborFinset v) :=
    isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v
  have h_mono := two_mul_monoEdges_eq G (G.neighborFinset v)
  rw [cutPairs_self_eq_zero_of_isIndepFinset G hNv, zero_add] at h_mono
  rw [h_mono]
  unfold cutPairs
  refine sum_congr rfl fun x _ => ?_
  have h_part := neighborFinset_inter_union_compl G (G.neighborFinset v) x
  have h_cod : (G.neighborFinset x ∩ G.neighborFinset v).card = codegree G v x := by
    unfold codegree; rw [inter_comm]
  omega

/-- **1-Vertex Cut Monochromatic Edge Codegree Bound (`sum_sub_codegree_mul_codegree_le`)**:
In a triangle-free graph `G`, for every vertex `v : V`,
`∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) * codegree G v x ≤
  G.degree v * monoEdges G (G.neighborFinset v)`. -/
theorem sum_sub_codegree_mul_codegree_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    ∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) * codegree G v x ≤
      G.degree v * monoEdges G (G.neighborFinset v) := by
  have h_pt : ∀ u ∈ univ \ G.neighborFinset v,
      ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, (codegree G v u + codegree G v x) ≤
        ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, G.degree v := by
    intro u _
    refine sum_le_sum fun x hx => ?_
    have hadj : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1
    exact codegree_add_codegree_le_degree_of_adj G hcf v hadj
  have h_sum := sum_le_sum h_pt
  simp_rw [sum_add_distrib] at h_sum
  have h1 := sum_compl_neighborFinset_sum_sdiff_eq G hcf v (fun x => codegree G v x)
  have h2 : ∑ u ∈ univ \ G.neighborFinset v,
      ∑ x ∈ G.neighborFinset u \ G.neighborFinset v, codegree G v u =
      ∑ u ∈ univ \ G.neighborFinset v, (G.degree u - codegree G v u) * codegree G v u := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_const, smul_eq_mul]
    congr 1
    have h_sdiff : G.neighborFinset u \ G.neighborFinset v =
        G.neighborFinset u ∩ (univ \ G.neighborFinset v) := by
      ext z; simp
    rw [h_sdiff]
    have h_part := neighborFinset_inter_union_compl G (G.neighborFinset v) u
    have h_cod : (G.neighborFinset u ∩ G.neighborFinset v).card = codegree G v u := by
      unfold codegree; rw [inter_comm]
    omega
  have h3 := sum_compl_neighborFinset_sum_sdiff_eq G hcf v (fun _ => G.degree v)
  rw [← sum_mul, sum_sub_codegree_eq_two_mul_monoEdges_neighborFinset G hcf v] at h3
  nlinarith

/-- **Per-Vertex Opposite-Neighborhood 4-Cycle Cut Bound (`exists_cut_vertex_opposite_codegree_bound`)**:
In a triangle-free graph `G`, for every vertex `v : V`, there exists a cut `L : Finset V` such that
`2 * G.degree v * monoEdges G L + ∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2 ≤
  G.degree v * G.edgeFinset.card`. -/
theorem exists_cut_vertex_opposite_codegree_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    ∃ L : Finset V,
      2 * G.degree v * monoEdges G L +
        (∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2) ≤
        G.degree v * G.edgeFinset.card := by
  have h_sdiff_sq : ∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2 =
      ∑ y : V, codegree G v y ^ 2 := by
    rw [← sum_sdiff (subset_univ (G.neighborFinset v))]
    have h_zero : ∑ y ∈ G.neighborFinset v, codegree G v y ^ 2 = 0 := by
      refine sum_eq_zero fun y hy => ?_
      rw [codegree_eq_zero_of_adj G hcf ((G.mem_neighborFinset v y).mp hy), zero_pow (by omega)]
    omega
  rw [h_sdiff_sq]
  by_cases hdeg : G.degree v = 0
  · refine ⟨∅, ?_⟩
    have hcod0 : ∀ y : V, codegree G v y ^ 2 = 0 := by
      intro y
      have hle := codegree_le_degree_left G v y
      rw [hdeg] at hle
      have h0 : codegree G v y = 0 := Nat.eq_zero_of_le_zero hle
      simp [h0]
    simp [hdeg, hcod0]
  · by_contra! h_all
    have hNv : (G.neighborFinset v).Nonempty := by
      rw [← card_pos, card_neighborFinset_eq_degree]
      omega
    have h_edge : ∀ w ∈ G.neighborFinset v,
        G.degree v * cutPairs G (G.neighborFinset v) (G.neighborFinset w) <
          ∑ y : V, codegree G v y ^ 2 := by
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hdisj := disjoint_neighborFinset_of_adj G hcf hadj
      have hA := isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v
      have hB := isIndepFinset_neighborFinset_of_cliqueFree_three G hcf w
      rcases exists_cut_le_of_disjoint_indep G hdisj hA hB with ⟨L, hL⟩
      have hL2 := h_all L
      nlinarith
    have hlt := sum_lt_sum_of_nonempty hNv h_edge
    rw [← mul_sum, sum_cutPairs_neighborFinset_eq_sum_codegree_sq G v,
        sum_const, card_neighborFinset_eq_degree, smul_eq_mul] at hlt
    exact (lt_irrefl _ hlt).elim

/-- **Zero-Slack Codegree-Free Combined Step-1 & 4-Cycle Bound (`exists_cut_codegree_free_bound`)**:
In a triangle-free graph `G`, for every vertex `v : V`, there exists a cut `L : Finset V` such that
`(Fintype.card V + G.degree v) * monoEdges G L +
  (Fintype.card V + 2 * G.degree v) * (∑ y ∈ G.neighborFinset v, G.degree y) +
  (∑ x ∈ univ \ G.neighborFinset v, G.degree x ^ 2) ≤
  (Fintype.card V + 3 * G.degree v) * G.edgeFinset.card`. -/
theorem exists_cut_codegree_free_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    ∃ L : Finset V,
      (Fintype.card V + G.degree v) * monoEdges G L +
        (Fintype.card V + 2 * G.degree v) * (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ x ∈ univ \ G.neighborFinset v, G.degree x ^ 2) ≤
        (Fintype.card V + 3 * G.degree v) * G.edgeFinset.card := by
  rcases exists_cut_refined_one_sum_compl G hcf v with ⟨L₁, hL₁⟩
  rcases exists_cut_vertex_opposite_codegree_bound G hcf v with ⟨L₂, hL₂⟩
  have h_mono_Nv := monoEdges_neighborFinset G hcf v
  have h_sub_cod := sum_sub_codegree_mul_codegree_le G hcf v
  have h_split :
      ∑ x ∈ univ \ G.neighborFinset v, G.degree x * codegree G v x =
        (∑ x ∈ univ \ G.neighborFinset v, (G.degree x - codegree G v x) * codegree G v x) +
        (∑ x ∈ univ \ G.neighborFinset v, codegree G v x ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hle := codegree_le_degree_right G v x
    zify [hle]
    ring
  have hdeg_le : G.degree v ≤ Fintype.card V := by
    rw [← card_neighborFinset_eq_degree]
    exact card_le_univ _
  by_cases h_cmp : monoEdges G L₁ ≤ monoEdges G L₂
  · refine ⟨L₁, ?_⟩
    zify [hdeg_le] at hL₁ ⊢
    nlinarith
  · refine ⟨L₂, ?_⟩
    zify [hdeg_le] at hL₁ ⊢
    nlinarith

/-- **Double-Counting of `N_G(w) ∩ S'` Sums Over `w ∈ S'`**:
For any subset `S' : Finset V` and any `f : V → ℕ`,
`∑ w ∈ S', ∑ z ∈ G.neighborFinset w ∩ S', f z =
  ∑ z ∈ S', (G.neighborFinset z ∩ S').card * f z`. -/
theorem sum_subset_sum_neighborFinset_inter_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (S' : Finset V) (f : V → ℕ) :
    ∑ w ∈ S', ∑ z ∈ G.neighborFinset w ∩ S', f z =
      ∑ z ∈ S', (G.neighborFinset z ∩ S').card * f z := by
  have h_ite : ∀ (w : V), ∑ z ∈ G.neighborFinset w ∩ S', f z =
      ∑ z ∈ S', if z ∈ G.neighborFinset w then f z else 0 := by
    intro w
    rw [← sum_filter, inter_comm]
    rfl
  simp_rw [h_ite]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have h_card : (G.neighborFinset z ∩ S').card =
      ∑ w ∈ S', if z ∈ G.neighborFinset w then 1 else 0 := by
    rw [sum_boole, Nat.cast_id, inter_comm]
    congr 1; ext w
    simp [mem_neighborFinset, adj_comm]
  rw [h_card, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  by_cases hzw : z ∈ G.neighborFinset w <;> simp [hzw]

/-- **Universal Subset-Averaged Cut Refinement Inequality (`exists_cut_refine_sum_subset`)**:
In a triangle-free graph `G`, for ANY cut `L : Finset V` and ANY subset `S' ⊆ univ \ L`,
there exists a refined cut `L' : Finset V` such that
`S'.card * monoEdges G L' +
  ∑ z ∈ S', (G.neighborFinset z ∩ S').card * (G.degree z - 2 * (G.neighborFinset z ∩ L).card) ≤
  S'.card * monoEdges G L`. -/
theorem exists_cut_refine_sum_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (L : Finset V) {S' : Finset V} (hS' : S' ⊆ univ \ L) :
    ∃ L' : Finset V,
      S'.card * monoEdges G L' +
        (∑ z ∈ S', (G.neighborFinset z ∩ S').card *
          (G.degree z - 2 * (G.neighborFinset z ∩ L).card)) ≤
        S'.card * monoEdges G L := by
  by_cases hne : S'.Nonempty
  · let Lf (w : V) : Finset V :=
      L ∪ (G.neighborFinset w \ L).filter (fun z => 2 * (G.neighborFinset z ∩ L).card ≤ G.degree z)
    have hLf : ∀ w ∈ S',
        monoEdges G (Lf w) +
          (∑ z ∈ G.neighborFinset w ∩ S', (G.degree z - 2 * (G.neighborFinset z ∩ L).card)) ≤
          monoEdges G L := by
      intro w _
      have hdisj : Disjoint L (G.neighborFinset w \ L) := disjoint_sdiff_self_right
      have hI₀ : IsIndepFinset G (G.neighborFinset w \ L) :=
        isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf w) sdiff_subset
      have h_eq := monoEdges_refine_indep G L hdisj hI₀
      have h_sub : G.neighborFinset w ∩ S' ⊆ G.neighborFinset w \ L := by
        intro z hz
        rw [mem_inter] at hz
        rw [mem_sdiff]
        exact ⟨hz.1, (mem_sdiff.mp (hS' hz.2)).2⟩
      have h_le := sum_le_sum_of_subset (f := fun z => G.degree z - 2 * (G.neighborFinset z ∩ L).card) h_sub
      dsimp only [Lf]
      omega
    have h_sum := sum_le_sum hLf
    rw [sum_add_distrib, sum_const, smul_eq_mul,
        sum_subset_sum_neighborFinset_inter_eq G S'] at h_sum
    rcases exists_min_image S' (fun w => monoEdges G (Lf w)) hne with ⟨w₀, _, hw₀⟩
    have h_min : ∑ w ∈ S', monoEdges G (Lf w₀) ≤ ∑ w ∈ S', monoEdges G (Lf w) := sum_le_sum hw₀
    rw [sum_const, smul_eq_mul] at h_min
    refine ⟨Lf w₀, ?_⟩
    omega
  · rw [not_nonempty_iff_eq_empty.mp hne]
    refine ⟨L, ?_⟩
    simp

/-- **Quadratic Form of Universal Averaged Cut Refinement on a Subset `S' ⊆ univ \ L`
(`exists_cut_refine_sum_univ_subset_quadratic`)**:
In a triangle-free graph `G`, for ANY cut `L : Finset V` and ANY subset `S' ⊆ univ \ L`,
there exists a refined cut `L' : Finset V` such that
`Fintype.card V * monoEdges G L' + ∑ z ∈ S', G.degree z ^ 2 ≤
  Fintype.card V * monoEdges G L + 2 * ∑ z ∈ S', G.degree z * (G.neighborFinset z ∩ L).card`. -/
theorem exists_cut_refine_sum_univ_subset_quadratic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (L : Finset V) {S' : Finset V} (hS' : S' ⊆ univ \ L) :
    ∃ L' : Finset V,
      Fintype.card V * monoEdges G L' + (∑ z ∈ S', G.degree z ^ 2) ≤
        Fintype.card V * monoEdges G L +
        2 * (∑ z ∈ S', G.degree z * (G.neighborFinset z ∩ L).card) := by
  rcases exists_cut_refine_sum_univ G hcf L with ⟨L', hL'⟩
  have h_sub :
      ∑ z ∈ S', G.degree z * (G.degree z - 2 * (G.neighborFinset z ∩ L).card) ≤
        ∑ z ∈ univ \ L, G.degree z * (G.degree z - 2 * (G.neighborFinset z ∩ L).card) :=
    sum_le_sum_of_subset hS'
  have h_pt : (∑ z ∈ S', G.degree z ^ 2) ≤
      (∑ z ∈ S', G.degree z * (G.degree z - 2 * (G.neighborFinset z ∩ L).card)) +
      2 * (∑ z ∈ S', G.degree z * (G.neighborFinset z ∩ L).card) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have h := mul_sub_two_add_two_mul_ge_sq (G.neighborFinset z ∩ L).card (G.degree z)
    linarith
  refine ⟨L', ?_⟩
  linarith

/-- **Low-Codegree Averaged 1-Step Refined Cut Bound (`exists_cut_refined_one_sum_lowCodegree`)**:
In a triangle-free graph `G`, for every vertex `v : V`, let
`S = (univ \ G.neighborFinset v).filter (fun z => ¬ G.degree v < 2 * codegree G v z)`.
Then there exists a cut `L : Finset V` such that
`S.card * monoEdges G L + S.card * (∑ y ∈ G.neighborFinset v, G.degree y) +
  ∑ z ∈ S, (G.neighborFinset z ∩ S).card * (G.degree z - 2 * codegree G v z) ≤
  S.card * G.edgeFinset.card`. -/
theorem exists_cut_refined_one_sum_lowCodegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    let S := (univ \ G.neighborFinset v).filter (fun z => ¬ G.degree v < 2 * codegree G v z)
    ∃ L : Finset V,
      S.card * monoEdges G L + S.card * (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ z ∈ S, (G.neighborFinset z ∩ S).card * (G.degree z - 2 * codegree G v z)) ≤
        S.card * G.edgeFinset.card := by
  intro S
  have hS_sub : S ⊆ univ \ G.neighborFinset v := filter_subset _ _
  rcases exists_cut_refine_sum_subset G hcf (G.neighborFinset v) hS_sub with ⟨L, hL⟩
  have h_mono := monoEdges_neighborFinset G hcf v
  have h_cod : ∀ z : V, (G.neighborFinset z ∩ G.neighborFinset v).card = codegree G v z := by
    intro z; unfold codegree; rw [inter_comm]
  simp_rw [h_cod] at hL
  refine ⟨L, ?_⟩
  nlinarith

/-- **Twin Codegree Reduction (`commonNeighbors3_eq_codegree_of_codegree_eq_degree`)**:
If `x : V` has `codegree G v x = G.degree v` (i.e. `N_G(v) ⊆ N_G(x)`), then for every `w : V`,
`commonNeighbors3 G v x w = codegree G v w`. -/
theorem commonNeighbors3_eq_codegree_of_codegree_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {v x : V} (hx : codegree G v x = G.degree v) (w : V) :
    commonNeighbors3 G v x w = codegree G v w := by
  have h_eq : G.neighborFinset v ∩ G.neighborFinset x = G.neighborFinset v := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [card_neighborFinset_eq_degree, ← hx]
    rfl
  unfold commonNeighbors3 codegree
  rw [← inter_assoc, h_eq]

/-- **Neighbor Codegree Cap 1-Step Refined Cut Bound (`exists_cut_refined_one_neighbor_codegree_cap`)**:
In a triangle-free graph `G`, for any two vertices `u v : V`, every `z ∈ N_G(u) \ N_G(v)` satisfies
`codegree G v u + codegree G v z ≤ G.degree v`, and hence there exists a cut `L : Finset V` such that
`monoEdges G L + (∑ y ∈ G.neighborFinset v, G.degree y) +
  (∑ z ∈ G.neighborFinset u \ G.neighborFinset v, (G.degree z + 2 * codegree G v u - 2 * G.degree v)) ≤
  G.edgeFinset.card`. -/
theorem exists_cut_refined_one_neighbor_codegree_cap (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (u v : V) :
    ∃ L : Finset V,
      monoEdges G L + (∑ y ∈ G.neighborFinset v, G.degree y) +
        (∑ z ∈ G.neighborFinset u \ G.neighborFinset v,
          (G.degree z + 2 * codegree G v u - 2 * G.degree v)) ≤
        G.edgeFinset.card := by
  rcases exists_cut_refined_one_neighborFinset G hcf u v with ⟨L, hL⟩
  have h_le :
      ∑ z ∈ G.neighborFinset u \ G.neighborFinset v,
        (G.degree z + 2 * codegree G v u - 2 * G.degree v) ≤
      ∑ z ∈ G.neighborFinset u \ G.neighborFinset v,
        (G.degree z - 2 * codegree G v z) := by
    refine sum_le_sum fun z hz => ?_
    have h_adj : G.Adj u z := (mem_neighborFinset _ _ _).mp (mem_sdiff.mp hz).1
    have h_cap := codegree_add_codegree_le_degree_of_adj G hcf v h_adj
    omega
  refine ⟨L, ?_⟩
  omega

/-- **Triangle-Free Neighborhood Intersection Swap Identity (`monoEdges_swap_neighborFinset_inter`)**:
In a triangle-free graph `G`, for any cut `L : Finset V` and any two vertices `u v : V`,
swapping `A = G.neighborFinset u ∩ L` and `B = G.neighborFinset v ∩ (univ \ L)` across `(L, univ \ L)`
satisfies:
`monoEdges G ((L \ A) ∪ B) + cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B =
  monoEdges G L + cutPairs G A (univ \ L) + cutPairs G B L`. -/
theorem monoEdges_swap_neighborFinset_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (L : Finset V) (u v : V) :
    let A := G.neighborFinset u ∩ L
    let B := G.neighborFinset v ∩ (univ \ L)
    monoEdges G ((L \ A) ∪ B) + cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B =
      monoEdges G L + cutPairs G A (univ \ L) + cutPairs G B L := by
  intro A B
  have hAL : A ⊆ L := inter_subset_right
  have hBR : B ⊆ univ \ L := inter_subset_right
  have hA : IsIndepFinset G A :=
    isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf u) inter_subset_left
  have hB : IsIndepFinset G B :=
    isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v) inter_subset_left
  exact monoEdges_swap_indep G L hAL hBR hA hB

/-- **Majority-Codegree Independent-Set Swap Identity (`monoEdges_swap_majority_inter`)**:
In a triangle-free graph `G`, for any cut `L : Finset V` and any vertex `u : V`, let
`A = G.neighborFinset u ∩ L` and
`B = (univ \ L).filter (fun y => A.card < 2 * (G.neighborFinset y ∩ A).card)`.
Then `A ⊆ L` and `B ⊆ univ \ L` are both independent sets in `G`, and swapping `(A, B)` across
`(L, univ \ L)` satisfies the exact identity:
`monoEdges G ((L \ A) ∪ B) + cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B =
  monoEdges G L + cutPairs G A (univ \ L) + cutPairs G B L`. -/
theorem monoEdges_swap_majority_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (L : Finset V) (u : V) :
    let A := G.neighborFinset u ∩ L
    let B := (univ \ L).filter (fun y => A.card < 2 * (G.neighborFinset y ∩ A).card)
    monoEdges G ((L \ A) ∪ B) + cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B =
      monoEdges G L + cutPairs G A (univ \ L) + cutPairs G B L := by
  intro A B
  have hAL : A ⊆ L := inter_subset_right
  have hBR : B ⊆ univ \ L := filter_subset _ _
  have hA : IsIndepFinset G A :=
    isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf u) inter_subset_left
  have hB : IsIndepFinset G B := isIndepFinset_majority G hcf A (univ \ L)
  exact monoEdges_swap_indep G L hAL hBR hA hB

/-- **Existence of a Global Minimum Bipartition Cut (`exists_min_monoEdges`)**:
Every graph `G` on a finite vertex type `V` has a cut `L : Finset V` minimizing `monoEdges G L`
over all `L' : Finset V`. -/
theorem exists_min_monoEdges (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ L : Finset V, ∀ L' : Finset V, monoEdges G L ≤ monoEdges G L' := by
  rcases exists_min_image (univ : Finset (Finset V)) (fun L => monoEdges G L) univ_nonempty with
    ⟨L, _, hL⟩
  exact ⟨L, fun L' => hL L' (mem_univ L')⟩

/-- **Minimum-Cut Independent-Set Swap Optimality Inequality
(`cutPairs_swap_indep_le_of_min_monoEdges`)**:
At any cut `L : Finset V` minimizing `monoEdges G L`, for any independent sets `A ⊆ L` and
`B ⊆ univ \ L`,
`cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B ≤
  cutPairs G A (univ \ L) + cutPairs G B L`. -/
theorem cutPairs_swap_indep_le_of_min_monoEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : Finset V} (hmin : ∀ L' : Finset V, monoEdges G L ≤ monoEdges G L')
    {A B : Finset V} (hAL : A ⊆ L) (hBR : B ⊆ univ \ L)
    (hA : IsIndepFinset G A) (hB : IsIndepFinset G B) :
    cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B ≤
      cutPairs G A (univ \ L) + cutPairs G B L := by
  have h_eq := monoEdges_swap_indep G L hAL hBR hA hB
  have h_le := hmin ((L \ A) ∪ B)
  omega

/-- **Minimum-Cut Neighborhood Swap Optimality Inequality
(`cutPairs_swap_neighborFinset_inter_le_of_min_monoEdges`)**:
In a triangle-free graph `G`, at any cut `L : Finset V` minimizing `monoEdges G L`, for any two
vertices `u v : V`, let `A = G.neighborFinset u ∩ L` and `B = G.neighborFinset v ∩ (univ \ L)`.
Then
`cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B ≤
  cutPairs G A (univ \ L) + cutPairs G B L`. -/
theorem cutPairs_swap_neighborFinset_inter_le_of_min_monoEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {L : Finset V} (hmin : ∀ L' : Finset V, monoEdges G L ≤ monoEdges G L')
    (u v : V) :
    let A := G.neighborFinset u ∩ L
    let B := G.neighborFinset v ∩ (univ \ L)
    cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B ≤
      cutPairs G A (univ \ L) + cutPairs G B L := by
  intro A B
  have hAL : A ⊆ L := inter_subset_right
  have hBR : B ⊆ univ \ L := inter_subset_right
  have hA : IsIndepFinset G A :=
    isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf u) inter_subset_left
  have hB : IsIndepFinset G B :=
    isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v) inter_subset_left
  exact cutPairs_swap_indep_le_of_min_monoEdges G hmin hAL hBR hA hB

/-- **Minimum-Cut Majority-Codegree Swap Optimality Inequality
(`cutPairs_swap_majority_inter_le_of_min_monoEdges`)**:
In a triangle-free graph `G`, at any cut `L : Finset V` minimizing `monoEdges G L`, for any vertex
`u : V`, let `A = G.neighborFinset u ∩ L` and
`B = (univ \ L).filter (fun y => A.card < 2 * (G.neighborFinset y ∩ A).card)`.
Then
`cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B ≤
  cutPairs G A (univ \ L) + cutPairs G B L`. -/
theorem cutPairs_swap_majority_inter_le_of_min_monoEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {L : Finset V} (hmin : ∀ L' : Finset V, monoEdges G L ≤ monoEdges G L')
    (u : V) :
    let A := G.neighborFinset u ∩ L
    let B := (univ \ L).filter (fun y => A.card < 2 * (G.neighborFinset y ∩ A).card)
    cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B ≤
      cutPairs G A (univ \ L) + cutPairs G B L := by
  intro A B
  have hAL : A ⊆ L := inter_subset_right
  have hBR : B ⊆ univ \ L := filter_subset _ _
  have hA : IsIndepFinset G A :=
    isIndepFinset_subset G (isIndepFinset_neighborFinset_of_cliqueFree_three G hcf u) inter_subset_left
  have hB : IsIndepFinset G B := isIndepFinset_majority G hcf A (univ \ L)
  exact cutPairs_swap_indep_le_of_min_monoEdges G hmin hAL hBR hA hB

end Erdos23
