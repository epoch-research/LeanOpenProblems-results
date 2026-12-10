import FormalConjecturesUtil

/-!
# Cut bounds for Erdős problem 23

This file does not assert that every triangle-free graph has the required five cuts.
It proves the criterion from that additional hypothesis, using cut averaging and
triangle-free neighborhood cuts. It also proves the random-cut half-edge bound.
All counting bounds are division-free, including
for the empty vertex type.
-/

open SimpleGraph
open scoped BigOperators Classical

namespace Erdos23CutCriterion

variable {V : Type*} [Fintype V]

/-- The number of edges deleted by the cut with sides `s` and `sᶜ`. -/
noncomputable def cutDeleted (G : SimpleGraph V) (s : Set V) : ℕ :=
  (G.edgeFinset \ (G.between s sᶜ).edgeFinset).card

lemma cutDeleted_add_cut_card (G : SimpleGraph V) (s : Set V) :
    cutDeleted G s + (G.between s sᶜ).edgeFinset.card = G.edgeFinset.card := by
  exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono between_le)

private lemma exists_min_cut (G : SimpleGraph V) :
    ∃ s : Set V, ∀ t : Set V, cutDeleted G s ≤ cutDeleted G t := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Set V)) (cutDeleted G) Finset.univ_nonempty
  exact ⟨s, fun t => hs t (Finset.mem_univ t)⟩

/-- An edge is deleted by a Boolean cut exactly when its endpoints have equal colors. -/
lemma mem_deleted_bool_cut (G : SimpleGraph V) (f : V → Bool) (u v : V) :
    s(u, v) ∈ G.edgeFinset \
        (G.between {w | f w = true} {w | f w = true}ᶜ).edgeFinset ↔
      G.Adj u v ∧ f u = f v := by
  simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, between_adj,
    Set.mem_ofPred_eq, Set.mem_compl_iff]
  cases f u <;> cases f v <;> simp

/-- If each edge is monochromatic in at most one cut, the total deletion count is
at most the number of edges. The index type need not have size five. -/
theorem sum_cutDeleted_le_edge_card {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (f : ι → V → Bool)
    (hf : ∀ u v, G.Adj u v →
      (Finset.univ.filter fun i => f i u = f i v).card ≤ 1) :
    (∑ i, cutDeleted G {v | f i v = true}) ≤ G.edgeFinset.card := by
  let A : ι → Finset (Sym2 V) := fun i =>
    G.edgeFinset \ (G.between {v | f i v = true} {v | f i v = true}ᶜ).edgeFinset
  have hd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hei hej
    obtain ⟨u, v⟩ := e
    obtain ⟨huv, hi⟩ := (mem_deleted_bool_cut G (f i) u v).mp hei
    have hj := ((mem_deleted_bool_cut G (f j) u v).mp hej).2
    exact hij (Finset.card_le_one.mp (hf u v huv) i
      (by simp [hi]) j (by simp [hj]))
  suffices h : (∑ i, (A i).card) ≤ G.edgeFinset.card by
    simpa only [A, cutDeleted, edgeFinset, ← Set.toFinite_toFinset] using h
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  exact Finset.biUnion_subset.mpr fun i _ => Finset.sdiff_subset

private lemma min_cut_five_bound (G : SimpleGraph V) (s : Set V)
    (hs : ∀ t, cutDeleted G s ≤ cutDeleted G t) (f : Fin 5 → V → Bool)
    (hf : ∀ u v, G.Adj u v →
      (Finset.univ.filter fun i => f i u = f i v).card ≤ 1) :
    5 * cutDeleted G s ≤ G.edgeFinset.card := by
  calc
    5 * cutDeleted G s = ∑ _i : Fin 5, cutDeleted G s := by simp
    _ ≤ ∑ i, cutDeleted G {v | f i v = true} :=
      Finset.sum_le_sum fun i _ => hs _
    _ ≤ G.edgeFinset.card := sum_cutDeleted_le_edge_card G f hf

/-- Five cuts with at most one monochromatic occurrence per edge give a bipartite
subgraph deleting at most one fifth of the edges (in division-free form). -/
theorem exists_bipartite_five_cut_bound (G : SimpleGraph V) (f : Fin 5 → V → Bool)
    (hf : ∀ u v, G.Adj u v →
      (Finset.univ.filter fun i => f i u = f i v).card ≤ 1) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      5 * (G.edgeFinset \ H.edgeFinset).card ≤ G.edgeFinset.card := by
  obtain ⟨s, hs⟩ := exists_min_cut G
  refine ⟨G.between s sᶜ, between_le, between_isBipartite disjoint_compl_right, ?_⟩
  simpa only [cutDeleted, edgeFinset, ← Set.toFinite_toFinset] using min_cut_five_bound G s hs f hf

/-- All edges incident to an independent side cross its cut, so its degree sum
counts the cut edges exactly once. -/
lemma cut_card_of_independent (G : SimpleGraph V) (s : Finset V)
    (hs : G.IsIndepSet (s : Set V)) :
    (G.between (s : Set V) (s : Set V)ᶜ).edgeFinset.card = ∑ v ∈ s, G.degree v := by
  have hb : (G.between (s : Set V) (s : Set V)ᶜ).IsBipartiteWith s (sᶜ : Finset V) := by
    simpa using (between_isBipartiteWith (G := G) (s := (s : Set V))
      disjoint_compl_right)
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hb]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [SimpleGraph.degree]
  congr 1
  ext w
  simp only [mem_neighborFinset, between_adj, Finset.mem_coe, Set.mem_compl_iff]
  constructor
  · exact fun h => h.1
  · intro hvw
    exact ⟨hvw, Or.inl ⟨hv, fun hw => hs hv hw hvw.ne hvw⟩⟩

/-- The sum of the sizes of all neighborhood cuts in a triangle-free graph is
the sum of the squared degrees. -/
theorem sum_neighborhood_cut_card (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    (∑ v, (G.between (G.neighborSet v) (G.neighborSet v)ᶜ).edgeFinset.card) =
      ∑ v, G.degree v ^ 2 := by
  calc
    _ = ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w := by
      apply Finset.sum_congr rfl
      intro v _
      simpa only [edgeFinset, coe_neighborFinset] using
        cut_card_of_independent G (G.neighborFinset v)
          (by simpa using G.isIndepSet_neighborSet_of_triangleFree hG v)
    _ = ∑ w, ∑ v ∈ G.neighborFinset w, G.degree w := by
      simp_rw [neighborFinset_eq_filter, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro v _
      exact if_congr (G.adj_comm v w) rfl rfl
    _ = ∑ w, G.degree w ^ 2 := by
      simp [pow_two]

/-- The handshaking identity and Cauchy--Schwarz, with natural-number counts.
No triangle-free hypothesis is needed. -/
theorem four_edge_card_sq_le (G : SimpleGraph V) :
    4 * G.edgeFinset.card ^ 2 ≤ Fintype.card V * ∑ v, G.degree v ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at h
  simpa [mul_pow] using h

/-- A minimum-deletion cut does at least as well as the average neighborhood cut. -/
lemma min_cut_neighborhood_bound (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (s : Set V) (hs : ∀ t, cutDeleted G s ≤ cutDeleted G t) :
    Fintype.card V * cutDeleted G s + (∑ v, G.degree v ^ 2) ≤
      Fintype.card V * G.edgeFinset.card := by
  have hv : ∀ v, cutDeleted G s +
      (G.between (G.neighborSet v) (G.neighborSet v)ᶜ).edgeFinset.card ≤
        G.edgeFinset.card := by
    intro v
    exact (Nat.add_le_add_right (hs (G.neighborSet v)) _).trans_eq
      (cutDeleted_add_cut_card G (G.neighborSet v))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hv v)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, sum_neighborhood_cut_card G hG] using hsum

/-- General neighborhood-cut bounds for a finite triangle-free graph. Writing
`N = |V|`, `m = |E|`, and `D` for the deletion count, these say
`N * D + ∑ deg² ≤ N * m` and `N² * D + 4 * m² ≤ N² * m`.
When `N > 0`, they give `D ≤ m - (∑ deg²)/N ≤ m - 4*m²/N²`. -/
theorem exists_bipartite_neighborhood_bound (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      Fintype.card V * (G.edgeFinset \ H.edgeFinset).card + (∑ v, G.degree v ^ 2) ≤
        Fintype.card V * G.edgeFinset.card ∧
      Fintype.card V ^ 2 * (G.edgeFinset \ H.edgeFinset).card +
          4 * G.edgeFinset.card ^ 2 ≤ Fintype.card V ^ 2 * G.edgeFinset.card := by
  obtain ⟨s, hs⟩ := exists_min_cut G
  have hn := min_cut_neighborhood_bound G hG s hs
  refine ⟨G.between s sᶜ, between_le, between_isBipartite disjoint_compl_right, ?_, ?_⟩
  · simpa only [cutDeleted, edgeFinset, ← Set.toFinite_toFinset] using hn
  suffices h : Fintype.card V ^ 2 * cutDeleted G s +
      4 * G.edgeFinset.card ^ 2 ≤ Fintype.card V ^ 2 * G.edgeFinset.card by
    simpa only [cutDeleted, edgeFinset, ← Set.toFinite_toFinset] using h
  have hmul := Nat.mul_le_mul_left (Fintype.card V) hn
  have hsq := four_edge_card_sq_le G
  nlinarith

/-- Conditional Erdős-23 criterion: a triangle-free graph on `5 * n` vertices
has a bipartite subgraph obtainable by deleting at most `n²` edges if it admits
five Boolean cuts in which each edge is monochromatic at most once.

The extra cut hypothesis is essential to the scope of this theorem; no assertion
is made here that arbitrary triangle-free graphs admit such cuts. -/
theorem bipartization_of_five_cuts (n : ℕ) (G : SimpleGraph V)
    (hcard : Fintype.card V = 5 * n) (hG : G.CliqueFree 3)
    (hcuts : ∃ f : Fin 5 → V → Bool, ∀ u v, G.Adj u v →
      (Finset.univ.filter fun i => f i u = f i v).card ≤ 1) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  obtain ⟨f, hf⟩ := hcuts
  by_cases hm : G.edgeFinset.card ≤ 5 * n ^ 2
  · obtain ⟨H, hHG, hb, hbound⟩ := exists_bipartite_five_cut_bound G f hf
    exact ⟨H, hHG, hb, by omega⟩
  · obtain ⟨H, hHG, hb, _, hbound⟩ := exists_bipartite_neighborhood_bound G hG
    refine ⟨H, hHG, hb, ?_⟩
    rw [hcard] at hbound
    have hsmall : 5 * n ^ 2 < G.edgeFinset.card := lt_of_not_ge hm
    set m := G.edgeFinset.card
    set d := (G.edgeFinset \ H.edgeFinset).card
    have hn : 0 < n := by
      by_contra! hn
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      norm_num at hbound hsmall
      nlinarith
    by_contra! hd
    zify at hsmall hbound hn hd
    have hprod : 0 ≤ ((m : ℤ) - 5 * (n : ℤ) ^ 2) *
        (4 * (m : ℤ) - 5 * (n : ℤ) ^ 2) := by
      apply mul_nonneg <;> nlinarith
    have hpositive : 0 < (n : ℤ) ^ 2 * ((d : ℤ) - (n : ℤ) ^ 2) := by
      apply mul_pos <;> nlinarith
    nlinarith

/-- The elementary neighborhood argument settles the dense range `|E| ≥ 5 n²`. -/
theorem bipartization_of_many_edges (n : ℕ) (G : SimpleGraph V)
    (hcard : Fintype.card V = 5 * n) (hG : G.CliqueFree 3)
    (hm : 5 * n ^ 2 ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  by_cases hn0 : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa [hn0] using hcard)
    exact ⟨G, le_rfl, Colorable.of_isEmpty 2, by simp⟩
  obtain ⟨H, hHG, hb, _, hbound⟩ := exists_bipartite_neighborhood_bound G hG
  refine ⟨H, hHG, hb, ?_⟩
  rw [hcard] at hbound
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  set m := G.edgeFinset.card
  set d := (G.edgeFinset \ H.edgeFinset).card
  by_contra! hd
  zify at hm hbound hn hd
  have hprod : 0 ≤ ((m : ℤ) - 5 * (n : ℤ) ^ 2) *
      (4 * (m : ℤ) - 5 * (n : ℤ) ^ 2) := by
    apply mul_nonneg <;> nlinarith
  have hpositive : 0 < (n : ℤ) ^ 2 * ((d : ℤ) - (n : ℤ) ^ 2) := by
    apply mul_pos <;> nlinarith
  nlinarith

/-- A universal, weaker bound obtained from the neighborhood-cut inequality. -/
theorem exists_bipartite_sixteenth_bound (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      16 * (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V ^ 2 := by
  by_cases hN : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hN
    exact ⟨G, le_rfl, Colorable.of_isEmpty 2, by simp⟩
  obtain ⟨H, hHG, hb, _, hbound⟩ := exists_bipartite_neighborhood_bound G hG
  refine ⟨H, hHG, hb, ?_⟩
  have hn : 0 < Fintype.card V := Nat.pos_of_ne_zero hN
  set N := Fintype.card V
  set m := G.edgeFinset.card
  set d := (G.edgeFinset \ H.edgeFinset).card
  by_contra! hd
  zify at hn hbound hd
  have hp : 0 < (N : ℤ) ^ 2 * (16 * (d : ℤ) - (N : ℤ) ^ 2) := by
    apply mul_pos <;> nlinarith
  nlinarith [sq_nonneg (8 * (m : ℤ) - (N : ℤ) ^ 2)]

/-- In particular the original bound holds for five vertices (`n = 1`). -/
theorem bipartization_of_five_vertices (G : SimpleGraph V)
    (hcard : Fintype.card V = 5) (hG : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 1 := by
  obtain ⟨H, hHG, hb, hk⟩ := exists_bipartite_sixteenth_bound G hG
  refine ⟨H, hHG, hb, ?_⟩
  rw [hcard] at hk
  omega

private noncomputable def flipColor (u : V) (f : V → Bool) : V → Bool :=
  fun w => if w = u then !(f w) else f w
omit [Fintype V] in
private lemma flipColor_involutive (u : V) : Function.Involutive (flipColor u) := by
  intro f
  funext w
  by_cases hw : w = u <;> simp [flipColor, hw]
private lemma count_mono_colorings (u v : V) (huv : u ≠ v) :
    2 * (Finset.univ.filter fun f : V → Bool => f u = f v).card =
      Fintype.card (V → Bool) := by
  have hc : (Finset.univ.filter fun f : V → Bool => f u = f v).card =
      (Finset.univ.filter fun f : V → Bool => f u ≠ f v).card := by
    apply Finset.card_bij (fun f _ => flipColor u f)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      simp [flipColor, Ne.symm huv, hf]
    · intro f _ g _ hfg
      exact (flipColor_involutive u).injective hfg
    · intro g hg
      refine ⟨flipColor u g, ?_, flipColor_involutive u g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simp [flipColor, Ne.symm huv]
      cases hu : g u <;> cases hv : g v <;> simp_all
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (p := fun f : V → Bool => f u = f v)
  rw [← hc] at hsum
  simpa [two_mul] using hsum

set_option maxHeartbeats 1000000 in
/-- Every edge is monochromatic in exactly half the Boolean colorings. -/
theorem sum_cutDeleted_bool (G : SimpleGraph V) :
    2 * (∑ f : V → Bool, cutDeleted G {v | f v = true}) =
      Fintype.card (V → Bool) * G.edgeFinset.card := by
  let D : (V → Bool) → Finset (Sym2 V) := fun f =>
    G.edgeFinset \ (G.between {v | f v = true} {v | f v = true}ᶜ).edgeFinset
  have hfilter : ∀ f, G.edgeFinset.filter (fun e => e ∈ D f) = D f := by
    intro f
    ext e
    simp only [Finset.mem_filter, D, Finset.mem_sdiff]
    tauto
  have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Finset.univ) (t := G.edgeFinset) (fun f e => e ∈ D f)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, hfilter] at hsum
  have he : ∀ e ∈ G.edgeFinset,
      2 * (Finset.univ.filter fun f : V → Bool => e ∈ D f).card =
        Fintype.card (V → Bool) := by
    intro e he
    obtain ⟨u, v⟩ := e
    have huv : G.Adj u v := mem_edgeFinset.mp he
    simpa only [D, mem_deleted_bool_cut, huv, true_and] using
      count_mono_colorings u v huv.ne
  suffices hh : 2 * (∑ f, (D f).card) =
      Fintype.card (V → Bool) * G.edgeFinset.card by
    simpa only [D, cutDeleted, edgeFinset, ← Set.toFinite_toFinset] using hh
  rw [hsum, Finset.mul_sum]
  rw [Finset.sum_congr rfl he]
  simp [mul_comm]

/-- Every finite graph has a bipartite spanning subgraph retaining at least half
of its edges. This does not need triangle-freeness. -/
theorem exists_bipartite_half_bound (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      2 * (G.edgeFinset \ H.edgeFinset).card ≤ G.edgeFinset.card := by
  obtain ⟨f, _, hf⟩ := Finset.exists_min_image
    (Finset.univ : Finset (V → Bool))
    (fun f => cutDeleted G {v | f v = true}) Finset.univ_nonempty
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun g hg => hf g hg)
  have htwice := Nat.mul_le_mul_left 2 hsum
  rw [sum_cutDeleted_bool] at htwice
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at htwice
  have hcard : 0 < Fintype.card (V → Bool) := Fintype.card_pos
  have hbound : 2 * cutDeleted G {v | f v = true} ≤ G.edgeFinset.card := by
    exact Nat.le_of_mul_le_mul_left (by simpa only [mul_left_comm] using htwice) hcard
  refine ⟨G.between {v | f v = true} {v | f v = true}ᶜ,
    between_le, between_isBipartite disjoint_compl_right, ?_⟩
  simpa only [cutDeleted, edgeFinset, ← Set.toFinite_toFinset] using hbound

/-- The random-cut bound settles the sparse range `|E| ≤ 2 n²`. -/
theorem bipartization_of_few_edges (n : ℕ) (G : SimpleGraph V)
    (hm : G.edgeFinset.card ≤ 2 * n ^ 2) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  obtain ⟨H, hHG, hb, hk⟩ := exists_bipartite_half_bound G
  exact ⟨H, hHG, hb, by omega⟩

end Erdos23CutCriterion
