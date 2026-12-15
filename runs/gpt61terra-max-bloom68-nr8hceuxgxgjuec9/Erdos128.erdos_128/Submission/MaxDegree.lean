import Submission.FractionalRounding

/-!
# A degree-sensitive sparse half

For an independent set `A`, two complementary fractional half-vectors give
an exact weighted edge-cost identity.  Rounding the cheaper vector gives a
sparse floor half.  The maximum-degree neighborhood in a triangle-free graph
supplies an independent set of size at least the average degree.

This file does not depend on the Erdős 128 specification.
-/

namespace Erdos128MaxDegree

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- Zero on `A` and `r` on its complement. -/
noncomputable def lowerVector (A : Finset V) (r : ℝ) : V → ℝ := by
  classical
  exact fun x => if x ∈ A then 0 else r

/-- One on `A` and `p` on its complement. -/
noncomputable def upperVector (A : Finset V) (p : ℝ) : V → ℝ := by
  classical
  exact fun x => if x ∈ A then 1 else p

private theorem card_complement_real [DecidableEq V] (A : Finset V) :
    (↑((Finset.univ.filter fun x => x ∉ A).card) : ℝ) =
      (Fintype.card V : ℝ) - A.card := by
  classical
  have h : Finset.univ.filter (fun x => x ∉ A) = Aᶜ := by
    ext x
    simp
  rw [h, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A)]

/-- The masses of the two vectors, written using the complement's cardinality. -/
theorem sum_lowerVector (A : Finset V) (r : ℝ) :
    (∑ x, lowerVector A r x) = ((Fintype.card V : ℝ) - A.card) * r := by
  classical
  simp [lowerVector, Finset.sum_ite, card_complement_real]

theorem sum_upperVector (A : Finset V) (p : ℝ) :
    (∑ x, upperVector A p x) = (A.card : ℝ) + ((Fintype.card V : ℝ) - A.card) * p := by
  classical
  simp [upperVector, Finset.sum_ite, card_complement_real]

/-- The key edge-by-edge identity: with probabilities `p` and `r`, the
average fractional cost is exactly `p*r` times the number of edges. -/
theorem weighted_cost_identity (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (p r : ℝ) (hpr : p + r = 1) :
    p * FractionalRounding.edgeCost G (lowerVector A r) +
        r * FractionalRounding.edgeCost G (upperVector A p) =
      p * r * (G.edgeSet.ncard : ℝ) := by
  classical
  have hBB : p * (r * r) + r * (p * p) = p * r := by
    calc
      p * (r * r) + r * (p * p) = p * r * (p + r) := by ring
      _ = p * r := by rw [hpr]; ring
  unfold FractionalRounding.edgeCost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    (∑ e ∈ G.edgeFinset,
        (p * FractionalRounding.edgeProduct (lowerVector A r) e +
          r * FractionalRounding.edgeProduct (upperVector A p) e)) =
        ∑ _e ∈ G.edgeFinset, p * r := by
      apply Finset.sum_congr rfl
      intro e he
      induction e using Sym2.ind with
      | h x y =>
        have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
        · exact False.elim (hA hx hy hxy.ne hxy)
        · simp [FractionalRounding.edgeProduct_mk, lowerVector, upperVector, hx, hy]
          ring
        · simp [FractionalRounding.edgeProduct_mk, lowerVector, upperVector, hx, hy]
          ring
        · simpa [FractionalRounding.edgeProduct_mk, lowerVector, upperVector, hx, hy] using hBB
    _ = p * r * (G.edgeSet.ncard : ℝ) := by
      simp [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, mul_comm]

/-- The constant on the complement when the independent set has value zero. -/
noncomputable def halfR (n a : ℝ) : ℝ := (n / 2) / (n - a)

/-- The constant on the complement when the independent set has value one. -/
noncomputable def halfP (n a : ℝ) : ℝ := (n / 2 - a) / (n - a)

/-- Feasibility and the two mass equations, including the endpoint `a = n/2`. -/
theorem half_ratios {n a : ℝ} (hn : 0 < n) (ha : 2 * a ≤ n) :
    0 ≤ halfP n a ∧ halfP n a ≤ 1 ∧
    0 ≤ halfR n a ∧ halfR n a ≤ 1 ∧
    halfP n a + halfR n a = 1 ∧
    (n - a) * halfR n a = n / 2 ∧
    a + (n - a) * halfP n a = n / 2 := by
  have hden : 0 < n - a := by linarith
  have hp : 0 ≤ halfP n a := by
    unfold halfP
    exact div_nonneg (by linarith) hden.le
  have hr : 0 ≤ halfR n a := by
    unfold halfR
    exact div_nonneg (by linarith) hden.le
  have hpr : halfP n a + halfR n a = 1 := by
    unfold halfP halfR
    field_simp
    ring
  have hmassR : (n - a) * halfR n a = n / 2 := by
    unfold halfR
    field_simp
  have hmassP : a + (n - a) * halfP n a = n / 2 := by
    unfold halfP
    field_simp
    ring
  exact ⟨hp, by linarith, hr, by linarith, hpr, hmassR, hmassP⟩

/-- At least one of two numbers is at most their convex weighted average. -/
theorem one_le_weighted_average (c₀ c₁ p r : ℝ)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : p + r = 1) :
    c₀ ≤ p * c₀ + r * c₁ ∨ c₁ ≤ p * c₀ + r * c₁ := by
  rcases le_total c₀ c₁ with h | h
  · left
    calc
      c₀ = p * c₀ + r * c₀ := by rw [← add_mul, hpr, one_mul]
      _ ≤ p * c₀ + r * c₁ := add_le_add_right (mul_le_mul_of_nonneg_left h hr) _
  · right
    calc
      c₁ = p * c₁ + r * c₁ := by rw [← add_mul, hpr, one_mul]
      _ ≤ p * c₀ + r * c₁ := add_le_add_left (mul_le_mul_of_nonneg_left h hp) _

/-- One of the two explicit fractional half-vectors has cost at most `p*r*m`.
The independent set may have size exactly half the vertex set. -/
theorem independent_fractional_half (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V))
    (hn : 0 < Fintype.card V) (ha : 2 * A.card ≤ Fintype.card V) :
    ∃ f : V → ℝ,
      (f = lowerVector A (halfR (Fintype.card V) A.card) ∨
       f = upperVector A (halfP (Fintype.card V) A.card)) ∧
      FractionalRounding.InUnitCube f ∧
      (∑ x, f x) = (Fintype.card V : ℝ) / 2 ∧
      FractionalRounding.edgeCost G f ≤
        halfP (Fintype.card V) A.card * halfR (Fintype.card V) A.card *
          (G.edgeSet.ncard : ℝ) := by
  classical
  have hnr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have har : (2 : ℝ) * A.card ≤ Fintype.card V := by exact_mod_cast ha
  obtain ⟨hp0, hp1, hr0, hr1, hpr, hmassR, hmassP⟩ :=
    half_ratios hnr har
  have hcubeR : FractionalRounding.InUnitCube
      (lowerVector A (halfR (Fintype.card V) A.card)) := by
    intro x
    by_cases hx : x ∈ A <;> simp [lowerVector, hx, hr0, hr1]
  have hcubeP : FractionalRounding.InUnitCube
      (upperVector A (halfP (Fintype.card V) A.card)) := by
    intro x
    by_cases hx : x ∈ A <;> simp [upperVector, hx, hp0, hp1]
  have hsumR : (∑ x, lowerVector A (halfR (Fintype.card V) A.card) x) =
      (Fintype.card V : ℝ) / 2 := by rw [sum_lowerVector, hmassR]
  have hsumP : (∑ x, upperVector A (halfP (Fintype.card V) A.card) x) =
      (Fintype.card V : ℝ) / 2 := by rw [sum_upperVector, hmassP]
  have hid := weighted_cost_identity G A hA (halfP (Fintype.card V) A.card)
    (halfR (Fintype.card V) A.card) hpr
  have hmin := one_le_weighted_average
    (FractionalRounding.edgeCost G (lowerVector A (halfR (Fintype.card V) A.card)))
    (FractionalRounding.edgeCost G (upperVector A (halfP (Fintype.card V) A.card)))
    (halfP (Fintype.card V) A.card) (halfR (Fintype.card V) A.card) hp0 hr0 hpr
  rw [hid] at hmin
  rcases hmin with h | h
  · exact ⟨_, Or.inl rfl, hcubeR, hsumR, h⟩
  · exact ⟨_, Or.inr rfl, hcubeP, hsumP, h⟩

/-- Rounding gives a genuine floor half with no larger cost. -/
theorem independent_half_cost_bound (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V))
    (hn : 0 < Fintype.card V) (ha : 2 * A.card ≤ Fintype.card V) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      ((G.induce S).edgeSet.ncard : ℝ) ≤
        halfP (Fintype.card V) A.card * halfR (Fintype.card V) A.card *
          (G.edgeSet.ncard : ℝ) := by
  obtain ⟨f, _, hf, hsum, hcost⟩ := independent_fractional_half G A hA hn ha
  obtain ⟨s, hs, hc⟩ := FractionalRounding.exists_half_set_cost_le G f hf hsum
  exact ⟨(s : Set V), by simpa using hs, hc.trans hcost⟩

/-- The cost bound with denominators cleared.  This is the degree-sensitive
estimate when `A` is a neighborhood. -/
theorem independent_half_mul_bound (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V))
    (hn : 0 < Fintype.card V) (ha : 2 * A.card ≤ Fintype.card V) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      4 * (Fintype.card V - A.card) ^ 2 * (G.induce S).edgeSet.ncard ≤
        Fintype.card V * (Fintype.card V - 2 * A.card) * G.edgeSet.ncard := by
  obtain ⟨S, hS, hcost⟩ := independent_half_cost_bound G A hA hn ha
  refine ⟨S, hS, ?_⟩
  have hnr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have har : (2 : ℝ) * A.card ≤ Fintype.card V := by exact_mod_cast ha
  have ha0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hden : (0 : ℝ) < Fintype.card V - A.card := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcost
    (show (0 : ℝ) ≤ 4 * ((Fintype.card V : ℝ) - A.card) ^ 2 by positivity)
  have hid : 4 * ((Fintype.card V : ℝ) - A.card) ^ 2 *
        (halfP (Fintype.card V) A.card * halfR (Fintype.card V) A.card *
          (G.edgeSet.ncard : ℝ)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 2 * A.card) *
        (G.edgeSet.ncard : ℝ) := by
    unfold halfP halfR
    field_simp
    ring
  rw [hid] at hmul
  have hcard : A.card ≤ Fintype.card V := by omega
  have hreal : (4 : ℝ) * ((Fintype.card V - A.card : ℕ) : ℝ) ^ 2 *
        ((G.induce S).edgeSet.ncard : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V - 2 * A.card : ℕ) : ℝ) *
        (G.edgeSet.ncard : ℝ) := by
    rw [Nat.cast_sub hcard, Nat.cast_sub ha, Nat.cast_mul, Nat.cast_ofNat]
    exact hmul
  exact_mod_cast hreal

/-- Any independent set containing at least a floor half has an independent
subset of exactly that size. -/
theorem independent_subset_floor_half (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (ha : Fintype.card V / 2 ≤ A.card) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      (G.induce S).edgeSet.ncard = 0 := by
  classical
  obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq ha
  have hSind : G.IsIndepSet (s : Set V) :=
    Set.Pairwise.mono (by simpa using hsub) hA
  have hbot : G.induce (s : Set V) = ⊥ := by
    rw [SimpleGraph.eq_bot_iff_forall_not_adj]
    intro u v huv
    have huv' : G.Adj u.val v.val := SimpleGraph.induce_adj.mp huv
    exact hSind u.property v.property huv'.ne huv'
  refine ⟨(s : Set V), by simpa using hs, ?_⟩
  simp [hbot]

/-- Maximum degree, using classical decidability, with value zero on an empty
vertex type. -/
noncomputable def maximumDegree (G : SimpleGraph V) : ℕ := by
  classical
  exact G.maxDegree

/-- The maximum degree is at least the average degree, in a form that also
covers an empty vertex type. -/
theorem twice_edges_le_card_mul_maximumDegree (G : SimpleGraph V) :
    2 * G.edgeSet.ncard ≤ Fintype.card V * maximumDegree G := by
  classical
  have hsum : (∑ v, G.degree v) ≤ ∑ _v : V, G.maxDegree := by
    apply Finset.sum_le_sum
    intro v hv
    exact G.degree_le_maxDegree v
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  simpa [G.sum_degrees_eq_twice_card_edges, he, maximumDegree] using hsum

/-- A maximum-degree neighborhood is independent in a triangle-free graph. -/
theorem exists_maximum_degree_neighborhood (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hn : 0 < Fintype.card V) :
    ∃ (v : V) (A : Finset V), (A : Set V) = G.neighborSet v ∧
      A.card = maximumDegree G ∧ G.IsIndepSet (A : Set V) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let A := G.neighborFinset v
  have hco : (A : Set V) = G.neighborSet v := SimpleGraph.coe_neighborFinset G v
  have hcard : A.card = maximumDegree G := by
    dsimp [A, maximumDegree]
    exact hv.symm
  have hA : G.IsIndepSet (A : Set V) := by
    rw [hco]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  exact ⟨v, A, hco, hcard, hA⟩

/-- When the maximum-degree neighborhood is no larger than half, the actual
floor half has at most `p*r*m` edges for the explicit values of `p` and `r`. -/
theorem exists_floor_half_pr_bound_of_maximum_degree (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hsmall : 2 * maximumDegree G ≤ Fintype.card V) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      ((G.induce S).edgeSet.ncard : ℝ) ≤
        halfP (Fintype.card V) (maximumDegree G) *
        halfR (Fintype.card V) (maximumDegree G) * (G.edgeSet.ncard : ℝ) := by
  obtain ⟨_, A, _, hcard, hA⟩ := exists_maximum_degree_neighborhood G hfree hn
  have ha : 2 * A.card ≤ Fintype.card V := by simpa [hcard] using hsmall
  obtain ⟨S, hS, hcost⟩ := independent_half_cost_bound G A hA hn ha
  exact ⟨S, hS, by simpa [hcard] using hcost⟩

/-- A triangle-free graph has a floor half satisfying the sharp max-degree
bound from the two fractional half-vectors.  If maximum degree is at least
`⌊n/2⌋`, the chosen set is independent, including for odd `n`. -/
theorem exists_floor_half_maximum_degree_bound (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      (Fintype.card V / 2 ≤ maximumDegree G → (G.induce S).edgeSet.ncard = 0) ∧
      4 * (Fintype.card V - maximumDegree G) ^ 2 * (G.induce S).edgeSet.ncard ≤
        Fintype.card V * (Fintype.card V - 2 * maximumDegree G) * G.edgeSet.ncard := by
  classical
  by_cases hn : Fintype.card V = 0
  · have hz : G.induce (∅ : Set V) = ⊥ := Subsingleton.elim _ _
    refine ⟨∅, by simp [hn], ?_, ?_⟩
    · intro _
      simp [hz]
    · simp [hz]
  · obtain ⟨_, A, _, hcard, hA⟩ :=
      exists_maximum_degree_neighborhood G hfree (Nat.pos_of_ne_zero hn)
    by_cases hlarge : Fintype.card V / 2 ≤ maximumDegree G
    · have ha : Fintype.card V / 2 ≤ A.card := by rw [hcard]; omega
      obtain ⟨S, hS, hzero⟩ := independent_subset_floor_half G A hA ha
      refine ⟨S, hS, fun _ => hzero, ?_⟩
      simp [hzero]
    · have ha : 2 * A.card ≤ Fintype.card V := by rw [hcard]; omega
      obtain ⟨S, hS, hbound⟩ :=
        independent_half_mul_bound G A hA (Nat.pos_of_ne_zero hn) ha
      refine ⟨S, hS, by omega, ?_⟩
      simpa [hcard] using hbound

/-- If the maximum degree reaches the floor-half size, there is an independent
floor half.  This includes the high-degree branch and handles odd orders. -/
theorem exists_independent_floor_half_of_large_degree (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hlarge : Fintype.card V / 2 ≤ maximumDegree G) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧ (G.induce S).edgeSet.ncard = 0 := by
  obtain ⟨S, hS, hzero, _⟩ := exists_floor_half_maximum_degree_bound G hfree
  exact ⟨S, hS, hzero hlarge⟩

/-- A directly checkable degree-sensitive sufficient condition for a sparse
half.  This can apply beyond the density-only ranges when the maximum degree
is substantially larger than the average degree. -/
theorem exists_sparse_floor_half_of_degree_criterion (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hcriterion : 50 * (Fintype.card V *
        (Fintype.card V - 2 * maximumDegree G) * G.edgeSet.ncard) ≤
      (4 * (Fintype.card V - maximumDegree G) ^ 2) * Fintype.card V ^ 2) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hS, hlarge, hbound⟩ := exists_floor_half_maximum_degree_bound G hfree
  refine ⟨S, hS, ?_⟩
  by_cases hbig : Fintype.card V / 2 ≤ maximumDegree G
  · simp [hlarge hbig]
  · have hdiff : 0 < Fintype.card V - maximumDegree G := by omega
    have hcoef : 0 < 4 * (Fintype.card V - maximumDegree G) ^ 2 := by positivity
    apply Nat.le_of_mul_le_mul_left ?_ hcoef
    calc
      (4 * (Fintype.card V - maximumDegree G) ^ 2) *
          (50 * (G.induce S).edgeSet.ncard) =
        50 * (4 * (Fintype.card V - maximumDegree G) ^ 2 *
          (G.induce S).edgeSet.ncard) := by ring
      _ ≤ 50 * (Fintype.card V * (Fintype.card V - 2 * maximumDegree G) *
          G.edgeSet.ncard) := Nat.mul_le_mul_left 50 hbound
      _ ≤ (4 * (Fintype.card V - maximumDegree G) ^ 2) * Fintype.card V ^ 2 :=
        hcriterion

/-- Analytic transfer from a degree `a` to the average-degree lower bound
`2m/n`, with all denominators cleared. -/
theorem average_degree_transfer {n a m e : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (hm : 0 ≤ m) (hsmall : 2 * a < n) (hdeg : 2 * m ≤ n * a)
    (hbound : 4 * (n - a) ^ 2 * e ≤ n * (n - 2 * a) * m) :
    4 * (n ^ 2 - 2 * m) ^ 2 * e ≤ n ^ 2 * (n ^ 2 - 4 * m) * m := by
  have h4m : 4 * m < n ^ 2 := by
    have h := mul_lt_mul_of_pos_left hsmall hn
    nlinarith
  have hden : 0 < n - a := by linarith
  have hgap : 0 ≤ n * (n * a - 2 * m) * (a * (n ^ 2 - 4 * m) + 2 * m * n) := by
    have h₁ : 0 ≤ n * a - 2 * m := by linarith
    have h₂ : 0 ≤ n ^ 2 - 4 * m := by linarith
    positivity
  have hratio : n * (n - 2 * a) * (n ^ 2 - 2 * m) ^ 2 ≤
      n ^ 2 * (n ^ 2 - 4 * m) * (n - a) ^ 2 := by
    nlinarith only [hgap]
  apply le_of_mul_le_mul_left ?_ (sq_pos_of_pos hden)
  calc
    (n - a) ^ 2 * (4 * (n ^ 2 - 2 * m) ^ 2 * e) =
        (4 * (n - a) ^ 2 * e) * (n ^ 2 - 2 * m) ^ 2 := by ring
    _ ≤ (n * (n - 2 * a) * m) * (n ^ 2 - 2 * m) ^ 2 :=
      mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    _ = (n * (n - 2 * a) * (n ^ 2 - 2 * m) ^ 2) * m := by ring
    _ ≤ (n ^ 2 * (n ^ 2 - 4 * m) * (n - a) ^ 2) * m :=
      mul_le_mul_of_nonneg_right hratio hm
    _ = (n - a) ^ 2 * (n ^ 2 * (n ^ 2 - 4 * m) * m) := by ring

/-- A degree-free polynomial form of the bound: for `n = |V|`, `m = |E|`,
there is a floor half with `4(n²-2m)² e(S) ≤ n²(n²-4m)m`.
Natural subtraction makes this statement meaningful even for the empty graph;
the high-maximum-degree branch yields an independent half. -/
theorem exists_floor_half_edge_bound (G : SimpleGraph V) (hfree : G.CliqueFree 3) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      (Fintype.card V / 2 ≤ maximumDegree G → (G.induce S).edgeSet.ncard = 0) ∧
      4 * (Fintype.card V ^ 2 - 2 * G.edgeSet.ncard) ^ 2 *
          (G.induce S).edgeSet.ncard ≤
        Fintype.card V ^ 2 * (Fintype.card V ^ 2 - 4 * G.edgeSet.ncard) *
          G.edgeSet.ncard := by
  obtain ⟨S, hS, hlarge, hbound⟩ := exists_floor_half_maximum_degree_bound G hfree
  refine ⟨S, hS, hlarge, ?_⟩
  by_cases hbig : Fintype.card V / 2 ≤ maximumDegree G
  · have hzero := hlarge hbig
    simp [hzero]
  · have hn : 0 < Fintype.card V := by omega
    have hsmall : 2 * maximumDegree G < Fintype.card V := by omega
    have hdeg := twice_edges_le_card_mul_maximumDegree G
    have h4m : 4 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 := by
      have hprod := Nat.mul_le_mul_left (Fintype.card V) (le_of_lt hsmall)
      nlinarith
    have h2m : 2 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 := by omega
    have hcard : maximumDegree G ≤ Fintype.card V := by omega
    have hboundR : (4 : ℝ) * ((Fintype.card V : ℝ) - maximumDegree G) ^ 2 *
          ((G.induce S).edgeSet.ncard : ℝ) ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 2 * maximumDegree G) *
          (G.edgeSet.ncard : ℝ) := by
      have h : (4 : ℝ) * ((Fintype.card V - maximumDegree G : ℕ) : ℝ) ^ 2 *
            ((G.induce S).edgeSet.ncard : ℝ) ≤
          (Fintype.card V : ℝ) *
            ((Fintype.card V - 2 * maximumDegree G : ℕ) : ℝ) *
            (G.edgeSet.ncard : ℝ) := by exact_mod_cast hbound
      rw [Nat.cast_sub hcard, Nat.cast_sub (le_of_lt hsmall), Nat.cast_mul,
        Nat.cast_ofNat] at h
      exact h
    have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have hsmallR : (2 : ℝ) * maximumDegree G < Fintype.card V := by exact_mod_cast hsmall
    have hdegR : (2 : ℝ) * G.edgeSet.ncard ≤
        (Fintype.card V : ℝ) * maximumDegree G := by exact_mod_cast hdeg
    have hreal := average_degree_transfer hnR (Nat.cast_nonneg (maximumDegree G))
      (Nat.cast_nonneg G.edgeSet.ncard) hsmallR hdegR hboundR
    have hcast : (4 : ℝ) * ((Fintype.card V ^ 2 - 2 * G.edgeSet.ncard : ℕ) : ℝ) ^ 2 *
          ((G.induce S).edgeSet.ncard : ℝ) ≤
        (Fintype.card V : ℝ) ^ 2 *
          ((Fintype.card V ^ 2 - 4 * G.edgeSet.ncard : ℕ) : ℝ) *
          (G.edgeSet.ncard : ℝ) := by
      rw [Nat.cast_sub h2m, Nat.cast_sub h4m]
      push_cast
      exact hreal
    exact_mod_cast hcast

/-- The elementary polynomial behind both density ranges.  The difference
between the two sides factors as `(n² - 12m) * (4n² - 18m)`. -/
theorem sparse_density_calculus {n m e : ℝ} (hden : 2 * m < n ^ 2)
    (hdensity : 12 * m ≤ n ^ 2 ∨ 2 * n ^ 2 ≤ 9 * m)
    (hbound : 4 * (n ^ 2 - 2 * m) ^ 2 * e ≤ n ^ 2 * (n ^ 2 - 4 * m) * m) :
    50 * e ≤ n ^ 2 := by
  have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
  have hgap : 0 ≤ (n ^ 2 - 12 * m) * (4 * n ^ 2 - 18 * m) := by
    rcases hdensity with h | h
    · have h₁ : 0 ≤ n ^ 2 - 12 * m := by linarith
      have h₂ : 0 ≤ 4 * n ^ 2 - 18 * m := by nlinarith
      exact mul_nonneg h₁ h₂
    · have h₁ : n ^ 2 - 12 * m ≤ 0 := by nlinarith
      have h₂ : 4 * n ^ 2 - 18 * m ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos h₁ h₂
  have hcompare : 50 * (n ^ 2 - 4 * m) * m ≤ 4 * (n ^ 2 - 2 * m) ^ 2 := by
    nlinarith only [hgap]
  have hpos : 0 < 4 * (n ^ 2 - 2 * m) ^ 2 := by
    have h : 0 < n ^ 2 - 2 * m := by linarith
    positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    (4 * (n ^ 2 - 2 * m) ^ 2) * (50 * e) =
        50 * (4 * (n ^ 2 - 2 * m) ^ 2 * e) := by ring
    _ ≤ 50 * (n ^ 2 * (n ^ 2 - 4 * m) * m) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = n ^ 2 * (50 * (n ^ 2 - 4 * m) * m) := by ring
    _ ≤ n ^ 2 * (4 * (n ^ 2 - 2 * m) ^ 2) :=
      mul_le_mul_of_nonneg_left hcompare hn2
    _ = (4 * (n ^ 2 - 2 * m) ^ 2) * n ^ 2 := by ring

/-- Both density regimes supplied by the degree-sensitive bound.  In
particular, `12m ≤ n²` is a sparse-half branch, and so is `2n² ≤ 9m`. -/
theorem exists_sparse_floor_half_of_density_ranges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdensity : 12 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 ∨
      2 * Fintype.card V ^ 2 ≤ 9 * G.edgeSet.ncard) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hS, hlarge, hbound⟩ := exists_floor_half_edge_bound G hfree
  refine ⟨S, hS, ?_⟩
  by_cases hbig : Fintype.card V / 2 ≤ maximumDegree G
  · have hzero := hlarge hbig
    simp [hzero]
  · have hn : 0 < Fintype.card V := by omega
    have hsmall : 2 * maximumDegree G < Fintype.card V := by omega
    have hdeg := twice_edges_le_card_mul_maximumDegree G
    have h4m : 4 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 := by
      have hprod := Nat.mul_le_mul_left (Fintype.card V) (le_of_lt hsmall)
      nlinarith
    have h2m : 2 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 := by omega
    have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have h4mR : (4 : ℝ) * G.edgeSet.ncard ≤ (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast h4m
    have h2mR : (2 : ℝ) * G.edgeSet.ncard < (Fintype.card V : ℝ) ^ 2 := by
      have hn2 := sq_pos_of_pos hnR
      nlinarith
    have hdensityR : (12 : ℝ) * G.edgeSet.ncard ≤ (Fintype.card V : ℝ) ^ 2 ∨
        2 * (Fintype.card V : ℝ) ^ 2 ≤ 9 * G.edgeSet.ncard := by
      rcases hdensity with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have hboundR : (4 : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 2 * G.edgeSet.ncard) ^ 2 *
          ((G.induce S).edgeSet.ncard : ℝ) ≤
        (Fintype.card V : ℝ) ^ 2 *
          ((Fintype.card V : ℝ) ^ 2 - 4 * G.edgeSet.ncard) *
          (G.edgeSet.ncard : ℝ) := by
      have h : (4 : ℝ) *
            ((Fintype.card V ^ 2 - 2 * G.edgeSet.ncard : ℕ) : ℝ) ^ 2 *
            ((G.induce S).edgeSet.ncard : ℝ) ≤
          (Fintype.card V : ℝ) ^ 2 *
            ((Fintype.card V ^ 2 - 4 * G.edgeSet.ncard : ℕ) : ℝ) *
            (G.edgeSet.ncard : ℝ) := by exact_mod_cast hbound
      rw [Nat.cast_sub h2m, Nat.cast_sub h4m] at h
      push_cast at h
      exact h
    have hresult := sparse_density_calculus h2mR hdensityR hboundR
    exact_mod_cast hresult

/-- The requested low-density branch: triangle-free graphs with `12m ≤ n²`
have a set of exactly `⌊n/2⌋` vertices inducing at most `n²/50` edges. -/
theorem exists_sparse_floor_half_of_low_density (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hdensity : 12 * G.edgeSet.ncard ≤ Fintype.card V ^ 2) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 :=
  exists_sparse_floor_half_of_density_ranges G hfree (Or.inl hdensity)

/-- A second, high-density regime from the same factorization. -/
theorem exists_sparse_floor_half_of_high_density (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hdensity : 2 * Fintype.card V ^ 2 ≤ 9 * G.edgeSet.ncard) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 :=
  exists_sparse_floor_half_of_density_ranges G hfree (Or.inr hdensity)

/-- Therefore the floor-half density hypothesis cannot hold in either range. -/
theorem not_floor_half_dense_of_density_ranges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdensity : 12 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 ∨
      2 * Fintype.card V ^ 2 ≤ 9 * G.edgeSet.ncard) :
    ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) := by
  obtain ⟨S, hS, hcost⟩ := exists_sparse_floor_half_of_density_ranges G hfree hdensity
  intro hdense
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have h := hdense S hsize
  omega

/-- In particular, the floor-half dense hypothesis fails under `12m ≤ n²`. -/
theorem not_floor_half_dense_of_low_density (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hdensity : 12 * G.edgeSet.ncard ≤ Fintype.card V ^ 2) :
    ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :=
  not_floor_half_dense_of_density_ranges G hfree (Or.inl hdensity)

/-- Restatement in the shape of the original conclusion: either density range,
together with the floor-half hypothesis, forces a triangle. -/
theorem triangle_of_floor_half_dense_of_density_ranges (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hdensity : 12 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 ∨
      2 * Fintype.card V ^ 2 ≤ 9 * G.edgeSet.ncard) :
    ¬ G.CliqueFree 3 := by
  intro hfree
  exact not_floor_half_dense_of_density_ranges G hfree hdensity hdense

/-- Any triangle-free graph satisfying the floor-half density hypothesis must
have edge density strictly between `1/12` and `2/9`. -/
theorem density_interval_of_floor_half_dense (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard ∧
      9 * G.edgeSet.ncard < 2 * Fintype.card V ^ 2 := by
  constructor
  · by_contra h
    have hden : 12 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 := by omega
    exact not_floor_half_dense_of_density_ranges G hfree (Or.inl hden) hdense
  · by_contra h
    have hden : 2 * Fintype.card V ^ 2 ≤ 9 * G.edgeSet.ncard := by omega
    exact not_floor_half_dense_of_density_ranges G hfree (Or.inr hden) hdense

end Erdos128MaxDegree

#print axioms Erdos128MaxDegree.weighted_cost_identity
#print axioms Erdos128MaxDegree.independent_fractional_half
#print axioms Erdos128MaxDegree.independent_half_cost_bound
#print axioms Erdos128MaxDegree.twice_edges_le_card_mul_maximumDegree
#print axioms Erdos128MaxDegree.exists_maximum_degree_neighborhood
#print axioms Erdos128MaxDegree.exists_floor_half_pr_bound_of_maximum_degree
#print axioms Erdos128MaxDegree.exists_floor_half_maximum_degree_bound
#print axioms Erdos128MaxDegree.exists_independent_floor_half_of_large_degree
#print axioms Erdos128MaxDegree.exists_sparse_floor_half_of_degree_criterion
#print axioms Erdos128MaxDegree.exists_floor_half_edge_bound
#print axioms Erdos128MaxDegree.exists_sparse_floor_half_of_low_density
#print axioms Erdos128MaxDegree.exists_sparse_floor_half_of_high_density
#print axioms Erdos128MaxDegree.not_floor_half_dense_of_density_ranges
#print axioms Erdos128MaxDegree.not_floor_half_dense_of_low_density
#print axioms Erdos128MaxDegree.triangle_of_floor_half_dense_of_density_ranges
#print axioms Erdos128MaxDegree.density_interval_of_floor_half_dense
