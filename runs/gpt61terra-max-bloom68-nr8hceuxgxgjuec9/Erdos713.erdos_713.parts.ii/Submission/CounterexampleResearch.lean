import Mathlib

/-!
# Research on the Erdős 713 specification

This file is independent of `Submission.Spec`: in particular, it does not use either
of the admitted declarations there.  It establishes some constraints on a putative
irrational-exponent witness and checks a small nondegenerate graph.

## Further mathematical reduction (not formalized below)

An irrational witness must in fact have at least six vertices. More generally, no
bipartite forbidden graph with a bipartition side of size at most two can witness it.
For a forest `F` on `q ≥ 2` vertices, `ex(n,F) ≤ (q-2)n`: delete vertices of degree at
most `q-2`; if any graph remains, it has minimum degree at least `q-1`, so the forest
embeds greedily in a parent-before-child order. Thus an equivalent power with exponent
at least one has exponent one.

If a bipartite graph `H` with a side of size at most two contains a cycle, that cycle
is a `C₄` and `H` is a (non-induced) subgraph of `K₂,ₛ`, for fixed `s ≤ q`. Consequently
`ex(n,C₄) ≤ ex(n,H) ≤ ex(n,K₂,ₛ)`. Counting pairs of neighbors and using Cauchy–Schwarz
gives the upper bound `O(n^(3/2))`. For the lower bound, over `Fₚ` take the incidence
graph of the `p²` points `(x,y)` and `p²` lines `y=mx+b`; it has `p³` edges and no
`C₄`, since distinct lines meet in at most one point. Bertrand's postulate supplies
`p = Θ(√n)` with `2p² ≤ n`, and isolated vertices pad to `n`. Hence
`ex(n,C₄) = Ω(n^(3/2))`. Any equivalent power for `H` must therefore have exponent
`3/2`; the Θ-bound alone does not establish an asymptotic constant. A bipartition of
a graph with at most five vertices has a side of size at most two. This reduction is
an ordinary mathematical argument, not a Lean declaration or an assumption used by
any proof below.

Likewise, `H ⊑ K_{q,q}` for every bipartite `H` on `q ≥ 1` vertices. The standard
Kővári–Sós–Turán bound gives `ex(n,H) = O(n^(2-1/q))`; thus any positive-coefficient
power equivalence has `α ≤ 2-1/q < 2`. This upper-endpoint observation is not
formalized below; the lower bound `α ≥ 1` is formalized as
`positive_power_exponent_at_least_one`.
-/

open Filter SimpleGraph Asymptotics Topology
open scoped BigOperators

namespace Erdos713Research

open scoped Classical in
/-- A prospective witness needs at least three vertices, even without bipartiteness. -/
theorem at_least_three_vertices (q : ℕ) (G : SimpleGraph (Fin q))
    (h : 2 ≤ G.edgeFinset.card) : 3 ≤ q := by
  classical
  have hbound : G.edgeFinset.card ≤ q.choose 2 := by
    simpa using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  by_contra hn
  have hn' : q < 3 := Nat.lt_of_not_ge hn
  have hc : q.choose 2 ≤ 1 := by
    interval_cases q <;> norm_num
  omega

/-- The eventual denominator in the specification is strictly positive. -/
theorem normalizer_eventually_pos (α c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 0 < c * (n : ℝ) ^ α := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact mul_pos hc (Real.rpow_pos_of_pos hn' α)

/-- Thus `IsEquivalent` really means convergence of the usual ratio to one. -/
theorem equivalent_iff_ratio (f : ℕ → ℝ) (α c : ℝ) (hc : 0 < c) :
    Asymptotics.IsEquivalent atTop f (fun n => c * (n : ℝ) ^ α) ↔
      Tendsto (fun n => f n / (c * (n : ℝ) ^ α)) atTop (𝓝 1) := by
  exact Asymptotics.isEquivalent_iff_tendsto_one
    ((normalizer_eventually_pos α c hc).mono fun _ h => ne_of_gt h)

open scoped Classical in
/-- With an edgeless forbidden graph, the finite supremum is empty once there are
at least as many host vertices as forbidden vertices, and so the extremal number is zero. -/
theorem edgeless_extremal_zero (q n : ℕ) (hqn : q ≤ n) :
    extremalNumber n (⊥ : SimpleGraph (Fin q)) = 0 := by
  classical
  unfold extremalNumber
  apply Finset.sup_eq_zero.mpr
  intro X hX
  have hfree : (⊥ : SimpleGraph (Fin q)).Free X := (Finset.mem_filter.mp hX).2
  have hcopy : (⊥ : SimpleGraph (Fin q)) ⊑ X :=
    SimpleGraph.bot_isContained_iff_card_le.mpr (by simpa using hqn)
  exact (hfree hcopy).elim

open scoped Classical in
/-- Consequently an edgeless forbidden graph cannot exploit the zero-supremum convention
when the coefficient is positive. -/
theorem edgeless_not_equivalent (q : ℕ) (a c : ℝ) (hc : 0 < c) :
    ¬ Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (⊥ : SimpleGraph (Fin q)) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) := by
  intro heq
  have hpos := heq.eventually_pos (normalizer_eventually_pos a c hc)
  obtain ⟨n, hpositive, hn⟩ := (hpos.and (eventually_ge_atTop q)).exists
  have hzero := edgeless_extremal_zero q n hn
  simp [hzero] at hpositive

open scoped Classical in
/-- When there are enough host vertices, every host with an edge contains every
forbidden graph with at most one edge, including its isolated vertices. -/
theorem at_most_one_edge_contained (q n : ℕ) (H : SimpleGraph (Fin q))
    (X : SimpleGraph (Fin n)) (hqn : q ≤ n) (hH : H.edgeFinset.card ≤ 1)
    (hX : X ≠ ⊥) : H ⊑ X := by
  classical
  by_cases hbot : H = ⊥
  · subst H
    exact SimpleGraph.bot_isContained_iff_card_le.mpr (by simpa using hqn)
  obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hbot
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hX
  let e : Fin q ↪ Fin n := Fin.castLEEmb hqn
  let f : Fin 2 → Fin n := ![e u, e v]
  let g : Fin 2 → Fin n := ![a, b]
  have huvne : e u ≠ e v := fun h => huv.ne (e.injective h)
  have habne : a ≠ b := hab.ne
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let emb : Fin q ↪ Fin n := e.trans σ.toEmbedding
  have hu : emb u = a := by simpa [emb, f, g] using hσ 0
  have hv : emb v = b := by simpa [emb, f, g] using hσ 1
  let hom : H →g X := {
    toFun := emb
    map_rel' := by
      intro x y hxy
      have hedges : s(x, y) = s(u, v) :=
        Finset.card_le_one.mp hH _ (by simpa using hxy) _ (by simpa using huv)
      rcases Sym2.eq_iff.mp hedges with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [hu, hv] using hab
      · simpa only [hu, hv] using hab.symm
  }
  exact ⟨⟨hom, emb.injective⟩⟩

open scoped Classical in
/-- A forbidden graph with at most one edge has extremal number zero once `n ≥ q`.
In the one-edge case the edgeless host is feasible; in the zero-edge case the supremum
is over an empty set. -/
theorem at_most_one_edge_extremal_zero (q n : ℕ) (H : SimpleGraph (Fin q))
    (hqn : q ≤ n) (hH : H.edgeFinset.card ≤ 1) : extremalNumber n H = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  have hupper := (extremalNumber_le_iff (V := Fin n) H 0).2 (by
    intro X _ hfree
    have hX : X = ⊥ := by
      by_contra hX
      exact hfree (at_most_one_edge_contained q n H X hqn hH hX)
    have hX0 : X.edgeFinset = ∅ := SimpleGraph.edgeFinset_eq_empty.mpr hX
    rw [hX0]
    simp)
  simpa using hupper

open scoped Classical in
/-- Under the positive-coefficient asymptotic hypothesis, the specification's
at-least-two-edges hypothesis is automatic. -/
theorem equivalent_forces_two_edges (q : ℕ) (H : SimpleGraph (Fin q)) (a c : ℝ)
    (hc : 0 < c) (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ a)) :
    2 ≤ H.edgeFinset.card := by
  by_contra hH
  have hH' : H.edgeFinset.card ≤ 1 := by omega
  have hpos := heq.eventually_pos (normalizer_eventually_pos a c hc)
  obtain ⟨n, hpositive, hn⟩ := (hpos.and (eventually_ge_atTop q)).exists
  have hzero := at_most_one_edge_extremal_zero q n H hn hH'
  simp [hzero] at hpositive

open scoped Classical in
/-- If the forbidden graph has at least two edges, the one-edge host is free. -/
theorem two_edges_extremal_positive (q n : ℕ) (H : SimpleGraph (Fin q))
    (hH : 2 ≤ H.edgeFinset.card) (hn : 2 ≤ n) : 0 < extremalNumber n H := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  have hcard : (SimpleGraph.edge a b).edgeFinset.card = 1 := by
    have hset : (SimpleGraph.edge a b).edgeFinset = {s(a, b)} := by
      ext e
      simp [SimpleGraph.edgeSet_edge_of_ne hab]
    simp [hset]
  have hfree : H.Free (SimpleGraph.edge a b) := by
    intro ⟨f⟩
    have hle : H.edgeFinset.card ≤ (SimpleGraph.edge a b).edgeFinset.card := by
      simpa only [SimpleGraph.edgeFinset_card] using Fintype.card_le_of_embedding f.mapEdgeSet
    omega
  have h : 0 < extremalNumber (Fintype.card (Fin n)) H := by
    apply (lt_extremalNumber_iff (V := Fin n) H 0).mpr
    refine ⟨SimpleGraph.edge a b, inferInstance, hfree, ?_⟩
    refine Finset.card_pos.mpr ⟨s(a, b), ?_⟩
    simp [hab]
  simpa using h

open scoped Classical in
/-- Conversely, the two-edge hypothesis forces any asymptotic power coefficient to be
positive; thus either nondegeneracy condition is sufficient in the presence of equivalence. -/
theorem two_edges_equivalent_forces_positive_coefficient (q : ℕ) (H : SimpleGraph (Fin q))
    (hH : 2 ≤ H.edgeFinset.card) (a c : ℝ)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ a)) : 0 < c := by
  by_contra hc
  have hc' : c ≤ 0 := le_of_not_gt hc
  rcases lt_or_eq_of_le hc' with hneg | rfl
  · have hnegpow : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a < 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hn' a)
    have hnegex := heq.eventually_neg hnegpow
    obtain ⟨n, hn⟩ := hnegex.exists
    have hnonneg : (0 : ℝ) ≤ extremalNumber n H := by positivity
    linarith
  · have heq0 : Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n H : ℝ)) (0 : ℕ → ℝ) := by
      convert heq using 1
      ext n
      simp
    have hzero := Asymptotics.isEquivalent_zero_iff_eventually_zero.mp heq0
    obtain ⟨n, hz, hn⟩ := (hzero.and (eventually_ge_atTop 2)).exists
    have hpos := two_edges_extremal_positive q n H hH hn
    change (extremalNumber n H : ℝ) = 0 at hz
    have hzero_nat : extremalNumber n H = 0 := by exact_mod_cast hz
    omega

open scoped Classical in
/-- Given the equivalence itself, positive coefficient and at least two forbidden
edges are equivalent. Removing either one of these two assumptions is harmless,
but removing both allows the zero-coefficient degeneracy below. -/
theorem nondegeneracy_conditions_equivalent (q : ℕ) (H : SimpleGraph (Fin q)) (a c : ℝ)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ a)) :
    0 < c ↔ 2 ≤ H.edgeFinset.card := by
  exact ⟨fun hc => equivalent_forces_two_edges q H a c hc heq,
    fun hH => two_edges_equivalent_forces_positive_coefficient q H hH a c heq⟩

/-- There are indeed irrational reals in the exponent interval; this is not where a
putative counterexample fails. -/
theorem sqrt_two_candidate : Real.sqrt 2 ∈ Set.Ico (1 : ℝ) 2 ∧ Irrational (Real.sqrt 2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  exact ⟨⟨by nlinarith, by nlinarith⟩, irrational_sqrt_two⟩

open scoped Classical in
/-- Removing both nondegeneracy conditions really would create a spurious irrational
witness: the forbidden graph is empty, the coefficient is zero, and the exponent is √2.
This is *not* a counterexample to the actual specification. -/
theorem both_nondegeneracy_dropped_counterexample :
    (⊥ : SimpleGraph (Fin 0)).IsBipartite ∧
    Real.sqrt 2 ∈ Set.Ico (1 : ℝ) 2 ∧
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (⊥ : SimpleGraph (Fin 0)) : ℝ))
      (fun n : ℕ => (0 : ℝ) * (n : ℝ) ^ Real.sqrt 2) ∧
    Irrational (Real.sqrt 2) := by
  have hz : (fun n : ℕ => (extremalNumber n (⊥ : SimpleGraph (Fin 0)) : ℝ)) =ᶠ[atTop]
      (0 : ℕ → ℝ) := by
    filter_upwards with n
    change (extremalNumber n (⊥ : SimpleGraph (Fin 0)) : ℝ) = 0
    rw [edgeless_extremal_zero 0 n (Nat.zero_le n)]
    simp
  have heq0 : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (⊥ : SimpleGraph (Fin 0)) : ℝ)) (0 : ℕ → ℝ) :=
    Asymptotics.isEquivalent_zero_iff_eventually_zero.mpr hz
  refine ⟨SimpleGraph.Colorable.of_isEmpty 2, sqrt_two_candidate.1, ?_, sqrt_two_candidate.2⟩
  convert heq0 using 1
  ext n
  simp

local instance pathGraphAdjDecidable (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun _ _ => decidable_of_iff _ pathGraph_adj.symm

/-- The 3-vertex path satisfies the graph-theoretic hypotheses. -/
theorem path3_bipartite : (pathGraph 3).IsBipartite := by
  rw [← chromaticNumber_le_two_iff_isBipartite, chromaticNumber_pathGraph 3 (by decide)]

theorem path3_two_edges : (pathGraph 3).edgeFinset.card = 2 := by
  decide

/-- Two positive constant multiples of different powers cannot be equivalent. -/
theorem power_equivalent_not_lt {a b c d : ℝ} (hd : 0 < d) (hab : a < b) :
    ¬ Asymptotics.IsEquivalent atTop (fun n : ℕ => c * (n : ℝ) ^ a)
      (fun n : ℕ => d * (n : ℝ) ^ b) := by
  intro heq
  have hone : Tendsto (fun n : ℕ => (c * (n : ℝ) ^ a) / (d * (n : ℝ) ^ b))
      atTop (𝓝 1) := (equivalent_iff_ratio _ b d hd).mp heq
  have hneg : a - b = -(b - a) := by ring
  have hzero : Tendsto (fun n : ℕ => (c / d) * (n : ℝ) ^ (a - b)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [hneg, mul_zero, Function.comp_apply] using ht.const_mul (c / d)
  have hzero' : Tendsto (fun n : ℕ => (c * (n : ℝ) ^ a) / (d * (n : ℝ) ^ b))
      atTop (𝓝 0) := by
    apply hzero.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.rpow_sub hn']
    ring
  have := tendsto_nhds_unique hone hzero'
  norm_num at this

/-- In particular an asymptotic power exponent, when it exists, is unique. -/
theorem power_equivalent_exponents_eq {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => c * (n : ℝ) ^ a)
      (fun n : ℕ => d * (n : ℝ) ^ b)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact power_equivalent_not_lt hd hab heq
  · exact power_equivalent_not_lt hc hba heq.symm

/-- For any fixed sequence, the exponent in a positive power asymptotic is unique. -/
theorem sequence_power_exponent_unique (f : ℕ → ℝ) {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (ha : Asymptotics.IsEquivalent atTop f (fun n => c * (n : ℝ) ^ a))
    (hb : Asymptotics.IsEquivalent atTop f (fun n => d * (n : ℝ) ^ b)) : a = b :=
  power_equivalent_exponents_eq hc hd (ha.symm.trans hb)

/-- A graph without a 3-vertex path has at most one neighbor at each vertex. -/
theorem path3_free_neighbors_eq {V : Type*} (G : SimpleGraph V)
    (hfree : (pathGraph 3).Free G) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) : v = w := by
  classical
  by_contra hvw
  have huvne : u ≠ v := huv.ne
  have huwne : u ≠ w := huw.ne
  let f : Fin 3 → V := ![v, u, w]
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  let hfhom : pathGraph 3 →g G := {
    toFun := f
    map_rel' := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [f, pathGraph_adj, G.adj_comm]
  }
  exact hfree ⟨⟨hfhom, hfinj⟩⟩

theorem path3_free_degree_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : (pathGraph 3).Free G) (u : V) : G.degree u ≤ 1 := by
  rw [SimpleGraph.degree, Finset.card_le_one]
  intro v hv w hw
  exact path3_free_neighbors_eq G hfree (by simpa using hv) (by simpa using hw)

open scoped Classical in
/-- For the 3-vertex path the extremal number is at most half the number of vertices. -/
theorem extremal_path3_upper (n : ℕ) : 2 * extremalNumber n (pathGraph 3) ≤ n := by
  classical
  have hupper : extremalNumber n (pathGraph 3) ≤ n / 2 := by
    have h := (extremalNumber_le_iff (V := Fin n) (pathGraph 3) (n / 2)).2 (by
      intro G _ hfree
      have hsum : (∑ v : Fin n, G.degree v) ≤ n := by
        calc
          _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum (by
            intro v _
            exact path3_free_degree_le_one G hfree v)
          _ = n := by simp
      have hhand := G.sum_degrees_eq_twice_card_edges
      omega)
    simpa using h
  omega

/-- A nonnegative sequence bounded by a constant multiple of `n` cannot have a
strictly superlinear asymptotic power with positive coefficient. -/
theorem linear_growth_forces_unit_exponent (u : ℕ → ℝ) (K : ℝ) {a c : ℝ}
    (ha : 1 ≤ a) (hc : 0 < c) (hu0 : ∀ n, 0 ≤ u n)
    (hu : ∀ᶠ n in atTop, u n ≤ K * (n : ℝ))
    (heq : Asymptotics.IsEquivalent atTop u (fun n => c * (n : ℝ) ^ a)) : a = 1 := by
  by_contra hne
  have ha' : 1 < a := lt_of_le_of_ne ha (Ne.symm hne)
  have hneg : 1 - a = -(a - 1) := by ring
  have ht : Tendsto (fun n : ℕ => (K / c) * (n : ℝ) ^ (1 - a)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr ha')).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [hneg, mul_zero, Function.comp_apply] using hh.const_mul (K / c)
  have htop : Tendsto (fun n : ℕ => (K * (n : ℝ)) / (c * (n : ℝ) ^ a))
      atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.rpow_sub hn', Real.rpow_one]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hden := normalizer_eventually_pos a c hc
  have hz : Tendsto (fun n => u n / (c * (n : ℝ) ^ a)) atTop (𝓝 0) :=
    squeeze_zero'
      (hden.mono fun n hn => div_nonneg (hu0 n) hn.le)
      ((hden.and hu).mono fun _ ⟨hn, hbound⟩ => div_le_div_of_nonneg_right hbound hn.le) htop
  have ho := (equivalent_iff_ratio u a c hc).mp heq
  have := tendsto_nhds_unique ho hz
  norm_num at this

open scoped Classical in
/-- An irrational-exponent witness cannot have linearly bounded extremal numbers. -/
theorem irrational_exponent_not_linear {q : ℕ} (G : SimpleGraph (Fin q)) {a c : ℝ}
    (ha : 1 ≤ a) (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    ¬ Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ)) := by
  intro hbig
  obtain ⟨K, _, hK⟩ := hbig.exists_nonneg
  have hlinear : ∀ᶠ n : ℕ in atTop, (extremalNumber n G : ℝ) ≤ K * (n : ℝ) := by
    filter_upwards [hK.bound] with n hn
    simpa only [Real.norm_eq_abs, Nat.abs_cast] using hn
  have ha1 := linear_growth_forces_unit_exponent
    (fun n : ℕ => (extremalNumber n G : ℝ)) K ha hc (by intro n; positivity) hlinear heq
  subst a
  exact not_irrational_one hirr

open scoped Classical in
/-- The graph `pathGraph 3` cannot witness the disproof: its exponent is forced to one. -/
theorem path3_exponent_eq_one {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (pathGraph 3) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 1 := by
  apply linear_growth_forces_unit_exponent
    (fun n : ℕ => (extremalNumber n (pathGraph 3) : ℝ)) (1 / 2) ha hc
  · intro n
    positivity
  · filter_upwards with n
    have h : (2 : ℝ) * (extremalNumber n (pathGraph 3) : ℝ) ≤ n := by
      exact_mod_cast extremal_path3_upper n
    linarith
  · exact heq

/-- Any bipartite graph on three vertices is a (not necessarily induced) subgraph
of a 3-vertex path after permuting vertices. -/
theorem bipartite_fin3_contained_in_path3 (G : SimpleGraph (Fin 3))
    (hbip : G.IsBipartite) : G ⊑ pathGraph 3 := by
  classical
  obtain ⟨C⟩ := hbip
  have hs : C 0 = C 1 ∨ C 0 = C 2 ∨ C 1 = C 2 := by
    have h0 := (C 0).isLt
    have h1 := (C 1).isLt
    have h2 := (C 2).isLt
    have hsval : (C 0).val = (C 1).val ∨ (C 0).val = (C 2).val ∨
        (C 1).val = (C 2).val := by omega
    rcases hsval with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hs with hs | hs | hs
  · have h01 : ¬ G.Adj 0 1 := fun ha => C.valid ha hs
    have h10 : ¬ G.Adj 1 0 := fun ha => h01 ha.symm
    let f : Fin 3 → Fin 3 := ![0, 2, 1]
    have hi : Function.Injective f := by decide
    let hom : G →g pathGraph 3 := {
      toFun := f
      map_rel' := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [f, pathGraph_adj]
    }
    exact ⟨⟨hom, hi⟩⟩
  · have h02 : ¬ G.Adj 0 2 := fun ha => C.valid ha hs
    have h20 : ¬ G.Adj 2 0 := fun ha => h02 ha.symm
    let f : Fin 3 → Fin 3 := ![0, 1, 2]
    have hi : Function.Injective f := by decide
    let hom : G →g pathGraph 3 := {
      toFun := f
      map_rel' := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [f, pathGraph_adj]
    }
    exact ⟨⟨hom, hi⟩⟩
  · have h12 : ¬ G.Adj 1 2 := fun ha => C.valid ha hs
    have h21 : ¬ G.Adj 2 1 := fun ha => h12 ha.symm
    let f : Fin 3 → Fin 3 := ![1, 0, 2]
    have hi : Function.Injective f := by decide
    let hom : G →g pathGraph 3 := {
      toFun := f
      map_rel' := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [f, pathGraph_adj]
    }
    exact ⟨⟨hom, hi⟩⟩

open scoped Classical in
/-- No bipartite graph on three vertices can support an irrational exponent in the
specification. -/
theorem fin3_bipartite_exponent_eq_one (G : SimpleGraph (Fin 3))
    (hbip : G.IsBipartite) {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 1 := by
  apply linear_growth_forces_unit_exponent
    (fun n : ℕ => (extremalNumber n G : ℝ)) (1 / 2) ha hc
  · intro n
    positivity
  · filter_upwards with n
    have hle := (bipartite_fin3_contained_in_path3 G hbip).extremalNumber_le (n := n)
    have hnat : 2 * extremalNumber n G ≤ n := by
      have hp := extremal_path3_upper n
      omega
    have hreal : (2 : ℝ) * (extremalNumber n G : ℝ) ≤ n := by exact_mod_cast hnat
    linarith
  · exact heq

open scoped Classical in
/-- Any witness to the negation of the specification needs at least four vertices. -/
theorem irrational_witness_needs_four_vertices (q : ℕ) (G : SimpleGraph (Fin q))
    (hbip : G.IsBipartite) (hedges : 2 ≤ G.edgeFinset.card) {a c : ℝ}
    (ha : a ∈ Set.Ico 1 2) (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) : 4 ≤ q := by
  have hq : 3 ≤ q := at_least_three_vertices q G hedges
  by_contra hn
  have hq3 : q = 3 := by omega
  subst q
  have ha1 := fin3_bipartite_exponent_eq_one G hbip ha.1 hc heq
  subst a
  exact not_irrational_one hirr

/-- Conversely, a graph in which neighbors are unique contains no 3-vertex path. -/
theorem path3_free_of_unique_neighbors {V : Type*} (G : SimpleGraph V)
    (huniq : ∀ (u v w : V), G.Adj u v → G.Adj u w → v = w) :
    (pathGraph 3).Free G := by
  rintro ⟨f⟩
  have h10 : G.Adj (f 1) (f 0) := f.toHom.map_rel (by simp [pathGraph_adj])
  have h12 : G.Adj (f 1) (f 2) := f.toHom.map_rel (by simp [pathGraph_adj])
  have h02 : (0 : Fin 3) = 2 := f.injective (huniq (f 1) (f 0) (f 2) h10 h12)
  exact (by decide : (0 : Fin 3) ≠ 2) h02

/-- A graph consisting of `k` disjoint edges. -/
def disjointEdgeGraph (k : ℕ) : SimpleGraph (Fin k × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨by
    intro u
    simp⟩

theorem disjointEdgeGraph_neighbors_unique (k : ℕ) (u v w : Fin k × Fin 2)
    (huv : (disjointEdgeGraph k).Adj u v) (huw : (disjointEdgeGraph k).Adj u w) : v = w := by
  rcases u with ⟨i, b⟩
  rcases v with ⟨j, d⟩
  rcases w with ⟨l, e⟩
  change i = j ∧ b ≠ d at huv
  change i = l ∧ b ≠ e at huw
  rcases huv with ⟨rfl, hbd⟩
  rcases huw with ⟨rfl, hbe⟩
  have hde : d = e := by
    fin_cases b <;> fin_cases d <;> fin_cases e <;> simp_all
  simp [hde]

open scoped Classical in
theorem disjointEdgeGraph_degree_one (k : ℕ) (u : Fin k × Fin 2) :
    (disjointEdgeGraph k).degree u = 1 := by
  classical
  rcases u with ⟨i, b⟩
  rw [degree_eq_one_iff_existsUnique_adj]
  fin_cases b
  · refine ⟨(i, 1), by simp [disjointEdgeGraph], ?_⟩
    intro v hv
    exact disjointEdgeGraph_neighbors_unique k (i, 0) v (i, 1) hv (by simp [disjointEdgeGraph])
  · refine ⟨(i, 0), by simp [disjointEdgeGraph], ?_⟩
    intro v hv
    exact disjointEdgeGraph_neighbors_unique k (i, 1) v (i, 0) hv (by simp [disjointEdgeGraph])

open scoped Classical in
theorem disjointEdgeGraph_edge_card (k : ℕ) : (disjointEdgeGraph k).edgeFinset.card = k := by
  classical
  have hsum := (disjointEdgeGraph k).sum_degrees_eq_twice_card_edges
  have h : k * 2 = 2 * (disjointEdgeGraph k).edgeFinset.card := by
    simpa [disjointEdgeGraph_degree_one] using hsum
  omega

open scoped Classical in
/-- The same matching with any number of isolated vertices remains P₃-free. -/
theorem disjointEdgeGraph_with_isolates_free (k r : ℕ) :
    (pathGraph 3).Free (disjointEdgeGraph k ⊕g (⊥ : SimpleGraph (Fin r))) := by
  apply path3_free_of_unique_neighbors
  rintro (u | u) (v | v) (w | w) huv huw <;>
    simp only [SimpleGraph.sum_adj, SimpleGraph.bot_adj] at huv huw
  exact congrArg Sum.inl (disjointEdgeGraph_neighbors_unique k u v w huv huw)

open scoped Classical in
theorem disjointEdgeGraph_with_isolates_edge_card (k r : ℕ) :
    (disjointEdgeGraph k ⊕g (⊥ : SimpleGraph (Fin r))).edgeFinset.card = k := by
  classical
  rw [SimpleGraph.edgeFinset_card]
  have hc : Fintype.card (disjointEdgeGraph k).edgeSet = k := by
    rw [← SimpleGraph.edgeFinset_card]
    exact disjointEdgeGraph_edge_card k
  have hs := Fintype.card_congr
    (SimpleGraph.edgeSetSumEquiv (G := disjointEdgeGraph k) (H := (⊥ : SimpleGraph (Fin r))))
  simpa [hc] using hs

open scoped Classical in
/-- Exact classical extremal number for the 3-vertex path. -/
theorem extremal_path3_eq (n : ℕ) : extremalNumber n (pathGraph 3) = n / 2 := by
  classical
  have hcard : Fintype.card (Fin (n / 2) × Fin 2 ⊕ Fin (n % 2)) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hlower : n / 2 ≤ extremalNumber n (pathGraph 3) := by
    have h := card_edgeFinset_le_extremalNumber
      (G := disjointEdgeGraph (n / 2) ⊕g (⊥ : SimpleGraph (Fin (n % 2))))
      (H := pathGraph 3) (disjointEdgeGraph_with_isolates_free (n / 2) (n % 2))
    rw [disjointEdgeGraph_with_isolates_edge_card, hcard] at h
    exact h
  have hupper := extremal_path3_upper n
  omega

open scoped Classical in
/-- A path-free graph with two edges cannot be contained in a star. -/
theorem star_free_of_path3_free_two_edges {V W : Type*} [Fintype V]
    (H : SimpleGraph V) (r : W) (hpath : (pathGraph 3).Free H)
    (hH : 2 ≤ H.edgeFinset.card) : H.Free (starGraph r) := by
  classical
  intro ⟨f⟩
  have hne : H ≠ ⊥ := by
    intro heq
    have hempty : H.edgeFinset = ∅ := SimpleGraph.edgeFinset_eq_empty.mpr heq
    rw [hempty] at hH
    simp at hH
  obtain ⟨u0, v0, hu0v0⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  have hstar := f.toHom.map_rel hu0v0
  obtain ⟨u, v, huv, hu⟩ : ∃ u v, H.Adj u v ∧ f u = r := by
    rcases (starGraph_adj.mp hstar).2 with hu | hv
    · exact ⟨u0, v0, hu0v0, hu⟩
    · exact ⟨v0, u0, hu0v0.symm, hv⟩
  have hsub : H.edgeFinset ⊆ {s(u, v)} := by
    intro ed he
    obtain ⟨x, y⟩ := ed
    have hxy : H.Adj x y := by simpa using he
    have hxyStar := f.toHom.map_rel hxy
    have heq : s(x, y) = s(u, v) := by
      rcases (starGraph_adj.mp hxyStar).2 with hx | hy
      · have hx' : x = u := f.injective (hx.trans hu.symm)
        subst x
        have hy' : y = v := path3_free_neighbors_eq H hpath hxy huv
        simp [hy']
      · have hy' : y = u := f.injective (hy.trans hu.symm)
        subst y
        have hx' : x = v := path3_free_neighbors_eq H hpath hxy.symm huv
        rw [hx', Sym2.eq_swap]
    simp [heq]
  have hc : H.edgeFinset.card ≤ 1 := by
    calc
      _ ≤ ({s(u, v)} : Finset (Sym2 V)).card := Finset.card_le_card hsub
      _ = 1 := by simp
  omega

open scoped Classical in
/-- Every forbidden graph with two edges has extremal number at least `⌊n/2⌋`. -/
theorem two_edges_extremal_linear_lower (q n : ℕ) (H : SimpleGraph (Fin q))
    (hH : 2 ≤ H.edgeFinset.card) : n / 2 ≤ extremalNumber n H := by
  classical
  by_cases hpath : (pathGraph 3) ⊑ H
  · have h := hpath.extremalNumber_le (n := n)
    simpa [extremal_path3_eq] using h
  · by_cases hn : n = 0
    · simp [hn]
    · let r : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hfree := star_free_of_path3_free_two_edges H r hpath hH
      have hcard : (starGraph r).edgeFinset.card + 1 = n := by
        simpa using (isTree_starGraph r).card_edgeFinset
      have hbound := card_edgeFinset_le_extremalNumber (G := starGraph r) (H := H) hfree
      have hbound' : (starGraph r).edgeFinset.card ≤ extremalNumber n H := by
        simpa using hbound
      omega

/-- The density of a maximum matching tends to one half. -/
theorem nat_half_div_tendsto :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hfloor (n : ℕ) : ⌊((1 / 2 : ℝ) * (n : ℝ))⌋₊ = n / 2 := by
    rw [show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring, Nat.floor_div_ofNat]
    simp
  have h := (tendsto_nat_floor_mul_div_atTop (a := (1 / 2 : ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun n : ℕ => (⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))
    atTop (𝓝 (1 / 2)) at h
  simpa only [hfloor] using h

open scoped Classical in
/-- This gives a non-vacuous, rational-exponent instance of the specification. -/
theorem path3_asymptotic :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (pathGraph 3) : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by
  apply (equivalent_iff_ratio _ 1 (1 / 2) (by norm_num)).mpr
  have hf := nat_half_div_tendsto
  have hr : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / ((1 / 2 : ℝ) * (n : ℝ)))
      atTop (𝓝 1) := by
    convert hf.const_mul (2 : ℝ) using 1
    · funext n
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · norm_num
  simpa only [extremal_path3_eq, Real.rpow_one] using hr

open scoped Classical in
/-- Positive equivalent powers of finite-graph extremal numbers always have exponent
at least one. Neither bipartiteness nor the interval assumption is needed here. -/
theorem positive_power_exponent_at_least_one (q : ℕ) (H : SimpleGraph (Fin q))
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ a)) :
    1 ≤ a := by
  have hH := equivalent_forces_two_edges q H a c hc heq
  by_contra h
  have ha : a < 1 := lt_of_not_ge h
  have hneg : a - 1 = -(1 - a) := by ring
  have ht : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (a - 1)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [hneg, mul_zero, Function.comp_apply] using hh.const_mul c
  have hsmall : Tendsto (fun n : ℕ => (c * (n : ℝ) ^ a) / (n : ℝ)) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.rpow_sub hn', Real.rpow_one]
    ring
  have hone := (equivalent_iff_ratio (fun n : ℕ => (extremalNumber n H : ℝ)) a c hc).mp heq
  have hprod : Tendsto
      (fun n : ℕ => ((extremalNumber n H : ℝ) / (c * (n : ℝ) ^ a)) *
        ((c * (n : ℝ) ^ a) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hone.mul hsmall
  have hzero : Tendsto (fun n : ℕ => (extremalNumber n H : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    apply hprod.congr'
    filter_upwards [normalizer_eventually_pos a c hc, eventually_ge_atTop 1] with n hden hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    field_simp [ne_of_gt hden, ne_of_gt hn']
  have hle : ∀ᶠ n : ℕ in atTop,
      ((n / 2 : ℕ) : ℝ) / (n : ℝ) ≤ (extremalNumber n H : ℝ) / (n : ℝ) := by
    filter_upwards with n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast two_edges_extremal_linear_lower q n H hH
  have hbad : (1 / 2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto nat_half_div_tendsto hzero hle
  norm_num at hbad

open scoped Classical in
/-- A nondegenerate graph and positive coefficient satisfying every hypothesis in the
specification, with the rational exponent one. -/
theorem path3_genuine_instance :
    (pathGraph 3).IsBipartite ∧ 2 ≤ (pathGraph 3).edgeFinset.card ∧
    (1 : ℝ) ∈ Set.Ico 1 2 ∧ 0 < (1 / 2 : ℝ) ∧
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (pathGraph 3) : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (1 : ℝ)) ∧
    (1 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := by
  refine ⟨path3_bipartite, ?_, by norm_num, by norm_num, path3_asymptotic, ?_⟩
  · rw [path3_two_edges]
  · exact ⟨1, by norm_num⟩

open scoped Classical in
/-- The specification's rationality claim, restated without importing its admitted theorem. -/
def RationalityStatement : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
    ∀ a c : ℝ, a ∈ Set.Ico 1 2 → 0 < c →
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) →
      a ∈ Set.range ((↑) : ℚ → ℝ)

open scoped Classical in
/-- The negation is exactly the existence of a graph and positive asymptotic
coefficient with an irrational exponent. -/
theorem disproof_iff_irrational_witness :
    ¬ RationalityStatement ↔
      ∃ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite ∧ 2 ≤ G.edgeFinset.card ∧
        ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧
          Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
            (fun n : ℕ => c * (n : ℝ) ^ a) ∧ Irrational a := by
  classical
  simp only [RationalityStatement, Irrational, not_forall, exists_prop]

open scoped Classical in
/-- The rationality statement is valid for all bipartite graphs of at most three vertices. -/
theorem small_graph_rationality (q : ℕ) (G : SimpleGraph (Fin q)) (hq : q ≤ 3)
    (hbip : G.IsBipartite) (hedges : 2 ≤ G.edgeFinset.card) {a c : ℝ}
    (ha : a ∈ Set.Ico 1 2) (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  by_contra hirr
  have hq4 := irrational_witness_needs_four_vertices q G hbip hedges ha hc heq hirr
  omega

end Erdos713Research
