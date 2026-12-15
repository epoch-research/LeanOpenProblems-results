import Mathlib

/-!
# An elementary upper bound for K₂,ₜ-free graphs

The complete bipartite graph in this file is Mathlib's
`completeBipartiteGraph (Fin 2) (Fin t)`, and `Free` excludes
not necessarily induced copies.  We count ordered pairs of neighbours and use
Cauchy--Schwarz.  This file is independent of `Submission.Spec`.
-/

open SimpleGraph Filter Asymptotics Topology
open scoped BigOperators

namespace Erdos713C4Upper

/-- Mathlib's complete bipartite `K₂,₂` is isomorphic to its four-cycle graph. -/
def K22_iso_cycle4 : completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4 where
  toEquiv := finSumFinEquiv.trans (Equiv.swap 1 2)
  map_rel_iff' := by
    let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := fun x y =>
      inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))
    intro x y
    rcases x with x | x <;> rcases y with y | y <;>
      fin_cases x <;> fin_cases y <;> decide

/-- The two standard presentations of the four-cycle have the same extremal number. -/
theorem extremal_K22_eq_cycle4 (n : ℕ) :
    extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) =
      extremalNumber n (cycleGraph 4) :=
  SimpleGraph.extremalNumber_congr_right K22_iso_cycle4


open scoped Classical in
/-- In a `K₂,ₜ`-free graph, distinct vertices have fewer than `t` common neighbours.
This statement includes `t = 0`: a free graph then cannot have two distinct vertices. -/
theorem common_neighbors_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G)
    {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card < t := by
  classical
  by_contra h
  have ht : t ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := Nat.le_of_not_gt h
  obtain ⟨right, hrsub, hrcard⟩ := Finset.exists_subset_card_eq ht
  apply hfree
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨{u, v}, right, ?_, ?_, ?_⟩
  · simp [huv]
  · simpa using hrcard
  · intro x hx y hy
    have hy' := hrsub hy
    simp only [Finset.mem_inter, G.mem_neighborFinset] at hy'
    have hx' : x = u ∨ x = v := by simpa using hx
    rcases hx' with rfl | rfl
    · exact hy'.1
    · exact hy'.2

open scoped Classical in
/-- Double counting length-two walks, with ordered endpoints. -/
theorem sum_common_neighbors_eq_sum_degree_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, ∑ v : V, (G.neighborFinset u ∩ G.neighborFinset v).card) =
      ∑ x : V, (G.degree x) ^ 2 := by
  classical
  have hcount (u v : V) :
      (G.neighborFinset u ∩ G.neighborFinset v).card =
        ∑ x : V, if G.Adj u x ∧ G.Adj v x then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext x
    simp
  calc
    (∑ u : V, ∑ v : V, (G.neighborFinset u ∩ G.neighborFinset v).card) =
        ∑ u : V, ∑ v : V, ∑ x : V,
          if G.Adj u x ∧ G.Adj v x then 1 else 0 := by
      simp_rw [hcount]
    _ = ∑ u : V, ∑ x : V, ∑ v : V,
          if G.Adj u x ∧ G.Adj v x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ x : V, ∑ u : V, ∑ v : V,
          if G.Adj u x ∧ G.Adj v x then 1 else 0 := Finset.sum_comm
    _ = ∑ x : V, (G.degree x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      have hdeg : G.degree x = ∑ y : V, if G.Adj x y then 1 else 0 := by
        simpa using (G.degree_eq_sum_if_adj (R := ℕ) x)
      rw [hdeg, pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      simp only [G.adj_comm x u, G.adj_comm x v]
      by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;>
        simp [hu, hv]

open scoped Classical in
/-- The diagonal contributes the degree sum, and each of the `n(n-1)`
ordered off-diagonal pairs contributes at most `t - 1`. -/
theorem sum_degree_sq_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    (∑ x : V, (G.degree x) ^ 2) ≤
      (∑ x : V, G.degree x) + (t - 1) * Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hrow (u : V) :
      (∑ v : V, (G.neighborFinset u ∩ G.neighborFinset v).card) ≤
        G.degree u + (Fintype.card V - 1) * (t - 1) := by
    calc
      (∑ v : V, (G.neighborFinset u ∩ G.neighborFinset v).card) =
          G.degree u + ∑ v ∈ (Finset.univ.erase u),
            (G.neighborFinset u ∩ G.neighborFinset v).card := by
        symm
        simpa using (Finset.add_sum_erase (Finset.univ : Finset V)
          (fun v => (G.neighborFinset u ∩ G.neighborFinset v).card) (Finset.mem_univ u))
      _ ≤ G.degree u + ∑ _v ∈ (Finset.univ.erase u), (t - 1) := by
        gcongr with v hv
        have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        have hlt := common_neighbors_lt G t hfree hne
        omega
      _ = G.degree u + (Fintype.card V - 1) * (t - 1) := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  rw [← sum_common_neighbors_eq_sum_degree_sq G]
  calc
    (∑ u : V, ∑ v : V, (G.neighborFinset u ∩ G.neighborFinset v).card) ≤
        ∑ u : V, (G.degree u + (Fintype.card V - 1) * (t - 1)) := by
      exact Finset.sum_le_sum (fun u _ => hrow u)
    _ = (∑ x : V, G.degree x) + (t - 1) * Fintype.card V * (Fintype.card V - 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.cast_id]
      ring

open scoped Classical in
/-- The standard quadratic Kővári--Sós--Turán estimate: when `n = |V|` and
`m = |E(G)|`, one has `(2m)² ≤ n (2m + (t-1)n(n-1))`. -/
theorem free_edge_quadratic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    (2 * G.edgeFinset.card) ^ 2 ≤ Fintype.card V *
      (2 * G.edgeFinset.card + (t - 1) * Fintype.card V * (Fintype.card V - 1)) := by
  classical
  have hcauchy : (∑ x : V, G.degree x) ^ 2 ≤
      Fintype.card V * ∑ x : V, (G.degree x) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x : V => G.degree x))
  rw [G.sum_degrees_eq_twice_card_edges] at hcauchy
  calc
    (2 * G.edgeFinset.card) ^ 2 ≤ Fintype.card V * ∑ x : V, (G.degree x) ^ 2 := hcauchy
    _ ≤ Fintype.card V *
        (2 * G.edgeFinset.card + (t - 1) * Fintype.card V * (Fintype.card V - 1)) := by
      apply Nat.mul_le_mul_left
      simpa [G.sum_degrees_eq_twice_card_edges] using sum_degree_sq_le G t hfree

open scoped Classical in
/-- A finite `K₂,ₜ`-free graph satisfies `4m² ≤ t n² (n-1)`, including `t = 0`. -/
theorem free_edge_sq_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    4 * G.edgeFinset.card ^ 2 ≤ t * (Fintype.card V) ^ 2 * (Fintype.card V - 1) := by
  classical
  by_cases ht : t = 0
  · subst t
    have hno (u v : V) : ¬ G.Adj u v := by
      intro huv
      have hlt := common_neighbors_lt G 0 hfree huv.ne
      omega
    have hbot : G = ⊥ := by
      apply SimpleGraph.ext
      funext u v
      apply propext
      simp only [SimpleGraph.bot_adj, iff_false]
      exact hno u v
    simp [hbot]
  · have ht' : (t - 1) + 1 = t := by omega
    have hsum : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc
        (∑ v : V, G.degree v) ≤ ∑ _v : V, (Fintype.card V - 1) := by
          apply Finset.sum_le_sum
          intro v _
          have h := G.degree_lt_card_verts v
          omega
        _ = Fintype.card V * (Fintype.card V - 1) := by simp
    calc
      4 * G.edgeFinset.card ^ 2 = (2 * G.edgeFinset.card) ^ 2 := by ring
      _ ≤ Fintype.card V *
          (2 * G.edgeFinset.card + (t - 1) * Fintype.card V * (Fintype.card V - 1)) :=
        free_edge_quadratic G t hfree
      _ ≤ Fintype.card V *
          (Fintype.card V * (Fintype.card V - 1) +
            (t - 1) * Fintype.card V * (Fintype.card V - 1)) := by gcongr
      _ = t * (Fintype.card V) ^ 2 * (Fintype.card V - 1) := by
        conv_rhs => rw [← ht']
        ring

open scoped Classical in
/-- The simpler cubic form, valid even for the empty graph and `t = 0`. -/
theorem free_edge_sq_le_cubic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    4 * G.edgeFinset.card ^ 2 ≤ t * (Fintype.card V) ^ 3 := by
  calc
    4 * G.edgeFinset.card ^ 2 ≤ t * (Fintype.card V) ^ 2 * (Fintype.card V - 1) :=
      free_edge_sq_le G t hfree
    _ ≤ t * (Fintype.card V) ^ 2 * Fintype.card V := by gcongr; omega
    _ = t * (Fintype.card V) ^ 3 := by ring

open scoped Classical in
/-- Every value of the extremal function is bounded, including the convention
that an empty family of free graphs has supremum zero. -/
theorem extremal_K2t_sq_le (n t : ℕ) :
    4 * (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))) ^ 2 ≤
      t * n ^ 2 * (n - 1) := by
  classical
  have hmono : Monotone (fun m : ℕ => 4 * m ^ 2) := by
    intro a b hab
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hab 2)
  unfold extremalNumber
  change (fun m : ℕ => 4 * m ^ 2)
    (Finset.sup {G : SimpleGraph (Fin n) |
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G} (fun G => G.edgeFinset.card)) ≤ _
  calc
    (fun m : ℕ => 4 * m ^ 2)
        (Finset.sup {G : SimpleGraph (Fin n) |
          (completeBipartiteGraph (Fin 2) (Fin t)).Free G} (fun G => G.edgeFinset.card)) =
        Finset.sup {G : SimpleGraph (Fin n) |
          (completeBipartiteGraph (Fin 2) (Fin t)).Free G}
            (fun G => 4 * G.edgeFinset.card ^ 2) :=
      Finset.apply_sup_eq_sup_comp_of_linearOrder (fun m : ℕ => 4 * m ^ 2) hmono (by simp)
    _ ≤ _ := by
      apply Finset.sup_le
      intro G hG
      have hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G := by
        simpa using hG
      simpa only [Fintype.card_fin] using free_edge_sq_le G t hfree

open scoped Classical in
/-- The sharper quadratic estimate also holds for the extremal number; the
zero case includes Mathlib's empty-supremum convention. -/
theorem extremal_K2t_quadratic (n t : ℕ) :
    (2 * extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))) ^ 2 ≤
      n * (2 * extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) +
        (t - 1) * n * (n - 1)) := by
  classical
  let K := completeBipartiteGraph (Fin 2) (Fin t)
  by_cases hzero : extremalNumber n K = 0
  · simp [K, hzero] at *
  · have hpos : 0 < extremalNumber n K := Nat.pos_of_ne_zero hzero
    have hwit : ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
        K.Free G ∧ extremalNumber n K - 1 < G.edgeFinset.card := by
      apply (lt_extremalNumber_iff (V := Fin n) K (extremalNumber n K - 1)).mp
      simpa only [Fintype.card_fin] using (show extremalNumber n K - 1 < extremalNumber n K by omega)
    obtain ⟨G, _, hfree, hlarge⟩ := hwit
    have hle : G.edgeFinset.card ≤ extremalNumber n K := by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree
    have hcard : G.edgeFinset.card = extremalNumber n K := by omega
    have h := free_edge_quadratic G t hfree
    simpa only [Fintype.card_fin, hcard, K] using h


open scoped Classical in
/-- A purely natural cubic inequality giving the `O(n^(3/2))` upper bound. -/
theorem extremal_K2t_sq_le_cubic (n t : ℕ) :
    4 * (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))) ^ 2 ≤
      t * n ^ 3 := by
  calc
    _ ≤ t * n ^ 2 * (n - 1) := extremal_K2t_sq_le n t
    _ ≤ t * n ^ 2 * n := by gcongr; omega
    _ = t * n ^ 3 := by ring

open scoped Classical in
/-- The same bound holds for every graph (on any vertex type) contained as a
non-induced copy in `K₂,ₜ`. -/
theorem extremal_subgraph_K2t_sq_le_cubic {W : Type*} (H : SimpleGraph W) (n t : ℕ)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t)) :
    4 * (extremalNumber n H) ^ 2 ≤ t * n ^ 3 := by
  have hmono : extremalNumber n H ≤
      extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) := hsub.extremalNumber_le
  calc
    4 * (extremalNumber n H) ^ 2 ≤
        4 * (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))) ^ 2 := by gcongr
    _ ≤ t * n ^ 3 := extremal_K2t_sq_le_cubic n t

open scoped Classical in
/-- An explicit real-valued version, uniform in `n`.  The coefficient is
`√t / 2`, obtained directly from the natural cubic inequality. -/
theorem extremal_subgraph_K2t_le_rpow {W : Type*} (H : SimpleGraph W) (n t : ℕ)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t)) :
    (extremalNumber n H : ℝ) ≤ (Real.sqrt (t : ℝ) / 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hreal : (4 : ℝ) * (extremalNumber n H : ℝ) ^ 2 ≤ (t : ℝ) * (n : ℝ) ^ 3 := by
    exact_mod_cast extremal_subgraph_K2t_sq_le_cubic H n t hsub
  have hpower : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    calc
      ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = (n : ℝ) ^ ((3 / 2 : ℝ) * (2 : ℝ)) :=
        (Real.rpow_mul (by positivity) _ _).symm
      _ = (n : ℝ) ^ 3 := by norm_num [Real.rpow_natCast]
  have hp : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsquare : ((2 : ℝ) * (extremalNumber n H : ℝ)) ^ 2 ≤
      (Real.sqrt (t : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t), hpower]
    nlinarith [hreal]
  have hroot := (sq_le_sq₀ (by positivity : 0 ≤ (2 : ℝ) * (extremalNumber n H : ℝ))
    (mul_nonneg (Real.sqrt_nonneg _) hp)).mp hsquare
  nlinarith

open scoped Classical in
/-- Every fixed subgraph of `K₂,ₜ` has extremal number `O(n^(3/2))`. -/
theorem extremal_subgraph_K2t_isBigO {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t)) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt (t : ℝ) / 2) (Filter.Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using
      extremal_subgraph_K2t_le_rpow H n t hsub

open scoped Classical in
/-- In particular, the extremal number for `K₂,ₜ` itself is `O(n^(3/2))`. -/
theorem extremal_K2t_isBigO (t : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  extremal_subgraph_K2t_isBigO _ t (SimpleGraph.IsContained.refl _)

open scoped Classical in
/-- The same upper bound using Mathlib's `cycleGraph 4` presentation of C₄. -/
theorem extremal_cycle4_isBigO :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  simpa only [extremal_K22_eq_cycle4] using extremal_K2t_isBigO 2


/-- A smaller real power of a natural argument is little-o of a larger one. -/
theorem natCast_rpow_isLittleO_of_lt {a b : ℝ} (hab : a < b) :
    Asymptotics.IsLittleO atTop (fun n : ℕ => (n : ℝ) ^ a)
      (fun n : ℕ => (n : ℝ) ^ b) := by
  have hden : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ b ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (Real.rpow_pos_of_pos hn' b)
  have hneg : a - b = -(b - a) := by ring
  have hzero : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - b)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(b - a))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [hneg] using ht
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ a / (n : ℝ) ^ b) atTop (𝓝 0) := by
    apply hzero.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact Real.rpow_sub hn' _ _
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr hratio
  exact hden.mono (fun _ hn hz => (hn hz).elim)

open scoped Classical in
/-- Consequently any positive-coefficient power asymptotic for a subgraph of
`K₂,ₜ` has exponent at most `3/2`.  A matching lower bound is not assumed here. -/
theorem exponent_le_three_halves {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t)) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ≤ 3 / 2 := by
  by_contra hnot
  have ha : (3 / 2 : ℝ) < a := lt_of_not_ge hnot
  have hlittle : Asymptotics.IsLittleO atTop (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) :=
    (natCast_rpow_isLittleO_of_lt ha).const_mul_right (ne_of_gt hc)
  have hbig : Asymptotics.IsBigO atTop (fun n : ℕ => c * (n : ℝ) ^ a)
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
    heq.isBigO_symm.trans (extremal_subgraph_K2t_isBigO H t hsub)
  have hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (Real.rpow_pos_of_pos hn' _)
  exact hlittle.not_isBigO hfreq hbig

open scoped Classical in
/-- If a matching `Ω(n^(3/2))` bound is supplied independently, a positive
power asymptotic has exponent exactly `3/2`. -/
theorem exponent_eq_three_halves_of_lower_bigO {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t))
    (hlower : Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
      (fun n : ℕ => (extremalNumber n H : ℝ))) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 3 / 2 := by
  apply le_antisymm (exponent_le_three_halves H t hsub hc heq)
  by_contra hnot
  have ha : a < (3 / 2 : ℝ) := lt_of_not_ge hnot
  have hlittle : Asymptotics.IsLittleO atTop (fun n : ℕ => c * (n : ℝ) ^ a)
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
    (natCast_rpow_isLittleO_of_lt ha).const_mul_left c
  have hbig : Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) := hlower.trans heq.isBigO
  have hfreq : ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≠ 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (mul_pos hc (Real.rpow_pos_of_pos hn' _))
  exact hlittle.not_isBigO hfreq hbig

open scoped Classical in
/-- This connects the upper bound to the C₄ rationality reduction.  The
`Ω(n^(3/2))` lower bound for `K₂,₂ = C₄` is an explicit assumption, not proved
in this file. -/
theorem exponent_eq_three_halves_of_C4_lower {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t))
    (hc4 : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ H)
    (hc4lower : Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ)))
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 3 / 2 := by
  have hmono : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
    apply Asymptotics.isBigO_of_le atTop
    intro n
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (hc4.extremalNumber_le (n := n))
  exact exponent_eq_three_halves_of_lower_bigO H t hsub (hc4lower.trans hmono) hc heq

open scoped Classical in
/-- Conditional rationality for every `H` between `C₄` and some `K₂,ₜ`,
with the still-separate `C₄` lower bound displayed in the hypotheses. -/
theorem rationality_of_C4_lower {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t))
    (hc4 : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ H)
    (hc4lower : Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ)))
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  have ha := exponent_eq_three_halves_of_C4_lower H t hsub hc4 hc4lower hc heq
  refine ⟨(3 / 2 : ℚ), ?_⟩
  norm_num [ha]

open scoped Classical in
/-- The preceding conditional rationality result with C₄ written as
`cycleGraph 4`, so a lower bound stated in either graph representation can be used. -/
theorem rationality_of_cycle4_lower {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t))
    (hc4 : cycleGraph 4 ⊑ H)
    (hc4lower : Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
      (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ)))
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hc4' : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ H :=
    K22_iso_cycle4.isContained.trans hc4
  have hc4lower' : Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ)) := by
    simpa only [extremal_K22_eq_cycle4] using hc4lower
  exact rationality_of_C4_lower H t hsub hc4' hc4lower' hc heq

end Erdos713C4Upper
