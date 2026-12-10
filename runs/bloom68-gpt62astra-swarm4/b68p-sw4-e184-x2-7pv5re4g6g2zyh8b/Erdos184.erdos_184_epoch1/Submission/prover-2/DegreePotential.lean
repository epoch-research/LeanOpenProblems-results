import FormalConjecturesUtil

/-!
# Degree potential for cycle peeling

Give a vertex of positive degree `d` weight `d ^ (-(1 + 1/100000 : ℝ))`,
and give isolates weight one. The potential sums the successive weights from
one to the current degree at each vertex. Its cost per vertex is bounded by
a convergent p-series.
-/

namespace Erdos184Aux

/-- The truncation at one makes the weight positive even at degree zero. -/
noncomputable def f (j : ℕ) : ℝ :=
  (max (j : ℝ) 1) ^ (-(1 + 1 / 100000 : ℝ))

theorem f_pos (j : ℕ) : 0 < f j :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _

theorem f_nonneg (j : ℕ) : 0 ≤ f j := (f_pos j).le

theorem f_le_one (j : ℕ) : f j ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by norm_num)

/-- The cost of accumulating degree `d` at a single vertex. -/
noncomputable def degreeCost (d : ℕ) : ℝ := ∑ j ∈ Finset.range d, f (j + 1)

theorem degreeCost_nonneg (d : ℕ) : 0 ≤ degreeCost d :=
  Finset.sum_nonneg fun j _ => f_nonneg (j + 1)

theorem degreeCost_mono : Monotone degreeCost := by
  intro d e h
  exact (Finset.sum_mono_set_of_nonneg (fun j => f_nonneg (j + 1))) (Finset.range_mono h)

/-- An absolute constant, independent of both the graph and the vertex type. -/
noncomputable def potentialConst : ℝ := ∑' j : ℕ, f (j + 1)

theorem summable_f_succ : Summable (fun j : ℕ => f (j + 1)) := by
  have h := (Real.summable_nat_rpow (p := -(1 + 1 / 100000 : ℝ))).mpr (by norm_num)
  have hs := (summable_nat_add_iff 1).mpr h
  refine hs.congr (fun j => ?_)
  rw [f, max_eq_left (by exact_mod_cast (Nat.succ_pos j) : (1 : ℝ) ≤ ↑(j + 1))]

theorem potentialConst_nonneg : 0 ≤ potentialConst :=
  tsum_nonneg fun j => f_nonneg (j + 1)

theorem degreeCost_le_const (d : ℕ) : degreeCost d ≤ potentialConst :=
  summable_f_succ.sum_le_tsum _ (fun j _ => f_nonneg (j + 1))

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- The vertex weight at the current degree in a spanning graph. -/
noncomputable def degWeight (G : SimpleGraph V) (x : V) : ℝ := f (G.degree x)

theorem degWeight_pos (G : SimpleGraph V) (x : V) : 0 < degWeight G x := f_pos _

theorem degWeight_nonneg (G : SimpleGraph V) (x : V) : 0 ≤ degWeight G x := f_nonneg _

theorem degWeight_le_one (G : SimpleGraph V) (x : V) : degWeight G x ≤ 1 := f_le_one _

open scoped Classical in
/-- Sum the degree costs, counting every vertex on the same ambient type. -/
noncomputable def potential (G : SimpleGraph V) : ℝ := ∑ x, degreeCost (G.degree x)

theorem potential_nonneg (G : SimpleGraph V) : 0 ≤ potential G :=
  Finset.sum_nonneg fun _ _ => degreeCost_nonneg _

/-- In particular, any spanning edge deletion can only lower the potential. -/
theorem potential_mono {H G : SimpleGraph V} (h : H ≤ G) : potential H ≤ potential G := by
  classical
  exact Finset.sum_le_sum fun _ _ => degreeCost_mono (SimpleGraph.degree_le_of_le h)

theorem potential_deleteEdges_le (G : SimpleGraph V) (E : Set (Sym2 V)) :
    potential (G.deleteEdges E) ≤ potential G := potential_mono (G.deleteEdges_le E)

theorem potential_le_const_mul_card (G : SimpleGraph V) :
    potential G ≤ potentialConst * (Fintype.card V : ℝ) := by
  calc
    potential G ≤ ∑ _x : V, potentialConst := Finset.sum_le_sum fun _ _ => degreeCost_le_const _
    _ = _ := by simp [mul_comm]

/-- Losing at least one unit of degree pays its last summand, the weight at
    the *old* degree. -/
theorem f_le_degreeCost_sub {a b : ℕ} (hab : a < b) : f b ≤ degreeCost b - degreeCost a := by
  cases b with
  | zero => omega
  | succ b =>
    have h := degreeCost_mono (Nat.le_of_lt_succ hab)
    rw [show degreeCost (b + 1) = degreeCost b + f (b + 1) from Finset.sum_range_succ ..]
    linarith

open scoped Classical in
/-- Charge the weight on any set whose vertices all lose a neighbor. -/
theorem sum_degWeight_le_potential_sub {H G : SimpleGraph V} (h : H ≤ G) (S : Finset V)
    (hd : ∀ x ∈ S, H.degree x < G.degree x) :
    (∑ x ∈ S, degWeight G x) ≤ potential G - potential H := by
  let loss (x : V) := degreeCost (G.degree x) - degreeCost (H.degree x)
  have hloss (x : V) : 0 ≤ loss x :=
    sub_nonneg.mpr (degreeCost_mono (SimpleGraph.degree_le_of_le h))
  calc
    ∑ x ∈ S, degWeight G x ≤ ∑ x ∈ S, loss x :=
      Finset.sum_le_sum fun x hx => f_le_degreeCost_sub (hd x hx)
    _ ≤ ∑ x, loss x := (Finset.sum_mono_set_of_nonneg hloss) (Finset.subset_univ _)
    _ = potential G - potential H := Finset.sum_sub_distrib _ _

open scoped Classical in
/-- Each support vertex of a nonempty walk is incident to a walk edge, and so
    loses at least one neighbor when all walk edges are deleted. -/
theorem degree_deleteWalkEdges_lt {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : ¬ p.Nil) {x : V} (hx : x ∈ p.support) :
    (G.deleteEdges {e | e ∈ p.edges}).degree x < G.degree x := by
  let H := G.deleteEdges {e | e ∈ p.edges}
  have hs : H.neighborFinset x ⊆ G.neighborFinset x := by
    intro y hy
    simp only [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact G.deleteEdges_le _ hy
  obtain ⟨e, he, hxe⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hp).mp hx
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr ⟨y, ?_, ?_⟩)
  · simpa only [SimpleGraph.mem_neighborFinset] using p.adj_of_mem_edges he
  · simp [H, he]

/-- Deleting a cycle pays its weight, with each vertex of its support counted
    only once (in particular the repeated base vertex is counted once). -/
theorem cycle_weight_le_potential_sub_deleteEdges [DecidableEq V] {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : p.IsCycle) :
    (∑ x ∈ p.support.toFinset, degWeight G x) ≤
      potential G - potential (G.deleteEdges {e | e ∈ p.edges}) :=
  sum_degWeight_le_potential_sub (G.deleteEdges_le _) _ fun _ hx =>
    by convert! degree_deleteWalkEdges_lt p hp.not_nil (List.mem_toFinset.mp hx)

/-- Below the target degree, `m * f d` is eventually at least `12`:
    the exponent `1 - (9999/10000) * (1 + 1/100000)` is strictly positive. -/
private theorem exists_low_degree_weight_bound :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ d : ℕ, (d : ℝ) < (m : ℝ) ^ (9999 / 10000 : ℝ) →
      12 ≤ (m : ℝ) * f d := by
  let a : ℝ := 9999 / 10000
  let q : ℝ := 1 + 1 / 100000
  have ht : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (1 - a * q)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num [a, q] : 0 < 1 - a * q)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop 12)
  refine ⟨max M 1, ?_⟩
  intro m hm d hd
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right M 1).trans hm
  have hmpos := zero_lt_one.trans_le hm₁
  have hd' : max (d : ℝ) 1 ≤ (m : ℝ) ^ a :=
    max_le hd.le (Real.one_le_rpow hm₁ (by norm_num [a]))
  calc
    (12 : ℝ) ≤ (m : ℝ) ^ (1 - a * q) := hM m ((le_max_left M 1).trans hm)
    _ = (m : ℝ) * ((m : ℝ) ^ a) ^ (-q) := by
      rw [show 1 - a * q = 1 + a * (-q) by ring, Real.rpow_add hmpos, Real.rpow_one,
        Real.rpow_mul hmpos.le]
    _ ≤ (m : ℝ) * f d := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (zero_lt_one.trans_le (le_max_right _ _)) hd' (by norm_num [q])) hmpos.le

open scoped Classical in
/-- A light terminal set in a region of order `m` contains at least `m/6`
    vertices of degree at least `m^(9999/10000)`, for a single absolute
    threshold independent of the ambient graph. -/
theorem exists_high_degree_terminal_set :
    ∃ m₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S U : Finset V),
      S ⊆ U → U.card ≤ 3 * S.card → (∑ x ∈ S, degWeight G x) ≤ 2 → m₀ ≤ U.card →
      ∃ B ⊆ S, U.card ≤ 6 * B.card ∧
        ∀ x ∈ B, (U.card : ℝ) ^ (9999 / 10000 : ℝ) ≤ (G.degree x : ℝ) := by
  obtain ⟨m₀, hm₀⟩ := exists_low_degree_weight_bound
  refine ⟨m₀, ?_⟩
  intro V _ _ G S U _hSU hcard hsum hm
  let B := S.filter fun x => (U.card : ℝ) ^ (9999 / 10000 : ℝ) ≤ (G.degree x : ℝ)
  have hB : B ⊆ S := Finset.filter_subset _ _
  refine ⟨B, hB, ?_, fun _ hx => (Finset.mem_filter.mp hx).2⟩
  -- Outside the filter each vertex pays at least 12/m. Sum this over the low-degree vertices.
  have hlow (x : V) (hx : x ∈ S \ B) : 12 ≤ (U.card : ℝ) * degWeight G x := by
    apply hm₀ U.card hm
    exact lt_of_not_ge fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hx).1, h⟩)
  have hbad : ((S \ B).card : ℝ) * 12 ≤ (U.card : ℝ) * 2 := calc
    ((S \ B).card : ℝ) * 12 = ∑ _x ∈ S \ B, (12 : ℝ) := by simp
    _ ≤ ∑ x ∈ S \ B, (U.card : ℝ) * degWeight G x := Finset.sum_le_sum hlow
    _ = (U.card : ℝ) * ∑ x ∈ S \ B, degWeight G x := (Finset.mul_sum ..).symm
    _ ≤ (U.card : ℝ) * 2 := mul_le_mul_of_nonneg_left
      (((Finset.sum_mono_set_of_nonneg (degWeight_nonneg G)) Finset.sdiff_subset).trans hsum)
      (Nat.cast_nonneg _)
  have hcount : 6 * (S \ B).card ≤ U.card := by
    exact_mod_cast (show 6 * ((S \ B).card : ℝ) ≤ (U.card : ℝ) by linarith)
  have := Finset.card_sdiff_add_card_eq_card hB
  omega

end Erdos184Aux
