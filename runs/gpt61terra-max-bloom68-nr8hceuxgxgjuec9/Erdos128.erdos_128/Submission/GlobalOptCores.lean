import Mathlib

/-!
# All-action bipartite-core calculation

These theorems kernel-check the weighted graph-to-bipartite-core lemma,
the all-action stationary covering inequality, and its near-sharp numerical
consequences from explicit global-complement, outside-KKT and stationarity
hypotheses. They do not derive those hypotheses for arbitrary counterexamples
or prove Erdős Problem 128. No specification file is imported or changed.
-/

open Finset
open scoped BigOperators

namespace CoreNumerics

/-- Cauchy in the precise normalization of a weighted complementary half. -/
theorem weighted_degree_cauchy {V : Type*} [Fintype V] (y q : V → ℝ) (e : ℝ)
    (hy : ∀ v, 0 ≤ y v) (hmass : ∑ v, y v = 1/2)
    (hdeg : ∑ v, y v*q v = 2*e) :
    8*e^2 ≤ ∑ v, y v*(q v)^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
    (r := fun v => y v*q v) (f := y) (g := fun v => y v*(q v)^2)
    (by intro v hv; exact hy v)
    (by intro v hv; exact mul_nonneg (hy v) (sq_nonneg _))
    (by intro v hv; ring_nf; exact le_rfl)
  rw [hmass, hdeg] at h
  nlinarith

/-- The Cauchy step plus finite averaging yields an actual positive-weight
edge-index witness, not merely a formal moment. -/
theorem weighted_edge_witness {V E : Type*} [Fintype V] [Fintype E]
    (y q : V → ℝ) (w s : E → ℝ) (e : ℝ)
    (hy : ∀ v, 0 ≤ y v) (hmass : ∑ v, y v = 1/2)
    (hdeg : ∑ v, y v*q v = 2*e)
    (hw : ∀ a, 0 ≤ w a) (he : 0 < e)
    (hsum : ∑ a, w a = e)
    (hsecond : ∑ a, w a*s a = ∑ v, y v*(q v)^2) :
    ∃ a, 0 < w a ∧ 8*e ≤ s a := by
  classical
  have hc := weighted_degree_cauchy y q e hy hmass hdeg
  have hpossum : 0 < ∑ a, w a := by rw [hsum]; exact he
  have hex : ∃ a ∈ (Finset.univ : Finset E), 0 < w a := by
    apply Finset.exists_lt_of_sum_lt (f := fun _ => 0) (g := w)
    simpa using hpossum
  obtain ⟨a, ha, hwa⟩ := hex
  by_contra hbad
  push Not at hbad
  have hle : ∀ a ∈ (Finset.univ : Finset E), w a*s a ≤ w a*(8*e) := by
    intro z hz
    by_cases hzpos : 0 < w z
    · have hs := hbad z hzpos
      nlinarith
    · have hz0 : w z = 0 := le_antisymm (not_lt.mp hzpos) (hw z)
      simp [hz0]
  have hlt : ∃ z ∈ (Finset.univ : Finset E), w z*s z < w z*(8*e) := by
    refine ⟨a, ha, ?_⟩
    have hs := hbad a hwa
    nlinarith
  have hh := Finset.sum_lt_sum hle hlt
  rw [hsecond, ← Finset.sum_mul, hsum] at hh
  nlinarith

/-- Pointwise form of the global-law covering argument.  `inside i` says
that a vertex belongs to the bipartite core of action `i`. -/
theorem pointwise_cover {I : Type*} [Fintype I]
    (θ f : I → ℝ) (inside : I → Bool) (τ : ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, f i ≤ 1/4) (hstat : ∑ i, θ i*f i = τ) :
    max (4*τ - ∑ i, (if inside i then θ i else 0)) 0 ≤
      4*∑ i, (if inside i then 0 else θ i*f i) := by
  classical
  have hterm (i : I) : θ i*f i ≤
      (if inside i then θ i else 0)/4 + (if inside i then 0 else θ i*f i) := by
    cases h : inside i <;> simp
    have hmul : 0 ≤ θ i*(1/4-f i) := mul_nonneg (hθ i) (by linarith [hf1 i])
    nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (by intro i hi; exact hterm i)
  rw [hstat, Finset.sum_add_distrib, ← Finset.sum_div] at hs
  have hn : 0 ≤ ∑ i, (if inside i then 0 else θ i*f i) := by
    apply Finset.sum_nonneg
    intro i hi
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hθ i) (hf0 i)
  apply max_le
  · linarith
  · positivity

/-- The two neighborhoods of an actual edge in a triangle-free graph are
independent and disjoint, and hence form an induced bipartite core. -/
theorem neighbor_core {V : Type*} (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    Disjoint (G.neighborSet u) (G.neighborSet v) ∧
      G.IsIndepSet (G.neighborSet u) ∧ G.IsIndepSet (G.neighborSet v) := by
  refine ⟨?_, G.isIndepSet_neighborSet_of_triangleFree hfree u,
    G.isIndepSet_neighborSet_of_triangleFree hfree v⟩
  apply Set.disjoint_left.mpr
  intro z hzu hzv
  change G.Adj u z at hzu
  change G.Adj v z at hzv
  exact (G.isIndepSet_neighborSet_of_triangleFree hfree z)
    hzu.symm hzv.symm huv.ne huv

section FiniteGraph

variable {V : Type*} [Fintype V]

/-- Weighted neighborhood mass of a profile. -/
noncomputable def potential (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ u, if G.Adj v u then x u else 0

/-- Half of the oriented weighted edge sum. -/
noncomputable def energy (G : SimpleGraph V) (x : V → ℝ) : ℝ :=
  (∑ v, x v * potential G x v)/2

/-- An oriented edge receives half its true undirected edge weight. -/
noncomputable def directedEdgeWeight (G : SimpleGraph V) (x : V → ℝ) (p : V × V) : ℝ := by
  classical
  exact if G.Adj p.1 p.2 then x p.1*x p.2/2 else 0

/-- The ordered-edge mass is exactly the true energy. -/
theorem directed_edge_weight_sum (G : SimpleGraph V) (x : V → ℝ) :
    (∑ p : V × V, directedEdgeWeight G x p) = energy G x := by
  classical
  calc
    (∑ p : V × V, directedEdgeWeight G x p) =
        ∑ v, ∑ u, (if G.Adj v u then x v*x u/2 else 0) := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ v, (x v * (∑ u, if G.Adj v u then x u else 0))/2 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u hu
      split_ifs <;> simp
    _ = energy G x := by
      unfold energy potential
      rw [Finset.sum_div]

open Classical in
/-- Sum of a one-sided endpoint potential over oriented edges. -/
theorem directed_edge_one_side (G : SimpleGraph V) (x : V → ℝ) :
    (∑ v, ∑ u, (if G.Adj v u then x v*x u*potential G x v else 0)) =
      ∑ v, x v*(potential G x v)^2 := by
  classical
  calc
    _ = ∑ v, (x v*potential G x v) * (∑ u, if G.Adj v u then x u else 0) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      split_ifs <;> ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      change (x v*potential G x v)*potential G x v = _
      ring

open Classical in
/-- The other endpoint has the same total by symmetry. -/
theorem directed_edge_other_side (G : SimpleGraph V) (x : V → ℝ) :
    (∑ v, ∑ u, (if G.Adj v u then x v*x u*potential G x u else 0)) =
      ∑ v, x v*(potential G x v)^2 := by
  classical
  calc
    _ = ∑ u, ∑ v, (if G.Adj v u then x v*x u*potential G x u else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ u, ∑ v, (if G.Adj u v then x u*x v*potential G x u else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : G.Adj v u
      · have h' : G.Adj u v := h.symm
        simp [h, h', mul_comm]
      · have h' : ¬G.Adj u v := fun hh => h hh.symm
        simp [h, h']
    _ = _ := directed_edge_one_side G x

/-- Exact graph identity behind the positive weighted-edge witness. -/
theorem directed_edge_second_moment (G : SimpleGraph V) (x : V → ℝ) :
    (∑ p : V × V, directedEdgeWeight G x p *
      (potential G x p.1 + potential G x p.2)) =
      ∑ v, x v*(potential G x v)^2 := by
  classical
  calc
    _ = ((∑ v, ∑ u, (if G.Adj v u then x v*x u*potential G x v else 0)) +
        (∑ v, ∑ u, (if G.Adj v u then x v*x u*potential G x u else 0)))/2 := by
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u hu
      unfold directedEdgeWeight
      split_ifs <;> ring
    _ = _ := by
      rw [directed_edge_one_side, directed_edge_other_side]
      ring

/-- An actual complement edge has the Cauchy-large endpoint potential sum. -/
theorem complement_edge_witness (G : SimpleGraph V) (y : V → ℝ) (β : ℝ)
    (hy : ∀ v, 0 ≤ y v) (hmass : ∑ v, y v = 1/2)
    (hβ : 0 < β) (hglobal : β ≤ energy G y) :
    ∃ u v, G.Adj u v ∧ 0 < y u ∧ 0 < y v ∧
      8*energy G y ≤ potential G y u + potential G y v := by
  classical
  have hwt : ∀ p : V × V, 0 ≤ directedEdgeWeight G y p := by
    intro p
    unfold directedEdgeWeight
    split_ifs
    · exact div_nonneg (mul_nonneg (hy p.1) (hy p.2)) (by norm_num)
    · exact le_rfl
  have henergy : 0 < energy G y := lt_of_lt_of_le hβ hglobal
  have hdeg : (∑ v, y v*potential G y v) = 2*energy G y := by
    unfold energy
    ring
  obtain ⟨p, hp, hs⟩ := weighted_edge_witness y (potential G y)
    (directedEdgeWeight G y) (fun p => potential G y p.1+potential G y p.2)
    (energy G y) hy hmass hdeg hwt henergy (directed_edge_weight_sum G y)
    (directed_edge_second_moment G y)
  have hadj : G.Adj p.1 p.2 := by
    by_contra hn
    simp [directedEdgeWeight, hn] at hp
  have hprod : 0 < y p.1*y p.2 := by
    simp [directedEdgeWeight, hadj] at hp
    linarith
  have hu : 0 < y p.1 := by nlinarith [hy p.1, hy p.2]
  have hv : 0 < y p.2 := by nlinarith [hy p.1, hy p.2]
  exact ⟨p.1, p.2, hadj, hu, hv, hs⟩

/-- The finite set of neighbors of a vertex. -/
noncomputable def neighbors (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj v)

/-- The union of the two neighborhoods of a selected edge. -/
noncomputable def core (G : SimpleGraph V) (u v : V) : Finset V := by
  classical
  exact neighbors G u ∪ neighbors G v

/-- A potential is the weight of the corresponding finite neighborhood. -/
theorem potential_eq_neighbors (G : SimpleGraph V) (x : V → ℝ) (u : V) :
    potential G x u = ∑ v ∈ neighbors G u, x v := by
  classical
  unfold potential neighbors
  rw [Finset.sum_filter]

/-- Adjacent vertices in a triangle-free graph have disjoint finite neighborhoods. -/
theorem neighbors_disjoint (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    {u v : V} (huv : G.Adj u v) : Disjoint (neighbors G u) (neighbors G v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hzu hzv
  have h1 : G.Adj u z := (Finset.mem_filter.mp hzu).2
  have h2 : G.Adj v z := (Finset.mem_filter.mp hzv).2
  exact (G.isIndepSet_neighborSet_of_triangleFree hfree z)
    h1.symm h2.symm huv.ne huv

/-- Its core mass is the sum of the two endpoint potentials. -/
theorem core_mass (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    {u v : V} (huv : G.Adj u v) (x : V → ℝ) :
    (∑ z ∈ core G u v, x z) = potential G x u + potential G x v := by
  classical
  unfold core
  rw [Finset.sum_union (neighbors_disjoint G hfree huv),
    ← potential_eq_neighbors, ← potential_eq_neighbors]

open Classical in
/-- Full graph-to-core lemma from a genuine complement-cost lower bound and
outside KKT order.  This formalizes (C2), including the actual edge witness.
It does not assert that the hypotheses hold for an arbitrary counterexample. -/
theorem core_from_global_complement (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (w x y : V → ℝ) (β b : ℝ)
    (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v)
    (hw : ∀ v, w v = x v+y v)
    (hxm : ∑ v, x v = 1/2) (hym : ∑ v, y v = 1/2)
    (hβ : 0 < β) (hglobal : β ≤ energy G y)
    (hout : ∀ v, 0 < y v → b ≤ potential G x v) :
    b ≤ 1/4 ∧ ∃ u v, G.Adj u v ∧
      G.IsIndepSet (G.neighborSet u) ∧ G.IsIndepSet (G.neighborSet v) ∧
      2*b+8*β ≤ (∑ z ∈ core G u v, w z) ∧
      (∑ z ∈ Finset.univ \ core G u v, x z) ≤ 1/2-2*b := by
  classical
  obtain ⟨u, v, huv, hyu, hyv, hscore⟩ :=
    complement_edge_witness G y β hy hym hβ hglobal
  have hb1 := hout u hyu
  have hb2 := hout v hyv
  have hcX : 2*b ≤ ∑ z ∈ core G u v, x z := by
    rw [core_mass G hfree huv]
    linarith
  have hpartition : (∑ z ∈ Finset.univ \ core G u v, x z) +
      (∑ z ∈ core G u v, x z) = ∑ z, x z :=
    Finset.sum_sdiff (Finset.subset_univ (core G u v))
  have hres0 : 0 ≤ ∑ z ∈ Finset.univ \ core G u v, x z := by
    apply Finset.sum_nonneg
    intro z hz
    exact hx z
  have hb : b ≤ 1/4 := by linarith [hxm]
  have hcY : 8*β ≤ ∑ z ∈ core G u v, y z := by
    rw [core_mass G hfree huv]
    linarith
  have hcW : (∑ z ∈ core G u v, w z) =
      (∑ z ∈ core G u v, x z)+(∑ z ∈ core G u v, y z) := by
    simp_rw [hw, Finset.sum_add_distrib]
  have hneigh := neighbor_core G hfree huv
  refine ⟨hb, u, v, huv, hneigh.2.1, hneigh.2.2, ?_, ?_⟩
  · linarith
  · linarith [hxm]

end FiniteGraph

/-- The averaging over arbitrary many actions is an exact variance bound. -/
theorem weighted_variance {I : Type*} [Fintype I] (θ b : I → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1) :
    (∑ i, θ i*b i)^2 ≤ ∑ i, θ i*(b i)^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
    (r := fun i => θ i*b i) (f := θ) (g := fun i => θ i*(b i)^2)
    (by intro i hi; exact hθ i)
    (by intro i hi; exact mul_nonneg (hθ i) (sq_nonneg _))
    (by intro i hi; ring_nf; exact le_rfl)
  simpa [hsum] using h

/-- Jensen/variance step in the total deficit loss estimate. -/
theorem averaged_core_loss {I : Type*} [Fintype I] (θ b : I → ℝ) (bar : ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1)
    (hbar : ∑ i, θ i*b i = bar) :
    (∑ i, θ i*b i*(1/2-2*b i)) ≤ bar*(1/2-2*bar) := by
  have hv := weighted_variance θ b hθ hsum
  have hid : (∑ i, θ i*b i*(1/2-2*b i)) =
      (∑ i, θ i*b i)/2 - 2*(∑ i, θ i*(b i)^2) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hbar] at hv
  rw [hid, hbar]
  nlinarith

/-- Integrating the pointwise law gives the same deficit estimate, with
indices swapped exactly rather than through an SDP or other relaxation. -/
theorem integrated_pointwise_cover {I V : Type*} [Fintype I] [Fintype V]
    (θ : I → ℝ) (w : V → ℝ) (f : I → V → ℝ) (inside : I → V → Bool) (τ : ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hw : ∀ v, 0 ≤ w v)
    (hf0 : ∀ i v, 0 ≤ f i v) (hf1 : ∀ i v, f i v ≤ 1/4)
    (hstat : ∀ v, ∑ i, θ i*f i v = τ) :
    (∑ v, w v * max (4*τ - ∑ i, (if inside i v then θ i else 0)) 0) ≤
      4*∑ i, θ i*(∑ v, (if inside i v then 0 else w v*f i v)) := by
  classical
  have hb (v : V) := pointwise_cover θ (fun i => f i v) (fun i => inside i v)
    τ hθ (fun i => hf0 i v) (fun i => hf1 i v) (hstat v)
  have hs : (∑ v, w v * max (4*τ - ∑ i, (if inside i v then θ i else 0)) 0) ≤
      ∑ v, w v * (4*∑ i, (if inside i v then 0 else θ i*f i v)) := by
    apply Finset.sum_le_sum
    intro v hv
    exact mul_le_mul_of_nonneg_left (hb v) (hw v)
  calc
    _ ≤ _ := hs
    _ = 4*∑ v, ∑ i, (if inside i v then 0 else θ i*(w v*f i v)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> ring
    _ = 4*∑ i, ∑ v, (if inside i v then 0 else θ i*(w v*f i v)) := by
      rw [Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      split_ifs <;> simp

/-- All-action deficit-field covering, assuming each chosen core captures
all but `1/2-2b` of the corresponding profile. -/
theorem all_action_cover_integrated {I V : Type*} [Fintype I] [Fintype V]
    (θ : I → ℝ) (w : V → ℝ) (x f : I → V → ℝ) (b : I → ℝ)
    (inside : I → V → Bool) (bar τ : ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1)
    (hw : ∀ v, 0 ≤ w v) (hx : ∀ i v, 0 ≤ x i v)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1/4)
    (hf0 : ∀ i v, 0 ≤ f i v) (hf1 : ∀ i v, f i v ≤ b i)
    (hfull : ∀ i v, 0 < f i v → x i v = w v)
    (hres : ∀ i, (∑ v, if inside i v then 0 else x i v) ≤ 1/2-2*b i)
    (hbar : ∑ i, θ i*b i = bar)
    (hstat : ∀ v, ∑ i, θ i*f i v = τ) :
    (∑ v, w v * max (4*τ - ∑ i, (if inside i v then θ i else 0)) 0) ≤
      4*bar*(1/2-2*bar) := by
  classical
  have hterm (i : I) (v : V) : w v*f i v ≤ b i*x i v := by
    by_cases hp : 0 < f i v
    · rw [← hfull i v hp]
      have hh : 0 ≤ x i v*(b i-f i v) := mul_nonneg (hx i v) (by linarith [hf1 i v])
      nlinarith
    · have hz : f i v = 0 := le_antisymm (not_lt.mp hp) (hf0 i v)
      rw [hz, mul_zero]
      exact mul_nonneg (hb0 i) (hx i v)
  have hresbound (i : I) :
      (∑ v, if inside i v then 0 else w v*f i v) ≤ b i*(1/2-2*b i) := by
    calc
      _ ≤ ∑ v, b i*(if inside i v then 0 else x i v) := by
        apply Finset.sum_le_sum
        intro v hv
        split_ifs
        · simp
        · exact hterm i v
      _ = b i*(∑ v, if inside i v then 0 else x i v) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hres i) (hb0 i)
  have hsumloss :
      (∑ i, θ i*(∑ v, if inside i v then 0 else w v*f i v)) ≤
        ∑ i, θ i*b i*(1/2-2*b i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (hresbound i) (hθ i)
    simpa only [mul_assoc] using hh
  have hpoint := integrated_pointwise_cover θ w f inside τ hθ hw hf0
    (fun i v => le_trans (hf1 i v) (hb1 i)) hstat
  have hav := averaged_core_loss θ b bar hθ hsum hbar
  nlinarith

open Classical in
/-- All-action graph theorem: actual complementary edges yield actual induced
bipartite cores whose inclusion probabilities satisfy the global deficit
covering inequality.  Global complement optimality and KKT order are explicit
hypotheses, not asserted for arbitrary profiles. -/
theorem global_optima_core_cover {I V : Type*} [Fintype I] [Fintype V]
    (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (θ : I → ℝ) (w : V → ℝ) (x y : I → V → ℝ) (b : I → ℝ) (β bar τ : ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1) (hw : ∀ v, 0 ≤ w v)
    (hx : ∀ i v, 0 ≤ x i v) (hy : ∀ i v, 0 ≤ y i v)
    (hprofile : ∀ i v, w v = x i v+y i v)
    (hxm : ∀ i, ∑ v, x i v = 1/2) (hym : ∀ i, ∑ v, y i v = 1/2)
    (hβ : 0 < β) (hglobal : ∀ i, β ≤ energy G (y i))
    (hb0 : ∀ i, 0 ≤ b i)
    (hout : ∀ i v, 0 < y i v → b i ≤ potential G (x i) v)
    (hbar : ∑ i, θ i*b i = bar)
    (hstat : ∀ v, ∑ i, θ i * max (b i-potential G (x i) v) 0 = τ) :
    (∀ i, b i ≤ 1/4) ∧ ∃ u v : I → V,
      (∀ i, G.Adj (u i) (v i)) ∧
      (∀ i, G.IsIndepSet (G.neighborSet (u i)) ∧
            G.IsIndepSet (G.neighborSet (v i))) ∧
      (∀ i, 2*b i+8*β ≤ ∑ z ∈ core G (u i) (v i), w z) ∧
      (∀ i, (∑ z ∈ Finset.univ \ core G (u i) (v i), x i z) ≤ 1/2-2*b i) ∧
      (∑ z, w z * max (4*τ - ∑ i, (if z ∈ core G (u i) (v i) then θ i else 0)) 0) ≤
        4*bar*(1/2-2*bar) := by
  classical
  have hcore (i : I) := core_from_global_complement G hfree w (x i) (y i) β (b i)
    (hx i) (hy i) (hprofile i) (hxm i) (hym i) hβ (hglobal i) (hout i)
  have hb1 : ∀ i, b i ≤ 1/4 := fun i => (hcore i).1
  choose u v hadj hleft hright hweight hrem using fun i => (hcore i).2
  let inside : I → V → Bool := fun i z => decide (z ∈ core G (u i) (v i))
  let f : I → V → ℝ := fun i z => max (b i-potential G (x i) z) 0
  have hpot0 (i : I) (z : V) : 0 ≤ potential G (x i) z := by
    unfold potential
    apply Finset.sum_nonneg
    intro a ha
    split_ifs
    · exact hx i a
    · exact le_rfl
  have hf0 : ∀ i z, 0 ≤ f i z := by
    intro i z
    exact le_max_right _ _
  have hf1 : ∀ i z, f i z ≤ b i := by
    intro i z
    dsimp [f]
    apply max_le
    · linarith [hpot0 i z]
    · exact hb0 i
  have hfull : ∀ i z, 0 < f i z → x i z = w z := by
    intro i z hf
    have hyzero : y i z = 0 := by
      by_contra hn
      have hypos : 0 < y i z := lt_of_le_of_ne (hy i z) (Ne.symm hn)
      have hp := hout i z hypos
      have hz : f i z = 0 := by
        dsimp [f]
        apply max_eq_right
        linarith
      linarith
    rw [hprofile i z, hyzero, add_zero]
  have hres : ∀ i, (∑ z, if inside i z then 0 else x i z) ≤ 1/2-2*b i := by
    intro i
    have heq : (∑ z, if inside i z then 0 else x i z) =
        ∑ z ∈ Finset.univ \ core G (u i) (v i), x i z := by
      have hs : Finset.univ \ core G (u i) (v i) =
          Finset.univ.filter (fun z => z ∉ core G (u i) (v i)) := by
        ext z
        simp
      rw [hs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      dsimp [inside]
      by_cases hc : z ∈ core G (u i) (v i) <;> simp [hc]
    rw [heq]
    exact hrem i
  have hstat' : ∀ z, ∑ i, θ i*f i z = τ := hstat
  have htotal := all_action_cover_integrated θ w x f b inside bar τ hθ hsum hw hx
    hb0 hb1 hf0 hf1 hfull hres hbar hstat'
  refine ⟨hb1, u, v, hadj, ?_, hweight, hrem, ?_⟩
  · exact fun i => ⟨hleft i, hright i⟩
  · simpa [inside] using htotal

/-- Scalar consequences for any number of stationary actions when the
average upper multiplier is within `1/1000` of `12 beta`. -/
theorem near_sharp_numerics (β bar τ D : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (_hbar : bar ≤ 1/4)
    (hnear : 12*β-1/1000 ≤ bar) (hτ : τ=(bar-4*β)/2)
    (hD : D ≤ bar*(1/2-2*bar)) :
    159/2000 ≤ τ ∧ D ≤ (239/1000)*(22/1000) ∧
    D < (7/100)*τ ∧ 4*D < (9/100)*(4*τ-2/25) ∧
    319/500 ≤ 2*bar+8*β ∧ (1/2-2*bar) ≤ 11/500 := by
  have hbarlo : (239 : ℝ)/1000 ≤ bar := by linarith
  have hτlo : (159 : ℝ)/2000 ≤ τ := by linarith
  have hp : 0 ≤ (bar-(239 : ℝ)/1000)*(2*(bar+239/1000)-1/2) :=
    mul_nonneg (by linarith) (by linarith)
  have hDmax : D ≤ ((239 : ℝ)/1000)*(22/1000) := by nlinarith
  refine ⟨hτlo, hDmax, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Scalar stability: the all-action coverage thresholds survive pointwise
stationarity error at most `1/1000`.  The approximate graph-level inequality
is a separate paper argument, not an assumption discharged here. -/
theorem approximate_near_sharp_numerics (β bar τ ε D : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (hbar : bar ≤ 1/4)
    (hnear : 12*β-1/1000 ≤ bar) (hτ : τ=(bar-4*β)/2)
    (hε : ε ≤ 1/1000) (hD : D ≤ bar*(1/2-2*bar)) :
    157/2000 ≤ τ-ε ∧ D < (7/100)*(τ-ε) ∧
    4*D < (9/100)*(4*(τ-ε)-2/25) := by
  obtain ⟨ht, hd, _, _, _, _⟩ := near_sharp_numerics β bar τ D hβ hbar hnear hτ hD
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Inclusion probability in an arbitrary finite core family. -/
noncomputable def inclusion {I V : Type*} [Fintype I]
    (θ : I → ℝ) (inside : I → V → Bool) (v : V) : ℝ :=
  ∑ i, if inside i v then θ i else 0

open Classical in
/-- Total weight missed by every core. -/
noncomputable def missedWeight {I V : Type*} [Fintype I] [Fintype V]
    (w : V → ℝ) (inside : I → V → Bool) : ℝ :=
  ∑ v, if ∀ i, inside i v = false then w v else 0

open Classical in
/-- Total weight of vertices with core-inclusion probability below `2/25`. -/
noncomputable def lowInclusionWeight {I V : Type*} [Fintype I] [Fintype V]
    (θ : I → ℝ) (w : V → ℝ) (inside : I → V → Bool) : ℝ :=
  ∑ v, if inclusion θ inside v < 2/25 then w v else 0

/-- The explicit >93% union and >91% robust-probability consequences of the
all-action covering inequality. -/
theorem near_sharp_core_coverage {I V : Type*} [Fintype I] [Fintype V]
    (θ : I → ℝ) (w : V → ℝ) (inside : I → V → Bool) (β bar τ : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hβ : (1 : ℝ)/50 ≤ β) (hbar : bar ≤ 1/4)
    (hnear : 12*β-1/1000 ≤ bar) (hτ : τ=(bar-4*β)/2)
    (hcover : (∑ v, w v*max (4*τ-inclusion θ inside v) 0) ≤
      4*bar*(1/2-2*bar)) :
    missedWeight w inside < 7/100 ∧ lowInclusionWeight θ w inside < 9/100 := by
  classical
  obtain ⟨hτlo, _, hDlt, hElim, _, _⟩ :=
    near_sharp_numerics β bar τ (bar*(1/2-2*bar)) hβ hbar hnear hτ le_rfl
  have hτpos : 0 < τ := by linarith
  have hlocal (v : V) : 4*τ*(if ∀ i, inside i v = false then w v else 0) ≤
      w v*max (4*τ-inclusion θ inside v) 0 := by
    by_cases hm : ∀ i, inside i v = false
    · have hp : inclusion θ inside v = 0 := by
        unfold inclusion
        apply Finset.sum_eq_zero
        intro i hi
        simp [hm i]
      rw [if_pos hm, hp, sub_zero]
      have ht : 4*τ ≤ max (4*τ) 0 := le_max_left _ _
      have hh := mul_le_mul_of_nonneg_left ht (hw v)
      nlinarith
    · rw [if_neg hm, mul_zero]
      exact mul_nonneg (hw v) (le_max_right _ _)
  have htotal : 4*τ*missedWeight w inside ≤ 4*bar*(1/2-2*bar) := by
    calc
      _ = ∑ v, 4*τ*(if ∀ i, inside i v = false then w v else 0) := by
        unfold missedWeight
        rw [Finset.mul_sum]
      _ ≤ ∑ v, w v*max (4*τ-inclusion θ inside v) 0 := by
        apply Finset.sum_le_sum
        intro v hv
        exact hlocal v
      _ ≤ _ := hcover
  have hmiss : missedWeight w inside < 7/100 := by
    by_contra hn
    have hl : (7 : ℝ)/100 ≤ missedWeight w inside := le_of_not_gt hn
    have hp := mul_nonneg (le_of_lt hτpos) (sub_nonneg.mpr hl)
    nlinarith
  have hthreshold : 0 < 4*τ-2/25 := by linarith
  have hlocal2 (v : V) : (4*τ-2/25)*
      (if inclusion θ inside v < 2/25 then w v else 0) ≤
      w v*max (4*τ-inclusion θ inside v) 0 := by
    by_cases hm : inclusion θ inside v < 2/25
    · rw [if_pos hm]
      have hh : 4*τ-2/25 ≤ max (4*τ-inclusion θ inside v) 0 :=
        le_trans (by linarith) (le_max_left _ _)
      have hp := mul_le_mul_of_nonneg_left hh (hw v)
      nlinarith
    · rw [if_neg hm, mul_zero]
      exact mul_nonneg (hw v) (le_max_right _ _)
  have htotal2 : (4*τ-2/25)*lowInclusionWeight θ w inside ≤
      4*bar*(1/2-2*bar) := by
    calc
      _ = ∑ v, (4*τ-2/25)*
          (if inclusion θ inside v < 2/25 then w v else 0) := by
        unfold lowInclusionWeight
        rw [Finset.mul_sum]
      _ ≤ ∑ v, w v*max (4*τ-inclusion θ inside v) 0 := by
        apply Finset.sum_le_sum
        intro v hv
        exact hlocal2 v
      _ ≤ _ := hcover
  have hlow : lowInclusionWeight θ w inside < 9/100 := by
    by_contra hn
    have hl : (9 : ℝ)/100 ≤ lowInclusionWeight θ w inside := le_of_not_gt hn
    have hp := mul_nonneg (le_of_lt hthreshold) (sub_nonneg.mpr hl)
    nlinarith
  exact ⟨hmiss, hlow⟩

/-- A finite probability-weighted mean is attained or exceeded on its support. -/
theorem exists_ge_weighted_mean {I : Type*} [Fintype I] (θ b : I → ℝ) (bar : ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1)
    (hbar : ∑ i, θ i*b i = bar) : ∃ i, 0 < θ i ∧ bar ≤ b i := by
  classical
  have hspos : 0 < ∑ i, θ i := by rw [hsum]; norm_num
  have hex : ∃ i ∈ (Finset.univ : Finset I), 0 < θ i := by
    apply Finset.exists_lt_of_sum_lt (f := fun _ => 0) (g := θ)
    simpa using hspos
  obtain ⟨i, hi, hpos⟩ := hex
  by_contra hn
  push Not at hn
  have hle : ∀ j ∈ (Finset.univ : Finset I), θ j*b j ≤ θ j*bar := by
    intro j hj
    by_cases hp : 0 < θ j
    · have hb := hn j hp
      nlinarith
    · have hz : θ j=0 := le_antisymm (not_lt.mp hp) (hθ j)
      simp [hz]
  have hlt : ∃ j ∈ (Finset.univ : Finset I), θ j*b j < θ j*bar := by
    refine ⟨i, hi, ?_⟩
    have hb := hn i hpos
    nlinarith
  have hh := Finset.sum_lt_sum hle hlt
  rw [hbar, ← Finset.sum_mul, hsum] at hh
  linarith

open Classical in
/-- A graph-level, arbitrary-support near-sharp consequence: the chosen
bipartite cores miss less than 7% of the weight, all but less than 9% have
inclusion probability at least 2/25, and one profile has a core of weight
at least 319/500 capturing all but at most 11/500 of that profile. -/
theorem global_near_sharp_cores {I V : Type*} [Fintype I] [Fintype V]
    (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (θ : I → ℝ) (w : V → ℝ) (x y : I → V → ℝ) (b : I → ℝ) (β bar τ : ℝ)
    (hθ : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1) (hw : ∀ v, 0 ≤ w v)
    (hx : ∀ i v, 0 ≤ x i v) (hy : ∀ i v, 0 ≤ y i v)
    (hprofile : ∀ i v, w v = x i v+y i v)
    (hxm : ∀ i, ∑ v, x i v = 1/2) (hym : ∀ i, ∑ v, y i v = 1/2)
    (hβ : (1 : ℝ)/50 ≤ β) (hglobal : ∀ i, β ≤ energy G (y i))
    (hb0 : ∀ i, 0 ≤ b i)
    (hout : ∀ i v, 0 < y i v → b i ≤ potential G (x i) v)
    (hbar : ∑ i, θ i*b i = bar)
    (hnear : 12*β-1/1000 ≤ bar) (hτ : τ=(bar-4*β)/2)
    (hstat : ∀ v, ∑ i, θ i * max (b i-potential G (x i) v) 0 = τ) :
    ∃ u v : I → V,
      (∀ i, G.Adj (u i) (v i)) ∧
      (∀ i, G.IsIndepSet (G.neighborSet (u i)) ∧
            G.IsIndepSet (G.neighborSet (v i))) ∧
      missedWeight w (fun i z => decide (z ∈ core G (u i) (v i))) < 7/100 ∧
      lowInclusionWeight θ w (fun i z => decide (z ∈ core G (u i) (v i))) < 9/100 ∧
      ∃ i, 0 < θ i ∧ 319/500 ≤ (∑ z ∈ core G (u i) (v i), w z) ∧
        (∑ z ∈ Finset.univ \ core G (u i) (v i), x i z) ≤ 11/500 := by
  classical
  have hβpos : 0 < β := by linarith
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => le_of_lt (hθ i)
  obtain ⟨hb1, u, v, hadj, hindep, hweight, hrem, hcover⟩ :=
    global_optima_core_cover G hfree θ w x y b β bar τ hθ0 hsum hw hx hy hprofile
      hxm hym hβpos hglobal hb0 hout hbar hstat
  let inside : I → V → Bool := fun i z => decide (z ∈ core G (u i) (v i))
  have hcover' : (∑ z, w z*max (4*τ-inclusion θ inside z) 0) ≤
      4*bar*(1/2-2*bar) := by
    simpa [inside, inclusion] using hcover
  have hbarupper : bar ≤ 1/4 := by
    calc
      bar = ∑ i, θ i*b i := hbar.symm
      _ ≤ ∑ i, θ i*(1/4) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hb1 i) (hθ0 i)
      _ = (∑ i, θ i)*(1/4) := by rw [Finset.sum_mul]
      _ = 1/4 := by rw [hsum]; norm_num
  obtain ⟨hmiss, hlow⟩ :=
    near_sharp_core_coverage θ w inside β bar τ hw hβ hbarupper hnear hτ hcover'
  obtain ⟨i, hipos, hbig⟩ := exists_ge_weighted_mean θ b bar hθ0 hsum hbar
  obtain ⟨_, _, _, _, hcoremass, hcorerem⟩ :=
    near_sharp_numerics β bar τ (bar*(1/2-2*bar)) hβ hbarupper hnear hτ le_rfl
  refine ⟨u, v, hadj, hindep, hmiss, hlow, i, hipos, ?_, ?_⟩
  · have hh := hweight i
    linarith
  · have hh := hrem i
    linarith

/-- The sharper explicit numerical consequences at exact equality. -/
theorem sharp_numerics (β bar τ D : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (_hbar : bar ≤ 1/4)
    (heq : bar=12*β) (hτ : τ=(bar-4*β)/2)
    (hD : D ≤ bar*(1/2-2*bar)) :
    D ≤ (3/50)*τ ∧ 4*D ≤ (2/25)*(4*τ-2/25) ∧
    16/25 ≤ 2*bar+8*β := by
  have hp : 0 ≤ β*(β-1/50) := mul_nonneg (by linarith) (by linarith)
  constructor
  · nlinarith
  constructor
  · nlinarith
  · linarith

/-- Exact binomial/probability tail used to select 100 genuine cores. -/
theorem sample_100_tail : ((23 : ℝ)/25)^100 < 1/4000 := by
  norm_num

#print axioms weighted_degree_cauchy
#print axioms weighted_edge_witness
#print axioms pointwise_cover
#print axioms neighbor_core
#print axioms directed_edge_weight_sum
#print axioms directed_edge_second_moment
#print axioms complement_edge_witness
#print axioms core_from_global_complement
#print axioms weighted_variance
#print axioms averaged_core_loss
#print axioms integrated_pointwise_cover
#print axioms all_action_cover_integrated
#print axioms global_optima_core_cover
#print axioms near_sharp_numerics
#print axioms approximate_near_sharp_numerics
#print axioms near_sharp_core_coverage
#print axioms exists_ge_weighted_mean
#print axioms global_near_sharp_cores
#print axioms sharp_numerics
#print axioms sample_100_tail

end CoreNumerics
