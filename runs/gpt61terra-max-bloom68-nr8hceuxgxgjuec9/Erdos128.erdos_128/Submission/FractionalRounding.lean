import FormalConjecturesUtil

/-!
# Fractional rounding for finite simple graphs

The quadratic edge objective is summed over unordered edges.  A mass-preserving
exchange at two coordinates has nonpositive quadratic coefficient.  This file
is independent of the Erdős 128 specification.
-/

namespace FractionalRounding

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- The product of the values at the two ends of an unordered pair. -/
def edgeProduct (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => f x * f y, fun x y => mul_comm (f x) (f y)⟩

omit [Fintype V] in
@[simp] theorem edgeProduct_mk (f : V → ℝ) (x y : V) :
    edgeProduct f s(x, y) = f x * f y := rfl

/-- The mixed term in the expansion of an edge product. -/
def edgeCross (f d : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => f x * d y + d x * f y, by
    intro x y
    ring⟩

omit [Fintype V] in
@[simp] theorem edgeCross_mk (f d : V → ℝ) (x y : V) :
    edgeCross f d s(x, y) = f x * d y + d x * f y := rfl

/-- Fractional edge cost, counting each edge exactly once. -/
noncomputable def edgeCost (G : SimpleGraph V) (f : V → ℝ) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, edgeProduct f e

/-- The cost agrees with the explicit unordered-edge sum for any chosen
finite enumeration of the edge set. -/
theorem edgeCost_as_sum (G : SimpleGraph V) [Fintype G.edgeSet] (f : V → ℝ) :
    edgeCost G f = ∑ e ∈ G.edgeFinset, edgeProduct f e := by
  classical
  unfold edgeCost
  refine Finset.sum_congr ?_ ?_
  · ext e
    simp only [SimpleGraph.mem_edgeFinset]
  · intro e he
    rfl

/-- The coefficient of the linear term in the edge-cost expansion. -/
noncomputable def edgeLinear (G : SimpleGraph V) (f d : V → ℝ) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, edgeCross f d e

/-- Direction which adds mass at `u` and removes the same mass at `v`. -/
noncomputable def direction (u v : V) : V → ℝ := by
  classical
  exact fun x => (if x = u then 1 else 0) - (if x = v then 1 else 0)

/-- Transfer `t` units of mass from `v` to `u`. -/
noncomputable def exchange (f : V → ℝ) (u v : V) (t : ℝ) : V → ℝ :=
  fun x => f x + t * direction u v x

@[simp] theorem sum_direction (u v : V) : ∑ x, direction u v x = 0 := by
  classical
  simp [direction, Finset.sum_sub_distrib]

/-- Exchanges preserve total mass, for every real transfer amount. -/
theorem sum_exchange (f : V → ℝ) (u v : V) (t : ℝ) :
    ∑ x, exchange f u v t x = ∑ x, f x := by
  classical
  simp [exchange, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact quadratic expansion of the unordered-edge objective. -/
theorem edgeCost_exchange (G : SimpleGraph V) (f : V → ℝ) (u v : V) (t : ℝ) :
    edgeCost G (exchange f u v t) =
      edgeCost G f + t * edgeLinear G f (direction u v) +
        t ^ 2 * edgeCost G (direction u v) := by
  classical
  simp only [edgeCost, edgeLinear, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    simp only [edgeProduct_mk, edgeCross_mk, exchange]
    ring

/-- For a loopless graph, the quadratic coefficient of a two-coordinate exchange
is nonpositive. This includes the affine case where the two vertices are not adjacent. -/
theorem edgeCost_direction_nonpos (G : SimpleGraph V) (u v : V) :
    edgeCost G (direction u v) ≤ 0 := by
  classical
  apply Finset.sum_nonpos
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x ≠ y := (SimpleGraph.mem_edgeFinset.mp he).ne
    simp only [edgeProduct_mk, direction]
    split_ifs <;> simp_all

/-- The zero-one adjacency weight of a simple graph. -/
noncomputable def adjacencyWeight (G : SimpleGraph V) (u v : V) : ℝ := by
  classical
  exact if G.Adj u v then 1 else 0

/-- For distinct exchanged vertices, the quadratic coefficient is precisely
minus the adjacency indicator: zero for a nonedge and minus one for an edge. -/
theorem edgeCost_direction_eq_neg_adjacencyWeight (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) :
    edgeCost G (direction u v) = -adjacencyWeight G u v := by
  classical
  have hterm (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      edgeProduct (direction u v) e = if e = s(u, v) then -1 else 0 := by
    induction e using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := (SimpleGraph.mem_edgeFinset.mp he).ne
      simp only [edgeProduct_mk]
      by_cases hxu : x = u <;> by_cases hxv : x = v <;>
      by_cases hyu : y = u <;> by_cases hyv : y = v <;>
        simp_all [direction]
  calc
    edgeCost G (direction u v) =
        ∑ e ∈ G.edgeFinset, (if e = s(u, v) then (-1 : ℝ) else 0) := by
      unfold edgeCost
      exact Finset.sum_congr rfl hterm
    _ = if s(u, v) ∈ G.edgeFinset then (-1 : ℝ) else 0 := by simp
    _ = -adjacencyWeight G u v := by
      by_cases h : G.Adj u v <;> simp [adjacencyWeight, h]

/-- The exchange objective is exactly affine for a nonedge. -/
theorem edgeCost_exchange_of_not_adj (G : SimpleGraph V) (f : V → ℝ)
    {u v : V} (hne : u ≠ v) (hnot : ¬ G.Adj u v) (t : ℝ) :
    edgeCost G (exchange f u v t) = edgeCost G f + t * edgeLinear G f (direction u v) := by
  rw [edgeCost_exchange, edgeCost_direction_eq_neg_adjacencyWeight G hne]
  classical
  simp [adjacencyWeight, hnot]

/-- An adjacent pair contributes the strictly concave term `-t²`. -/
theorem edgeCost_exchange_of_adj (G : SimpleGraph V) (f : V → ℝ)
    {u v : V} (hadj : G.Adj u v) (t : ℝ) :
    edgeCost G (exchange f u v t) =
      edgeCost G f + t * edgeLinear G f (direction u v) - t ^ 2 := by
  rw [edgeCost_exchange, edgeCost_direction_eq_neg_adjacencyWeight G hadj.ne]
  classical
  simp only [adjacencyWeight, hadj, if_true]
  ring

/-- A concave quadratic cannot exceed its value at zero at both endpoints
of an interval containing zero in its interior. -/
theorem concave_quadratic_endpoint {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 0) :
    b * d + b ^ 2 * c ≤ 0 ∨ (-a) * d + (-a) ^ 2 * c ≤ 0 := by
  by_contra h
  push Not at h
  have hpos : 0 < a * (b * d + b ^ 2 * c) + b * ((-a) * d + (-a) ^ 2 * c) :=
    add_pos (mul_pos ha h.1) (mul_pos hb h.2)
  have hneg : a * b * (a + b) * c ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
  have hid : a * (b * d + b ^ 2 * c) + b * ((-a) * d + (-a) ^ 2 * c) =
      a * b * (a + b) * c := by ring
  linarith

/-- At least one of the two opposite exchange endpoints does not increase cost. -/
theorem edgeCost_exchange_endpoint (G : SimpleGraph V) (f : V → ℝ)
    {u v : V} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    edgeCost G (exchange f u v b) ≤ edgeCost G f ∨
      edgeCost G (exchange f u v (-a)) ≤ edgeCost G f := by
  classical
  have hc := edgeCost_direction_nonpos G u v
  have h := concave_quadratic_endpoint ha hb hc
    (d := edgeLinear G f (direction u v))
  rw [edgeCost_exchange, edgeCost_exchange]
  rcases h with h | h
  · left; linarith
  · right; linarith


/-- Every coordinate lies in the unit interval. -/
def InUnitCube (f : V → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- Exactly the coordinates strictly between zero and one. -/
noncomputable def fractional (f : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => 0 < f x ∧ f x < 1)

@[simp] theorem mem_fractional (f : V → ℝ) (x : V) :
    x ∈ fractional f ↔ 0 < f x ∧ f x < 1 := by
  classical
  simp [fractional]

omit [Fintype V] in
@[simp] theorem exchange_left (f : V → ℝ) {u v : V} (hne : u ≠ v) (t : ℝ) :
    exchange f u v t u = f u + t := by
  classical
  simp [exchange, direction, hne]

omit [Fintype V] in
@[simp] theorem exchange_right (f : V → ℝ) {u v : V} (hne : u ≠ v) (t : ℝ) :
    exchange f u v t v = f v - t := by
  classical
  simp [exchange, direction, Ne.symm hne, sub_eq_add_neg]

omit [Fintype V] in
/-- An exchange leaves all other coordinates unchanged. -/
theorem exchange_other (f : V → ℝ) {u v x : V} (hu : x ≠ u) (hv : x ≠ v) (t : ℝ) :
    exchange f u v t x = f x := by
  classical
  simp [exchange, direction, hu, hv]

omit [Fintype V] in
/-- An exchange stays in the cube when these four bounds ensure that both
changed coordinates remain in their respective intervals. -/
theorem exchange_inUnitCube (f : V → ℝ) {u v : V} (hne : u ≠ v)
    (hf : InUnitCube f) (t : ℝ)
    (h₁ : -f u ≤ t) (h₂ : t ≤ 1 - f u)
    (h₃ : f v - 1 ≤ t) (h₄ : t ≤ f v) :
    InUnitCube (exchange f u v t) := by
  intro x
  by_cases hxu : x = u
  · subst x
    rw [exchange_left f hne]
    constructor <;> linarith
  by_cases hxv : x = v
  · subst x
    rw [exchange_right f hne]
    constructor <;> linarith
  · rw [exchange_other f hxu hxv]
    exact hf x

omit [Fintype V] in
/-- A positive endpoint exchange stays feasible and puts a changed coordinate
at a boundary. -/
theorem exchange_up_feasible (f : V → ℝ) {u v : V} (hne : u ≠ v)
    (hf : InUnitCube f) :
    let b := min (1 - f u) (f v)
    InUnitCube (exchange f u v b) ∧
      (exchange f u v b u = 1 ∨ exchange f u v b v = 0) := by
  dsimp only
  have hu := hf u
  have hv := hf v
  have hb₁ : min (1 - f u) (f v) ≤ 1 - f u := min_le_left _ _
  have hb₂ : min (1 - f u) (f v) ≤ f v := min_le_right _ _
  have hb₀ : 0 ≤ min (1 - f u) (f v) := le_min (by linarith) hv.1
  constructor
  · apply exchange_inUnitCube f hne hf
    all_goals linarith
  · rcases min_choice (1 - f u) (f v) with h | h
    · left
      rw [exchange_left f hne, h]
      ring
    · right
      rw [exchange_right f hne, h]
      ring

omit [Fintype V] in
/-- A negative endpoint exchange stays feasible and puts a changed coordinate
at a boundary. -/
theorem exchange_down_feasible (f : V → ℝ) {u v : V} (hne : u ≠ v)
    (hf : InUnitCube f) :
    let a := min (f u) (1 - f v)
    InUnitCube (exchange f u v (-a)) ∧
      (exchange f u v (-a) u = 0 ∨ exchange f u v (-a) v = 1) := by
  dsimp only
  have hu := hf u
  have hv := hf v
  have ha₁ : min (f u) (1 - f v) ≤ f u := min_le_left _ _
  have ha₂ : min (f u) (1 - f v) ≤ 1 - f v := min_le_right _ _
  have ha₀ : 0 ≤ min (f u) (1 - f v) := le_min hu.1 (by linarith)
  constructor
  · apply exchange_inUnitCube f hne hf
    all_goals linarith
  · rcases min_choice (f u) (1 - f v) with h | h
    · left
      rw [exchange_left f hne, h]
      ring
    · right
      rw [exchange_right f hne, h]
      ring

/-- An exchange between fractional coordinates fixes every coordinate that
was already integral. -/
theorem exchange_fixed_integral (f : V → ℝ) {u v : V} (t : ℝ)
    (hu : u ∈ fractional f) (hv : v ∈ fractional f) :
    ∀ x, x ∉ fractional f → exchange f u v t x = f x := by
  intro x hx
  have hxu : x ≠ u := by
    intro h
    apply hx
    simpa [h] using hu
  have hxv : x ≠ v := by
    intro h
    apply hx
    simpa [h] using hv
  exact exchange_other f hxu hxv t

/-- If the two exchanged coordinates were fractional, no new fractional
coordinate is created. -/
theorem fractional_exchange_subset (f : V → ℝ) {u v : V} (t : ℝ)
    (hu : u ∈ fractional f) (hv : v ∈ fractional f) :
    fractional (exchange f u v t) ⊆ fractional f := by
  intro x hx
  by_cases hxu : x = u
  · simpa [hxu] using hu
  by_cases hxv : x = v
  · simpa [hxv] using hv
  · rw [mem_fractional] at hx ⊢
    rwa [exchange_other f hxu hxv] at hx

/-- If an exchange of fractional coordinates makes one integral, the
fractional set strictly decreases. -/
theorem fractional_exchange_ssubset (f : V → ℝ) {u v : V} (t : ℝ)
    (hu : u ∈ fractional f) (hv : v ∈ fractional f)
    (hboundary : u ∉ fractional (exchange f u v t) ∨
      v ∉ fractional (exchange f u v t)) :
    fractional (exchange f u v t) ⊂ fractional f := by
  have hsub := fractional_exchange_subset f t hu hv
  apply (Finset.ssubset_iff_of_subset hsub).2
  rcases hboundary with h | h
  · exact ⟨u, hu, h⟩
  · exact ⟨v, hv, h⟩

/-- One rounding step preserves the total mass and the unit cube, does not
increase cost, and strictly decreases the fractional-coordinate set. -/
theorem exchange_rounding_step (G : SimpleGraph V) (f : V → ℝ)
    (hf : InUnitCube f) {u v : V} (hne : u ≠ v)
    (hu : u ∈ fractional f) (hv : v ∈ fractional f) :
    ∃ g : V → ℝ, InUnitCube g ∧ (∑ x, g x) = ∑ x, f x ∧
      edgeCost G g ≤ edgeCost G f ∧ fractional g ⊂ fractional f ∧
      ∀ x, x ∉ fractional f → g x = f x := by
  let a := min (f u) (1 - f v)
  let b := min (1 - f u) (f v)
  have hu' := (mem_fractional f u).1 hu
  have hv' := (mem_fractional f v).1 hv
  have ha : 0 < a := lt_min hu'.1 (by linarith)
  have hb : 0 < b := lt_min (by linarith) hv'.1
  rcases edgeCost_exchange_endpoint G f ha hb with hcost | hcost
  · have hfeas := exchange_up_feasible f hne hf
    change InUnitCube (exchange f u v b) ∧
      (exchange f u v b u = 1 ∨ exchange f u v b v = 0) at hfeas
    refine ⟨exchange f u v b, hfeas.1, sum_exchange f u v b, hcost, ?_,
      exchange_fixed_integral f b hu hv⟩
    apply fractional_exchange_ssubset f b hu hv
    rcases hfeas.2 with h | h
    · left; simp [mem_fractional, h]
    · right; simp [mem_fractional, h]
  · have hfeas := exchange_down_feasible f hne hf
    change InUnitCube (exchange f u v (-a)) ∧
      (exchange f u v (-a) u = 0 ∨ exchange f u v (-a) v = 1) at hfeas
    refine ⟨exchange f u v (-a), hfeas.1, sum_exchange f u v (-a), hcost, ?_,
      exchange_fixed_integral f (-a) hu hv⟩
    apply fractional_exchange_ssubset f (-a) hu hv
    rcases hfeas.2 with h | h
    · left; simp [mem_fractional, h]
    · right; simp [mem_fractional, h]


/-- Iterating exchanges terminates with at most one fractional coordinate.
Previously integral coordinates are unchanged, the sum is unchanged, and the
unordered-edge cost does not increase. -/
theorem round_to_almost_integral (G : SimpleGraph V) (f : V → ℝ)
    (hf : InUnitCube f) :
    ∃ g : V → ℝ, InUnitCube g ∧ (∑ x, g x) = ∑ x, f x ∧
      edgeCost G g ≤ edgeCost G f ∧ fractional g ⊆ fractional f ∧
      (fractional g).card ≤ 1 ∧ ∀ x, x ∉ fractional f → g x = f x := by
  classical
  have hmain : ∀ k : ℕ, ∀ f : V → ℝ, (fractional f).card = k → InUnitCube f →
      ∃ g : V → ℝ, InUnitCube g ∧ (∑ x, g x) = ∑ x, f x ∧
        edgeCost G g ≤ edgeCost G f ∧ fractional g ⊆ fractional f ∧
        (fractional g).card ≤ 1 ∧ ∀ x, x ∉ fractional f → g x = f x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro f hcard hf
      by_cases hsmall : (fractional f).card ≤ 1
      · exact ⟨f, hf, rfl, le_rfl, Finset.Subset.rfl, hsmall, fun _ _ => rfl⟩
      · obtain ⟨u, v, hu, hv, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (fractional f).card)
        obtain ⟨g, hg, hsum, hcost, hsub, hfixed⟩ := exchange_rounding_step G f hf hne hu hv
        have hlt : (fractional g).card < k := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        obtain ⟨q, hq, hqsum, hqcost, hqsub, hqcard, hqfixed⟩ :=
          ih _ hlt g rfl hg
        refine ⟨q, hq, hqsum.trans hsum, hqcost.trans hcost,
          hqsub.trans hsub.subset, hqcard, ?_⟩
        intro x hx
        have hxg : x ∉ fractional g := fun hxg => hx (hsub.subset hxg)
        exact (hqfixed x hxg).trans (hfixed x hx)
  exact hmain (fractional f).card f rfl hf

/-- The set of coordinates that are already one. -/
noncomputable def ones (f : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => f x = 1)

@[simp] theorem mem_ones (f : V → ℝ) (x : V) : x ∈ ones f ↔ f x = 1 := by
  classical
  simp [ones]

/-- The real-valued indicator of a finite vertex set. -/
noncomputable def characteristic (s : Finset V) : V → ℝ := by
  classical
  exact fun x => if x ∈ s then 1 else 0

@[simp] theorem sum_characteristic (s : Finset V) :
    (∑ x, characteristic s x) = (s.card : ℝ) := by
  classical
  simp [characteristic]

/-- Rounding a vector down to its one-coordinates is pointwise dominated by it. -/
theorem characteristic_ones_le (f : V → ℝ) (hf : InUnitCube f) :
    ∀ x, 0 ≤ characteristic (ones f) x ∧ characteristic (ones f) x ≤ f x := by
  classical
  intro x
  by_cases hx : f x = 1
  · simp [characteristic, hx]
  · simp [characteristic, hx, (hf x).1]

/-- The zero vector has zero edge cost. -/
@[simp] theorem edgeCost_zero (G : SimpleGraph V) :
    edgeCost G (fun _ => 0) = 0 := by
  classical
  unfold edgeCost
  apply Finset.sum_eq_zero
  intro e he
  induction e using Sym2.ind with
  | h x y => simp

/-- An empty edge set contributes zero cost, regardless of the vector. -/
theorem edgeCost_eq_zero_of_edgeSet_empty (G : SimpleGraph V) (f : V → ℝ)
    (hG : G.edgeSet = ∅) : edgeCost G f = 0 := by
  classical
  unfold edgeCost
  apply Finset.sum_eq_zero
  intro e he
  have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  simp [hG] at he'

/-- An edgeless graph has zero edge cost for every vector. -/
@[simp] theorem edgeCost_bot (f : V → ℝ) :
    edgeCost (⊥ : SimpleGraph V) f = 0 :=
  edgeCost_eq_zero_of_edgeSet_empty ⊥ f SimpleGraph.edgeSet_bot

/-- A graph with exactly one edge has exactly that edge's product as its cost.
This also records the normalization: no extra factor of two is present. -/
theorem edgeCost_single_edge (u v : V) (hne : u ≠ v) (f : V → ℝ) :
    edgeCost (SimpleGraph.edge u v) f = f u * f v := by
  classical
  rw [edgeCost_as_sum]
  have hfin : (SimpleGraph.edge u v).edgeFinset = {s(u, v)} := by
    ext e
    simp [SimpleGraph.edgeSet_edge_of_ne hne]
  rw [hfin]
  simp

/-- Edge cost is nonnegative on nonnegative vectors. -/
theorem edgeCost_nonneg (G : SimpleGraph V) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ edgeCost G f := by
  classical
  apply Finset.sum_nonneg
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    simpa using mul_nonneg (hf x) (hf y)

/-- Coordinatewise monotonicity of fractional edge cost on nonnegative vectors. -/
theorem edgeCost_mono (G : SimpleGraph V) {f g : V → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    edgeCost G f ≤ edgeCost G g := by
  classical
  unfold edgeCost
  apply Finset.sum_le_sum
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    simp only [edgeProduct_mk]
    exact mul_le_mul (hfg x) (hfg y) (hf y) (le_trans (hf x) (hfg x))

/-- The fractional edge cost of a set indicator is exactly the number of
edges of the induced subgraph, counting each unordered edge once. -/
theorem edgeCost_characteristic (G : SimpleGraph V) (s : Finset V) :
    edgeCost G (characteristic s) = ((G.induce (s : Set V)).edgeSet.ncard : ℝ) := by
  classical
  have hcount : (G.induce (s : Set V)).edgeSet.ncard =
      {e ∈ G.edgeFinset | e.toFinset ⊆ s}.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_filter_edgeFinset_toFinset_subset]
  rw [hcount, Finset.card_eq_sum_ones]
  simp only [Nat.cast_sum, Finset.sum_filter]
  unfold edgeCost
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
      simp [characteristic, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, hx, hy]


/-- For a feasible vector, the total mass is the number of one-coordinates
plus the mass on its fractional coordinates. -/
theorem sum_eq_card_ones_add_fractional (f : V → ℝ) (hf : InUnitCube f) :
    (∑ x, f x) = ((ones f).card : ℝ) + ∑ x ∈ fractional f, f x := by
  classical
  have hpoint (x : V) : f x = characteristic (ones f) x +
      (if x ∈ fractional f then f x else 0) := by
    by_cases hx : x ∈ fractional f
    · have hxone : f x ≠ 1 := ne_of_lt ((mem_fractional f x).1 hx).2
      simp [characteristic, hx, hxone]
    · have hval : f x = 0 ∨ f x = 1 := by
        by_contra h
        have h0 : f x ≠ 0 := by tauto
        have h1 : f x ≠ 1 := by tauto
        have hb := hf x
        apply hx
        rw [mem_fractional]
        exact ⟨lt_of_le_of_ne hb.1 (Ne.symm h0), lt_of_le_of_ne hb.2 h1⟩
      rcases hval with h0 | h1
      · simp [characteristic, hx, h0]
      · simp [characteristic, hx, h1]
  calc
    (∑ x, f x) = ∑ x, (characteristic (ones f) x +
        (if x ∈ fractional f then f x else 0)) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hpoint x
    _ = ((ones f).card : ℝ) + ∑ x ∈ fractional f, f x := by
          rw [Finset.sum_add_distrib, sum_characteristic, ← Finset.sum_filter]
          simp [fractional]

/-- If at most one coordinate is fractional, the count of one-coordinates
is the integer part of the total mass. -/
theorem card_ones_bounds (f : V → ℝ) (hf : InUnitCube f)
    (hsmall : (fractional f).card ≤ 1) :
    ((ones f).card : ℝ) ≤ ∑ x, f x ∧
      (∑ x, f x) < ((ones f).card : ℝ) + 1 := by
  classical
  have hsum := sum_eq_card_ones_add_fractional f hf
  have hres0 : 0 ≤ ∑ x ∈ fractional f, f x := by
    apply Finset.sum_nonneg
    intro x hx
    exact (hf x).1
  have hres1 : (∑ x ∈ fractional f, f x) < 1 := by
    rcases (fractional f).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · have hsingle : fractional f = {x} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hx, fun y hy => (Finset.card_le_one_iff.mp hsmall) hy hx⟩
      simpa [hsingle] using ((mem_fractional f x).1 hx).2
  constructor <;> linarith

/-- In particular, if the total mass is half the number of vertices, rounding
down the unique remaining fractional coordinate leaves exactly floor(n/2) ones. -/
theorem card_ones_half (f : V → ℝ) (hf : InUnitCube f)
    (hsmall : (fractional f).card ≤ 1)
    (hsum : (∑ x, f x) = (Fintype.card V : ℝ) / 2) :
    (ones f).card = Fintype.card V / 2 := by
  have ⟨hlo, hhi⟩ := card_ones_bounds f hf hsmall
  rw [hsum] at hlo hhi
  have hlo' : (2 : ℝ) * ((ones f).card : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
  have hhi' : (Fintype.card V : ℝ) < 2 * ((ones f).card : ℝ) + 2 := by linarith
  have hnlo : 2 * (ones f).card ≤ Fintype.card V := by exact_mod_cast hlo'
  have hnhi : Fintype.card V < 2 * (ones f).card + 2 := by exact_mod_cast hhi'
  omega

/-- For half-mass input, the total fractional mass is exactly half of the
parity of the number of vertices. -/
theorem half_mass_fractional_remainder (f : V → ℝ) (hf : InUnitCube f)
    (hsmall : (fractional f).card ≤ 1)
    (hsum : (∑ x, f x) = (Fintype.card V : ℝ) / 2) :
    (∑ x ∈ fractional f, f x) = ((Fintype.card V % 2 : ℕ) : ℝ) / 2 := by
  have hdecomp := sum_eq_card_ones_add_fractional f hf
  have hcard := card_ones_half f hf hsmall hsum
  have hdiv : Fintype.card V = 2 * (Fintype.card V / 2) + Fintype.card V % 2 := by omega
  have hdiv' : (Fintype.card V : ℝ) =
      2 * ((Fintype.card V / 2 : ℕ) : ℝ) + ((Fintype.card V % 2 : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  rw [hsum, hcard] at hdecomp
  linarith

/-- The endpoint after exchange is fully integral when `n` is even; when `n`
is odd it has exactly one fractional coordinate, and that coordinate is `1/2`. -/
theorem half_mass_fractional_structure (f : V → ℝ) (hf : InUnitCube f)
    (hsmall : (fractional f).card ≤ 1)
    (hsum : (∑ x, f x) = (Fintype.card V : ℝ) / 2) :
    (fractional f).card = Fintype.card V % 2 ∧
      ∀ x ∈ fractional f, f x = 1 / 2 := by
  classical
  have hres := half_mass_fractional_remainder f hf hsmall hsum
  rcases (fractional f).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · have hreal : ((Fintype.card V % 2 : ℕ) : ℝ) = 0 := by
      simp [hempty] at hres
      linarith
    have hmod : Fintype.card V % 2 = 0 := by exact_mod_cast hreal
    constructor
    · simp [hempty, hmod]
    · intro y hy
      simp [hempty] at hy
  · have hsingle : fractional f = {x} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hx, fun y hy => (Finset.card_le_one_iff.mp hsmall) hy hx⟩
    have hfx : f x = ((Fintype.card V % 2 : ℕ) : ℝ) / 2 := by
      simpa [hsingle] using hres
    have hxpos : 0 < f x := ((mem_fractional f x).1 hx).1
    have hmodpos' : (0 : ℝ) < ((Fintype.card V % 2 : ℕ) : ℝ) := by linarith
    have hmodpos : 0 < Fintype.card V % 2 := by exact_mod_cast hmodpos'
    have hmod : Fintype.card V % 2 = 1 := by
      have hlt := Nat.mod_lt (Fintype.card V) (by decide : 0 < 2)
      omega
    have hxhalf : f x = (1 : ℝ) / 2 := by simpa [hmod] using hfx
    constructor
    · simp [hsingle, hmod]
    · intro y hy
      have hyx : y = x := by simpa [hsingle] using hy
      simpa [hyx] using hxhalf

/-- For half-mass input, the rounded vector has no fractional coordinates if
`n` is even and exactly one coordinate equal to `1/2` if `n` is odd. -/
theorem round_to_half_integral (G : SimpleGraph V) (f : V → ℝ)
    (hf : InUnitCube f) (hsum : (∑ x, f x) = (Fintype.card V : ℝ) / 2) :
    ∃ g : V → ℝ, InUnitCube g ∧ (∑ x, g x) = ∑ x, f x ∧
      edgeCost G g ≤ edgeCost G f ∧ fractional g ⊆ fractional f ∧
      (fractional g).card = Fintype.card V % 2 ∧
      (∀ x ∈ fractional g, g x = 1 / 2) ∧
      ∀ x, x ∉ fractional f → g x = f x := by
  obtain ⟨g, hg, hgsum, hcost, hsub, hsmall, hfixed⟩ := round_to_almost_integral G f hf
  have hstructure := half_mass_fractional_structure g hg hsmall (hgsum.trans hsum)
  exact ⟨g, hg, hgsum, hcost, hsub, hstructure.1, hstructure.2, hfixed⟩

/-- General round-down, including preservation of coordinates originally at
zero or one. The set size is the integer part of the mass. -/
theorem exists_set_round_down_preserving (G : SimpleGraph V) (f : V → ℝ)
    (hf : InUnitCube f) :
    ∃ s : Finset V, (s.card : ℝ) ≤ ∑ x, f x ∧ (∑ x, f x) < (s.card : ℝ) + 1 ∧
      ((G.induce (s : Set V)).edgeSet.ncard : ℝ) ≤ edgeCost G f ∧
      (∀ x, f x = 1 → x ∈ s) ∧ (∀ x, f x = 0 → x ∉ s) := by
  obtain ⟨g, hg, hsum, hcost, hsub, hsmall, hfixed⟩ := round_to_almost_integral G f hf
  have hbound := card_ones_bounds g hg hsmall
  have hchar := characteristic_ones_le g hg
  have hmono := edgeCost_mono G (fun x => (hchar x).1) (fun x => (hchar x).2)
  rw [edgeCost_characteristic] at hmono
  refine ⟨ones g, ?_, ?_, hmono.trans hcost, ?_, ?_⟩
  · rw [← hsum]; exact hbound.1
  · rw [← hsum]; exact hbound.2
  · intro x hx
    have hxf : x ∉ fractional f := by simp [hx]
    rw [mem_ones, hfixed x hxf, hx]
  · intro x hx
    have hxf : x ∉ fractional f := by simp [hx]
    rw [mem_ones, hfixed x hxf, hx]
    norm_num

/-- General round-down theorem: a set whose size is the integer part of the
mass has at most the original fractional edge cost. -/
theorem exists_set_round_down (G : SimpleGraph V) (f : V → ℝ) (hf : InUnitCube f) :
    ∃ s : Finset V, (s.card : ℝ) ≤ ∑ x, f x ∧ (∑ x, f x) < (s.card : ℝ) + 1 ∧
      ((G.induce (s : Set V)).edgeSet.ncard : ℝ) ≤ edgeCost G f := by
  obtain ⟨s, hlo, hhi, hcost, _, _⟩ := exists_set_round_down_preserving G f hf
  exact ⟨s, hlo, hhi, hcost⟩

/-- The general rounding theorem, expressed using the natural floor of the
fractional mass. -/
theorem exists_set_floor_mass (G : SimpleGraph V) (f : V → ℝ) (hf : InUnitCube f) :
    ∃ s : Finset V, s.card = ⌊∑ x, f x⌋₊ ∧
      ((G.induce (s : Set V)).edgeSet.ncard : ℝ) ≤ edgeCost G f := by
  obtain ⟨s, hlo, hhi, hcost⟩ := exists_set_round_down G f hf
  have hnonneg : 0 ≤ ∑ x, f x := le_trans (Nat.cast_nonneg _) hlo
  exact ⟨s, ((Nat.floor_eq_iff hnonneg).2 ⟨hlo, hhi⟩).symm, hcost⟩

/-- At integer mass `k`, the rounding yields a `k`-element set without
increasing the fractional cost. -/
theorem exists_set_of_integer_mass (G : SimpleGraph V) (f : V → ℝ)
    (hf : InUnitCube f) (k : ℕ) (hsum : (∑ x, f x) = (k : ℝ)) :
    ∃ s : Finset V, s.card = k ∧
      ((G.induce (s : Set V)).edgeSet.ncard : ℝ) ≤ edgeCost G f := by
  obtain ⟨s, hcard, hcost⟩ := exists_set_floor_mass G f hf
  refine ⟨s, ?_, hcost⟩
  simpa [hsum] using hcard

/-- Half-sized rounding, in its stronger cost-comparison form. -/
theorem exists_half_set_cost_le (G : SimpleGraph V) (f : V → ℝ)
    (hf : InUnitCube f) (hsum : (∑ x, f x) = (Fintype.card V : ℝ) / 2) :
    ∃ s : Finset V, s.card = Fintype.card V / 2 ∧
      ((G.induce (s : Set V)).edgeSet.ncard : ℝ) ≤ edgeCost G f := by
  obtain ⟨g, hg, hgsum, hcost, hsub, hsmall, hfixed⟩ := round_to_almost_integral G f hf
  have hchar := characteristic_ones_le g hg
  have hmono := edgeCost_mono G (fun x => (hchar x).1) (fun x => (hchar x).2)
  rw [edgeCost_characteristic] at hmono
  exact ⟨ones g, card_ones_half g hg hsmall (hgsum.trans hsum), hmono.trans hcost⟩

/-- Rounding a half-mass fractional solution of edge cost at most n²/50 gives
a set of exactly floor(n/2) vertices with at most n²/50 induced edges. -/
theorem fractional_rounding (G : SimpleGraph V) (f : V → ℝ)
    (hf : InUnitCube f) (hsum : (∑ x, f x) = (Fintype.card V : ℝ) / 2)
    (hcost : edgeCost G f ≤ (Fintype.card V : ℝ) ^ 2 / 50) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨s, hcard, hbound⟩ := exists_half_set_cost_le G f hf hsum
  have hreal : (50 : ℝ) * ((G.induce (s : Set V)).edgeSet.ncard : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 := by linarith
  have hnat : 50 * (G.induce (s : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
    exact_mod_cast hreal
  exact ⟨(s : Set V), by simpa using hcard, hnat⟩

/-- The same half-set theorem with the fractional objective written explicitly
as a sum over unordered edges. The finite-edge-set instance may be chosen
arbitrarily; it is available classically from the finiteness of `V`. -/
theorem fractional_rounding_explicit (G : SimpleGraph V) [Fintype G.edgeSet] (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hsum : (∑ x, f x) = (Fintype.card V : ℝ) / 2)
    (hcost : (∑ e ∈ G.edgeFinset, edgeProduct f e) ≤ (Fintype.card V : ℝ) ^ 2 / 50) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hc : edgeCost G f ≤ (Fintype.card V : ℝ) ^ 2 / 50 := by
    rw [edgeCost_as_sum G f]
    exact hcost
  exact fractional_rounding G f hf hsum hc

/-- A direct contrapositive useful for the Erdős 128 density hypothesis: if
every set of at least floor(n/2) vertices is too dense, then every feasible
half-mass vector has fractional edge cost strictly greater than n²/50. -/
theorem edgeCost_gt_of_dense_half_sets (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (f : V → ℝ) (hf : InUnitCube f)
    (hsum : (∑ x, f x) = (Fintype.card V : ℝ) / 2) :
    (Fintype.card V : ℝ) ^ 2 / 50 < edgeCost G f := by
  by_contra hcost
  obtain ⟨S, hcard, hedge⟩ := fractional_rounding G f hf hsum (le_of_not_gt hcost)
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by
    rw [hcard]
    omega
  have := hdense S hsize
  omega

end FractionalRounding

#print axioms FractionalRounding.edgeCost_direction_eq_neg_adjacencyWeight
#print axioms FractionalRounding.exchange_rounding_step
#print axioms FractionalRounding.round_to_almost_integral
#print axioms FractionalRounding.half_mass_fractional_structure
#print axioms FractionalRounding.round_to_half_integral
#print axioms FractionalRounding.exists_set_round_down_preserving
#print axioms FractionalRounding.exists_set_round_down
#print axioms FractionalRounding.exists_set_of_integer_mass
#print axioms FractionalRounding.fractional_rounding
#print axioms FractionalRounding.fractional_rounding_explicit
#print axioms FractionalRounding.edgeCost_gt_of_dense_half_sets
