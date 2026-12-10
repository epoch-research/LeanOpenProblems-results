import Submission.Defs
import Submission.Clusters

/-!
# Short routing in an expanding finite cluster

Cuts and degrees are **unweighted** and are measured inside the original cluster `C`.
A forbidden graph `F` need not be contained in `G`: only its edges in `G` matter.
The residual graph has vertex type `C \ W`, not the whole ambient vertex type.

* `resilient_of_maxDegree` gives connectivity, minimum degree and diameter after both deletions.
* `exists_short_path` returns an ambient simple walk with certified avoidance.
* `greedy_step` and `degree_after_step` can be used with an external routing state.
* `exists_routing` handles an entire list, including history-dependent exclusions.
* `colorExtra` implements same-color avoidance; `card_colorExtra_le` gives its budget.

All expansion, degree and length cutoffs are real, so they can be used directly
with the cluster estimates. `expands_of_cutExpands` converts their cut predicate.
-/

open SimpleGraph Finset

namespace EG184.Routing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of crossing edges, oriented out of `X`. -/
noncomputable def cut (G : SimpleGraph V) (C X : Finset V) : ℕ :=
  ∑ x ∈ X, degInto G (C \ X) x

theorem cut_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (C X : Finset V) :
    cut G C X = ∑ x ∈ X, (G.neighborFinset x ∩ (C \ X)).card := by
  simp only [cut, degInto_eq_card_inter]

/-- Expansion tested only on the smaller side of a cut in the **original** cluster. -/
def Expands (G : SimpleGraph V) (C : Finset V) (s : ℝ) : Prop :=
  ∀ X ⊆ C, X.card ≤ (C \ X).card → s * X.card ≤ (cut G C X : ℝ)

/-- Direct adapter for the expansion supplied by `Submission.Clusters`. -/
theorem expands_of_cutExpands {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {s : ℝ}
    (h : CutExpands G C s) : Expands G C s := by
  intro X hXC hsmall
  have hc := h X hXC
  rw [min_eq_left (by exact_mod_cast hsmall), card_interedges_eq_sum_degInto] at hc
  exact hc

/-- Delete the edges of `F` and restrict to the surviving vertices. -/
abbrev residual (G F : SimpleGraph V) (C W : Finset V) : SimpleGraph ↥(C \ W) :=
  (G \ F).induce ((C \ W : Finset V) : Set V)

/-- A vertex can lose at most one neighbor per forbidden vertex and at most
`F.degree x` further neighbors due to forbidden edges. -/
theorem residual_degree_loss (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (C W : Finset V) (x : ↥(C \ W)) :
    degInto G C x ≤ (residual G F C W).degree x + (W.card + F.degree x) := by
  rw [degree_induce_eq_degInto, degInto_eq_card_inter, degInto_eq_card_inter]
  have h : G.neighborFinset x ∩ C ⊆
      ((G \ F).neighborFinset x ∩ (C \ W)) ∪ (W ∪ F.neighborFinset x) := by
    intro y hy
    obtain ⟨hyG, hyC⟩ := mem_inter.mp hy
    by_cases hyW : y ∈ W
    · exact mem_union_right _ (mem_union_left _ hyW)
    by_cases hyF : F.Adj x y
    · exact mem_union_right _ (mem_union_right _ ((F.mem_neighborFinset _ _).mpr hyF))
    exact mem_union_left _ (mem_inter.mpr ⟨((G \ F).mem_neighborFinset _ _).mpr
      ⟨(G.mem_neighborFinset _ _).mp hyG, hyF⟩, mem_sdiff.mpr ⟨hyC, hyW⟩⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))

/-- Residual degree at every survivor, in the real-valued normalization used
for cluster bounds. This part needs no expansion hypothesis. -/
theorem residual_degree {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    {C W : Finset V} {δ D : ℝ}
    (hδ : ∀ x ∈ C, δ ≤ (degInto G C x : ℝ)) (hF : ∀ x ∈ C, (F.degree x : ℝ) ≤ D)
    (hbudget : W.card + D ≤ δ / 2) (x : ↥(C \ W)) :
    δ / 2 ≤ ((residual G F C W).degree x : ℝ) := by
  have hxC : (x : V) ∈ C := (mem_sdiff.mp x.property).1
  have h : (degInto G C x : ℝ) ≤ (residual G F C W).degree x + ((W.card : ℝ) + F.degree x) := by
    exact_mod_cast residual_degree_loss G F C W x
  linarith [hδ x hxC, hF x hxC]

/-- Even if the survivors split very unevenly, some residual component is
small in the *original* cluster. Its entire original cut would have to go
to `W` or use forbidden edges, contradicting strict expansion. -/
theorem residual_preconnected {G F : SimpleGraph V} [DecidableRel F.Adj] {C W : Finset V} {s D : ℝ}
    (hs : Expands G C s) (hF : ∀ x ∈ C, (F.degree x : ℝ) ≤ D)
    (hbudget : W.card + D < s) : (residual G F C W).Preconnected := by
  classical
  let U := C \ W
  let B := residual G F C W
  let comp (u : U) : Finset V := (univ.filter (B.Reachable u)).image Subtype.val
  have mem_comp (u v : U) : (v : V) ∈ comp u ↔ B.Reachable u v := by
    simp [comp]
  have inside (u : U) : comp u ⊆ U := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := mem_image.mp hz
    exact v.property
  intro a b
  obtain ⟨k, -, hmin⟩ := univ.exists_min_image (fun u : U => (comp u).card) ⟨a, mem_univ _⟩
  suffices hall : ∀ v : U, B.Reachable k v from (hall a).symm.trans (hall b)
  intro v
  by_contra hv
  -- The other component is contained in the original complement of `comp k`.
  have sub : comp v ⊆ C \ comp k := by
    intro z hz
    let z' : U := ⟨z, inside v hz⟩
    have hr := (mem_comp v z').mp hz
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp z'.property).1, fun hk =>
      hv (((mem_comp k z').mp hk).trans hr.symm)⟩
  have hkC : comp k ⊆ C := (inside k).trans sdiff_subset
  have hexp := hs (comp k) hkC ((hmin v (mem_univ _)).trans (card_le_card sub))
  have loss (x : V) (hx : x ∈ comp k) :
      (degInto G (C \ comp k) x : ℝ) ≤ W.card + D := by
    have hsub : G.neighborFinset x ∩ (C \ comp k) ⊆ W ∪ F.neighborFinset x := by
      intro y hy
      obtain ⟨hadj, hdiff⟩ := mem_inter.mp hy
      obtain ⟨hyC, hyout⟩ := mem_sdiff.mp hdiff
      by_contra hn
      have hyW : y ∉ W := fun h => hn (mem_union_left _ h)
      have hyF : ¬ F.Adj x y := fun h => hn (mem_union_right _ ((F.mem_neighborFinset _ _).mpr h))
      let x' : U := ⟨x, inside k hx⟩
      let y' : U := ⟨y, mem_sdiff.mpr ⟨hyC, hyW⟩⟩
      have hxy : B.Adj x' y' := ⟨(G.mem_neighborFinset _ _).mp hadj, hyF⟩
      exact hyout ((mem_comp k y').mpr (((mem_comp k x').mp hx).trans hxy.reachable))
    have hl : degInto G (C \ comp k) x ≤ W.card + F.degree x := by
      rw [degInto_eq_card_inter]
      exact (card_le_card hsub).trans (card_union_le ..)
    exact (show (degInto G (C \ comp k) x : ℝ) ≤ W.card + (F.degree x : ℝ) by
      exact_mod_cast hl).trans (add_le_add le_rfl (hF x (hkC hx)))
  have hupper : (cut G C (comp k) : ℝ) ≤ (W.card + D) * (comp k).card := calc
    _ = ∑ x ∈ comp k, (degInto G (C \ comp k) x : ℝ) := by simp [cut]
    _ ≤ ∑ _x ∈ comp k, ((W.card : ℝ) + D) := sum_le_sum loss
    _ = _ := by simp [mul_comm, add_mul]
  have hpos : (0 : ℝ) < (comp k).card := by
    exact_mod_cast card_pos.mpr ⟨(k : V), (mem_comp k k).mpr .rfl⟩
  exact (mul_lt_mul_of_pos_right hbudget hpos).not_ge (hexp.trans hupper)

/-- A nonempty original cluster cannot be entirely forbidden under the degree budget. -/
theorem survivors_nonempty {G F : SimpleGraph V} [DecidableRel F.Adj] {C W : Finset V} {δ D : ℝ}
    (hC : C.Nonempty) (hδ : ∀ x ∈ C, δ ≤ (degInto G C x : ℝ))
    (hF : ∀ x ∈ C, (F.degree x : ℝ) ≤ D) (hbudget : W.card + D ≤ δ / 2) :
    (C \ W).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hC
  by_contra hn
  have hsub := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
  have hsmall : (degInto G C x : ℝ) ≤ W.card := by
    rw [degInto_eq_card_inter]
    exact_mod_cast card_le_card (inter_subset_right.trans hsub)
  have hpos : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr ⟨x, hsub hx⟩
  linarith [hδ x hx, hF x hx, Nat.cast_nonneg (α := ℝ) (F.degree x)]

/-- `Connected` (as opposed to `Preconnected`) and the `minDegree` bound,
assuming only the **original** cluster was nonempty. -/
theorem residual_connected_minDegree {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    {C W : Finset V} {s δ D : ℝ}
    (hs : Expands G C s) (hδ : ∀ x ∈ C, δ ≤ (degInto G C x : ℝ))
    (hF : ∀ x ∈ C, (F.degree x : ℝ) ≤ D) (hsafe : W.card + D < s)
    (hbudget : W.card + D ≤ δ / 2) (hne : C.Nonempty) :
    (residual G F C W).Connected ∧ δ / 2 ≤ ((residual G F C W).minDegree : ℝ) := by
  obtain ⟨x, hx⟩ := survivors_nonempty hne hδ hF hbudget
  let : Nonempty ↥(C \ W) := ⟨⟨x, hx⟩⟩
  refine ⟨⟨residual_preconnected hs hF hsafe⟩, ?_⟩
  obtain ⟨v, hv⟩ := (residual G F C W).exists_minimal_degree_vertex
  rw [hv]
  exact residual_degree hδ hF hbudget v

/-- Every third vertex of a geodesic contributes a disjoint closed neighborhood.
This bound only uses the degree lower bound and the minimality of this particular
walk; it does not require connectivity of the whole graph. -/
theorem geodesic_length_lt {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) {d : ℝ} (hd : 0 < d) (hdeg : ∀ v, d ≤ (G.degree v : ℝ)) :
    (p.length : ℝ) < 3 * Fintype.card V / d := by
  let n := p.length / 3 + 1
  let v (i : ℕ) := p.getVert (3 * i)
  let ball (i : ℕ) := insert (v i) (G.neighborFinset (v i))
  have radial (i : ℕ) (hi : i ∈ range n) : G.dist x (v i) = 3 * i := by
    have h := mem_range.mp hi
    have hle : 3 * i ≤ p.length := by dsimp [n] at h; omega
    simpa only [Walk.take_length, inf_eq_left.mpr hle] using
      (length_eq_dist_of_subwalk hp (p.isSubwalk_take (3 * i))).symm
  have band (i : ℕ) {z : V} (hz : z ∈ ball i) :
      G.dist x z ≤ G.dist x (v i) + 1 ∧ G.dist x (v i) ≤ G.dist x z + 1 := by
    rcases mem_insert.mp hz with rfl | ha
    · omega
    · have h := ((G.mem_neighborFinset _ _).mp ha).diff_dist_adj (u := x)
      omega
  have hdj : ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint ball := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    have h₁ := band i hz₁
    have h₂ := band j hz₂
    rw [radial i hi] at h₁
    rw [radial j hj] at h₂
    omega
  have hcard : ∑ i ∈ range n, (ball i).card ≤ Fintype.card V :=
    (card_biUnion hdj).symm.le.trans (card_le_univ _)
  have hpack : (n : ℝ) * d ≤ Fintype.card V := calc
    _ = ∑ _i ∈ range n, d := by simp
    _ ≤ ∑ i ∈ range n, ((ball i).card : ℝ) := sum_le_sum fun i _ =>
      (hdeg (v i)).trans (by exact_mod_cast card_le_card (subset_insert _ _))
    _ ≤ _ := by exact_mod_cast hcard
  have hl : (p.length : ℝ) < 3 * (n : ℝ) := by
    exact_mod_cast (show p.length < 3 * n by dsimp [n]; omega)
  apply (lt_div_iff₀ hd).mpr
  linarith only [mul_lt_mul_of_pos_right hl hd, hpack]

/-- The degree budget alone controls geodesics in every residual component. -/
theorem residual_geodesic_length_lt {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    {C W : Finset V} {δ D : ℝ} (hδ : ∀ x ∈ C, δ ≤ (degInto G C x : ℝ)) (hpos : 0 < δ)
    (hF : ∀ x ∈ C, (F.degree x : ℝ) ≤ D) (hbudget : W.card + D ≤ δ / 2) {a b : ↥(C \ W)}
    (p : (residual G F C W).Walk a b) (hp : p.length = (residual G F C W).dist a b) :
    (p.length : ℝ) < 6 * C.card / δ := by
  have hlen := geodesic_length_lt p hp (half_pos hpos) (residual_degree (W := W) hδ hF hbudget)
  have hsize : (Fintype.card ↥(C \ W) : ℝ) ≤ C.card := by
    rw [Fintype.card_coe]
    exact_mod_cast card_le_card (sdiff_subset : C \ W ⊆ C)
  apply (lt_div_iff₀ hpos).mpr
  linarith only [(lt_div_iff₀ (half_pos hpos)).mp hlen, hsize]

/-- The resilience bounds together, with the forbidden-edge hypothesis expressed
literally using `maxDegree`. The packing proof even gives strict `6 |C| / δ`. -/
theorem resilient_of_maxDegree {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    {C W : Finset V} {s δ D : ℝ} (hC : C.Nonempty) (hs : Expands G C s)
    (hδ : ∀ x ∈ C, δ ≤ (degInto G C x : ℝ)) (hpos : 0 < δ) (hmax : (F.maxDegree : ℝ) ≤ D)
    (hsafe : W.card + D < s) (hbudget : W.card + D ≤ δ / 2) :
    (residual G F C W).Connected ∧ δ / 2 ≤ ((residual G F C W).minDegree : ℝ) ∧
      ((residual G F C W).diam : ℝ) < 6 * C.card / δ := by
  have hF (x : V) (_ : x ∈ C) : (F.degree x : ℝ) ≤ D :=
    (show (F.degree x : ℝ) ≤ F.maxDegree by exact_mod_cast F.degree_le_maxDegree x).trans hmax
  obtain ⟨hc, hd⟩ := residual_connected_minDegree hs hδ hF hsafe hbudget hC
  refine ⟨hc, hd, ?_⟩
  let : Nonempty ↥(C \ W) := hc.nonempty
  obtain ⟨a, b, hab⟩ := (residual G F C W).exists_dist_eq_diam
  obtain ⟨p, hp⟩ := (hc a b).exists_walk_length_eq_dist
  rw [← hab, ← hp]
  exact residual_geodesic_length_lt hδ hpos hF hbudget p hp

/-- Shortest-path routing in the residual graph, returned **in the ambient graph**.
The support and edge-set conclusions make the path usable without any subtype casts. -/
theorem exists_short_path {G F : SimpleGraph V} [DecidableRel F.Adj] {C W : Finset V} {s δ D : ℝ}
    (hs : Expands G C s) (hδ : ∀ x ∈ C, δ ≤ (degInto G C x : ℝ)) (hpos : 0 < δ)
    (hF : ∀ x ∈ C, (F.degree x : ℝ) ≤ D) (hsafe : W.card + D < s)
    (hbudget : W.card + D ≤ δ / 2) {x y : V} (hx : x ∈ C \ W) (hy : y ∈ C \ W) :
    ∃ p : G.Walk x y, p.IsPath ∧ (p.length : ℝ) ≤ 6 * C.card / δ + 2 ∧
      (∀ z ∈ p.support, z ∈ C \ W) ∧ Disjoint p.edgeSet F.edgeSet := by
  classical
  let U := C \ W
  let B := residual G F C W
  let a : U := ⟨x, hx⟩
  let b : U := ⟨y, hy⟩
  obtain ⟨p, hp, hgeo⟩ := (residual_preconnected hs hF hsafe a b).exists_path_of_dist
  have hl := residual_geodesic_length_lt (W := W) hδ hpos hF hbudget p hgeo
  have hbound : (p.length : ℝ) ≤ 6 * C.card / δ + 2 := by linarith
  let f : B →g (G \ F) := ⟨Subtype.val, fun h => h⟩
  let q : (G \ F).Walk x y := p.map f
  have hle : G \ F ≤ G := fun _ _ h => h.1
  refine ⟨q.mapLe hle, (Walk.isPath_mapLe hle).mpr ((Walk.isPath_map_iff_of_injective
    (f := f) Subtype.val_injective).mpr hp), ?_, ?_, ?_⟩
  · simpa only [Walk.length_mapLe, q, Walk.length_map] using hbound
  · intro z hz
    rw [Walk.support_mapLe_eq_support, show q.support = p.support.map f from p.support_map f] at hz
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hz
    exact u.property
  · rw [Walk.edgeSet_mapLe_eq_edgeSet]
    apply Set.disjoint_left.mpr
    intro e he
    have hm := q.edges_subset_edgeSet he
    rw [edgeSet_sdiff] at hm
    exact hm.2

/- One greedy step. -/

/-- Vertices whose already consumed degree is at least the internal cutoff. -/
noncomputable def saturated (F : SimpleGraph V) [DecidableRel F.Adj] (A : ℝ) : Finset V :=
  univ.filter fun z => A ≤ (F.degree z : ℝ)

omit [DecidableEq V] in
/-- Charging `A` units of used degree per saturated vertex. -/
theorem card_saturated_le (F : SimpleGraph V) [DecidableRel F.Adj] {A : ℝ} (hA : 0 < A) :
    ((saturated F A).card : ℝ) ≤ 2 * F.edgeFinset.card / A := by
  apply (le_div_iff₀ hA).mpr
  calc
    _ = ∑ _z ∈ saturated F A, A := by simp
    _ ≤ ∑ z ∈ saturated F A, (F.degree z : ℝ) := sum_le_sum fun _ hz => (mem_filter.mp hz).2
    _ ≤ ∑ z, (F.degree z : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by exact_mod_cast F.sum_degrees_eq_twice_card_edges

/-- A caller can supply its *current* used graph and choose the extra forbidden
set `T` after seeing all previous paths. Only the two specified ends are exempt
from the saturation test and from `T`. In particular, if the ends lie outside
`T`, the entire path avoids `T`. -/
theorem greedy_step {G F : SimpleGraph V} [DecidableRel F.Adj] {C T : Finset V} {s δ A E M D : ℝ}
    (hs : Expands G C s) (hδ : ∀ z ∈ C, δ ≤ (degInto G C z : ℝ)) (hpos : 0 < δ)
    (hA : 0 < A) (hE : (F.edgeFinset.card : ℝ) ≤ E) (hT : (T.card : ℝ) ≤ M)
    (hF : ∀ z ∈ C, (F.degree z : ℝ) ≤ D) (hsafe : 2 * E / A + M + D < s)
    (hbudget : 2 * E / A + M + D ≤ δ / 2) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ p : G.Walk x y, p.IsPath ∧ (p.length : ℝ) ≤ 6 * C.card / δ + 2 ∧
      Disjoint p.edgeSet F.edgeSet ∧ (∀ z ∈ p.support, z ∈ C) ∧
      ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ T ∧ (F.degree z : ℝ) < A := by
  let W := (saturated F A ∪ T) \ {x, y}
  have hw : W.card ≤ (saturated F A).card + T.card :=
    (card_le_card sdiff_subset).trans (card_union_le ..)
  have hsat := (card_saturated_le F hA).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (by norm_num)) hA.le)
  have hsize : (W.card : ℝ) + D ≤ 2 * E / A + M + D := by
    have h : (W.card : ℝ) ≤ (saturated F A).card + (T.card : ℝ) := by exact_mod_cast hw
    linarith
  obtain ⟨p, hp, hl, hv, hf⟩ := exists_short_path (W := W) hs hδ hpos hF
    (hsize.trans_lt hsafe) (hsize.trans hbudget) (x := x) (y := y)
    (mem_sdiff.mpr ⟨hx, by simp [W]⟩) (mem_sdiff.mpr ⟨hy, by simp [W]⟩)
  refine ⟨p, hp, hl, hf, fun z hz => (mem_sdiff.mp (hv z hz)).1, ?_⟩
  intro z hz hzx hzy
  have hout := (mem_sdiff.mp (hv z hz)).2
  simpa [W, saturated, hzx, hzy, and_comm] using hout

/-- The consumed edges of a walk, viewed as a graph on the common ambient type. -/
abbrev footprint {G : SimpleGraph V} {x y : V} (p : G.Walk x y) : SimpleGraph V :=
  p.toSubgraph.spanningCoe

omit [Fintype V] [DecidableEq V] in
@[simp] theorem footprint_edgeSet {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    (footprint p).edgeSet = p.edgeSet := by rw [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]

omit [Fintype V] in
private theorem footprint_card_le {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    [Fintype (footprint p).edgeSet] : (footprint p).edgeFinset.card ≤ p.length := by
  have he : (footprint p).edgeFinset = p.edges.toFinset := by ext e; simp [Walk.edgeSet]
  rw [he, ← p.length_edges]
  exact p.edges.toFinset_card_le

omit [Fintype V] [DecidableEq V] in
private theorem footprint_degree_eq {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (z : V)
    [Fintype ((footprint p).neighborSet z)] : (footprint p).degree z = (p.toSubgraph.neighborSet z).ncard :=
  (Set.ncard_eq_toFinset_card' ((footprint p).neighborSet z)).symm

omit [Fintype V] [DecidableEq V] in
private theorem footprint_degree_off {G : SimpleGraph V} {x y z : V} {p : G.Walk x y}
    [Fintype ((footprint p).neighborSet z)] (hz : z ∉ p.support) : (footprint p).degree z = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨w, hw⟩ := ((footprint p).degree_pos_iff_exists_adj z).mp hpos
  exact hz (p.mem_support_of_adj_toSubgraph hw)

omit [Fintype V] [DecidableEq V] in
private theorem footprint_degree_end {G : SimpleGraph V} {x y z : V} {p : G.Walk x y}
    [Fintype ((footprint p).neighborSet z)] (hp : p.IsPath) (hz : z = x ∨ z = y) :
    (footprint p).degree z ≤ 1 := by
  rw [footprint_degree_eq]
  by_cases hn : p.Nil
  · have he : p.toSubgraph.neighborSet z = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h =>
      p.not_nil_of_adj_toSubgraph h hn
    simp [he]
  rcases hz with rfl | rfl
  · simp [hp.neighborSet_toSubgraph_startpoint hn]
  · simp [hp.neighborSet_toSubgraph_endpoint hn]

omit [Fintype V] [DecidableEq V] in
private theorem footprint_degree_le_two {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (z : V) [Fintype ((footprint p).neighborSet z)] : (footprint p).degree z ≤ 2 := by
  by_cases he : z = x ∨ z = y
  · exact (footprint_degree_end hp he).trans (by decide)
  by_cases hz : z ∈ p.support
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have h₀ : i ≠ 0 := fun h => he (Or.inl (by simp [h]))
    have h₁ : i ≠ p.length := fun h => he (Or.inr (by simp [h]))
    rw [footprint_degree_eq, hp.ncard_neighborSet_toSubgraph_internal_eq_two h₀ (lt_of_le_of_ne hi h₁)]
  · simp [footprint_degree_off hz]

omit [Fintype V] in
private theorem degree_sup_le (F H : SimpleGraph V) (z : V)
    [Fintype (F.neighborSet z)] [Fintype (H.neighborSet z)] [Fintype ((F ⊔ H).neighborSet z)] :
    (F ⊔ H).degree z ≤ F.degree z + H.degree z := by
  simp only [degree, neighborFinset_sup]
  exact card_union_le ..

/-- Adding a simple path costs at most two at an unsaturated internal vertex,
at most one at an end, and zero off the path. `load` counts requests already
ending at each vertex. This is the invariant used in the greedy iteration. -/
theorem degree_after_step {G F : SimpleGraph V} [DecidableRel F.Adj] {x y : V} {p : G.Walk x y} (hp : p.IsPath)
    {A : ℝ} (load : V → ℕ) (hcap : ∀ z, (F.degree z : ℝ) ≤ A + 2 + load z)
    (hin : ∀ z ∈ p.support, z ≠ x → z ≠ y → (F.degree z : ℝ) < A) (z : V)
    [Fintype ((F ⊔ footprint p).neighborSet z)] :
    ((F ⊔ footprint p).degree z : ℝ) ≤ A + 2 + (load z + if z = x ∨ z = y then 1 else 0 : ℕ) := by
  classical
  have hadd : ((F ⊔ footprint p).degree z : ℝ) ≤ (F.degree z : ℝ) + (footprint p).degree z := by
    exact_mod_cast degree_sup_le F (footprint p) z
  by_cases he : z = x ∨ z = y
  · have ht : ((footprint p).degree z : ℝ) ≤ 1 := by exact_mod_cast footprint_degree_end hp he
    simp only [if_pos he, Nat.cast_add, Nat.cast_one]
    linarith [hcap z]
  · simp only [if_neg he, add_zero]
    by_cases hz : z ∈ p.support
    · have ht : ((footprint p).degree z : ℝ) ≤ 2 := by exact_mod_cast footprint_degree_le_two hp z
      have hc := hin z hz (fun h => he (Or.inl h)) (fun h => he (Or.inr h))
      linarith [Nat.cast_nonneg (α := ℝ) (load z)]
    · rw [footprint_degree_off hz, Nat.cast_zero, add_zero] at hadd
      exact hadd.trans (hcap z)

/- Ordered, labelled requests. The label type does not have to be finite;
only the request list does. Repeated labels and equal endpoints are allowed. -/

variable {ι : Type*}

/-- One labelled request together with its actual simple path. The endpoint
types ensure that no reindexing/casting of the walk is necessary. -/
structure Leg (G : SimpleGraph V) (src dst : ι → V) where
  request : ι
  walk : G.Walk (src request) (dst request)
  isPath : walk.IsPath

variable {G : SimpleGraph V} {src dst : ι → V}

/-- The graph consisting of exactly the edges already consumed. -/
def used (ps : List (Leg G src dst)) : SimpleGraph V :=
  ps.foldl (fun F t => F ⊔ footprint t.walk) ⊥

omit [Fintype V] [DecidableEq V] in
@[simp] theorem used_nil : used ([] : List (Leg G src dst)) = ⊥ := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem used_snoc (ps : List (Leg G src dst)) (t : Leg G src dst) :
    used (ps ++ [t]) = used ps ⊔ footprint t.walk := by simp [used, List.foldl_append]

omit [Fintype V] [DecidableEq V] in
theorem mem_used_edgeSet {ps : List (Leg G src dst)} {e : Sym2 V} :
    e ∈ (used ps).edgeSet ↔ ∃ t ∈ ps, e ∈ t.walk.edgeSet := by
  induction ps using List.reverseRecOn with
  | nil => simp
  | append_singleton ps t ih =>
    simp only [used_snoc, edgeSet_sup, Set.mem_union, footprint_edgeSet, ih,
      List.mem_append, List.mem_singleton]
    grind

/-- The end load counts requests with an end at `z` (a trivial request needs no
edges, so it is harmless to count it only once). -/
def endLoad (src dst : ι → V) (qs : List ι) (z : V) : ℕ :=
  qs.countP fun i => z = src i ∨ z = dst i

omit [Fintype V] in
@[simp] theorem endLoad_snoc (qs : List ι) (i : ι) (z : V) :
    endLoad src dst (qs ++ [i]) z = endLoad src dst qs z + if z = src i ∨ z = dst i then 1 else 0 := by
  simp [endLoad]

omit [Fintype V] in
theorem endLoad_prefix {qs rs : List ι} (h : qs.IsPrefix rs) (z : V) :
    endLoad src dst qs z ≤ endLoad src dst rs z := by
  obtain ⟨r, rfl⟩ := h
  simp [endLoad]

open Classical in
/-- The local certificate for a step run after the *actual* history `ps`.
`extra` may depend on both the label and all earlier labelled walks. -/
structure StepOK (C : Finset V) (L A : ℝ) (extra : ι → List (Leg G src dst) → Finset V)
    (ps : List (Leg G src dst)) (t : Leg G src dst) : Prop where
  short : (t.walk.length : ℝ) ≤ L
  inside : ∀ z ∈ t.walk.support, z ∈ C
  internal : ∀ z ∈ t.walk.support, z ≠ src t.request → z ≠ dst t.request →
    z ∉ extra t.request ps ∧ ((used ps).degree z : ℝ) < A

/-- A chronological list of mutually edge-disjoint paths, each respecting the
constraints at the time it was routed. In particular `step j hj` concerns
`ps[j]` and uses `ps.take j`, not the final used graph. -/
structure HistoryOK (C : Finset V) (L A : ℝ) (extra : ι → List (Leg G src dst) → Finset V)
    (ps : List (Leg G src dst)) : Prop where
  disjoint : ps.Pairwise fun t u => Disjoint t.walk.edgeSet u.walk.edgeSet
  step (j : ℕ) (hj : j < ps.length) : StepOK C L A extra (ps.take j) ps[j]

omit [DecidableEq V] in
private theorem HistoryOK.snoc {C : Finset V} {L A : ℝ} {extra : ι → List (Leg G src dst) → Finset V}
    {ps : List (Leg G src dst)} {t : Leg G src dst} (h : HistoryOK C L A extra ps)
    (ht : StepOK C L A extra ps t) (hf : Disjoint t.walk.edgeSet (used ps).edgeSet) :
    HistoryOK C L A extra (ps ++ [t]) := by
  constructor
  · refine List.pairwise_append.mpr ⟨h.disjoint, by simp, ?_⟩
    intro u hu v hv
    obtain rfl := List.mem_singleton.mp hv
    exact hf.symm.mono_left fun e he => mem_used_edgeSet.mpr ⟨u, hu, he⟩
  · intro j hj
    by_cases hlt : j < ps.length
    · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
      exact h.step j hlt
    · have hlen : j < ps.length + 1 := by simpa using hj
      obtain rfl : j = ps.length := by omega
      simpa [List.take_left, List.getElem_append_right le_rfl] using ht

open Classical in
/-- The certificate also records the exact order of the requests, the edge
budget, and the stronger degree bound using the *actual* load at `z`. -/
structure Routed (C : Finset V) (L A : ℝ) (extra : ι → List (Leg G src dst) → Finset V)
    (qs : List ι) (ps : List (Leg G src dst)) : Prop extends HistoryOK C L A extra ps where
  labels : ps.map Leg.request = qs
  edge_bound : ((used ps).edgeFinset.card : ℝ) ≤ qs.length * L
  degree_bound : ∀ z, ((used ps).degree z : ℝ) ≤ A + 2 + endLoad src dst qs z

/-- Append one certified fresh step, updating the edge and degree budgets. -/
theorem Routed.snoc {C : Finset V} {L A : ℝ} {extra : ι → List (Leg G src dst) → Finset V}
    {qs : List ι} {ps : List (Leg G src dst)} {t : Leg G src dst} (h : Routed C L A extra qs ps)
    (ht : StepOK C L A extra ps t) (hf : Disjoint t.walk.edgeSet (used ps).edgeSet) :
    Routed C L A extra (qs ++ [t.request]) (ps ++ [t]) := by
  classical
  refine ⟨h.toHistoryOK.snoc ht hf, by simp [h.labels], ?_, ?_⟩
  · have he : (used (ps ++ [t])).edgeFinset.card ≤ (used ps).edgeFinset.card + t.walk.length := by
      have hu : (used (ps ++ [t])).edgeFinset = (used ps).edgeFinset ∪ (footprint t.walk).edgeFinset := by
        ext e; simp only [mem_edgeFinset, used_snoc, edgeSet_sup, Set.mem_union, mem_union]
      rw [hu]
      exact (card_union_le ..).trans (Nat.add_le_add_left (footprint_card_le t.walk) _)
    have hr : ((used (ps ++ [t])).edgeFinset.card : ℝ) ≤ (used ps).edgeFinset.card + (t.walk.length : ℝ) := by
      exact_mod_cast he
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith [h.edge_bound, ht.short]
  · intro z
    rw [used_snoc, endLoad_snoc]
    convert! degree_after_step t.isPath (endLoad src dst qs) h.degree_bound
      (fun z hz hx hy => (ht.internal z hz hx hy).2) z using 1
    congr!

open Classical in
/-- The consumed maximum degree, including the convention `maxDegree = 0`
on the empty vertex type. -/
theorem Routed.maxDegree_le {C : Finset V} {L A : ℝ} {extra : ι → List (Leg G src dst) → Finset V}
    {qs : List ι} {ps : List (Leg G src dst)} (h : Routed C L A extra qs ps) (hA : 0 ≤ A)
    {w : ℕ} (hw : ∀ z, endLoad src dst qs z ≤ w) : ((used ps).maxDegree : ℝ) ≤ A + 2 + w := by
  cases isEmpty_or_nonempty V with
  | inl _ => simp; positivity
  | inr _ =>
    obtain ⟨z, hz⟩ := (used ps).exists_maximal_degree_vertex
    rw [hz]
    exact (h.degree_bound z).trans (add_le_add le_rfl (by exact_mod_cast hw z))

open Classical in
/-- Greedily route at most `P` requests of end load at most `w` in the given
order. A path may end at a saturated vertex, but may never pass through one
internally. The extra exclusion policy is adaptive: `hM` is tested only on
valid histories whose labels form the appropriate prefix. For fixed per-label
exclusions simply take `extra := fun i _ => T i`.

For the returned certificate `h`, `h.disjoint` is edge-disjointness of the actual
walks; `(h.step j hj).internal` gives the avoidance guarantee at step `j`.
The graph `used ps` has precisely the union of the returned edge sets. -/
theorem exists_routing (qs : List ι) (src dst : ι → V)
    (extra : ι → List (Leg G src dst) → Finset V) {C : Finset V} {s δ L A : ℝ} {P M w : ℕ}
    (hs : Expands G C s) (hδ : ∀ z ∈ C, δ ≤ (degInto G C z : ℝ)) (hpos : 0 < δ)
    (hL : 6 * C.card / δ + 2 ≤ L) (hA : 0 < A) (hP : qs.length ≤ P)
    (hends : ∀ i ∈ qs, src i ∈ C ∧ dst i ∈ C) (hw : ∀ z, endLoad src dst qs z ≤ w)
    (hM : ∀ (ps : List (Leg G src dst)) (i : ι), (ps.map Leg.request ++ [i]).IsPrefix qs →
      HistoryOK C L A extra ps → (extra i ps).card ≤ M)
    (hsafe : 2 * P * L / A + M + (A + 2 + w) < s)
    (hbudget : 2 * P * L / A + M + (A + 2 + w) ≤ δ / 2) :
    ∃ ps, Routed C L A extra qs ps ∧ ((used ps).maxDegree : ℝ) ≤ A + 2 + w := by
  have hL0 : 0 ≤ L := (by positivity : 0 ≤ 6 * (C.card : ℝ) / δ + 2).trans hL
  have build (r : List ι) (hr : r.IsPrefix qs) : ∃ ps, Routed C L A extra r ps := by
    induction r using List.reverseRecOn with
    | nil =>
      refine ⟨[], ⟨⟨by simp, by simp⟩, rfl, ?_, ?_⟩⟩
      · have he : (used ([] : List (Leg G src dst))).edgeFinset = ∅ := by
          ext e; rw [mem_edgeFinset]; simp
        rw [he]; simp
      · intro z
        have hz : (used ([] : List (Leg G src dst))).neighborFinset z = ∅ := by
          ext u; rw [mem_neighborFinset]; simp
        rw [degree, hz]; simp [endLoad]; linarith
    | append_singleton r i ih =>
      have hr' := (r.prefix_append [i]).trans hr
      obtain ⟨ps, hps⟩ := ih hr'
      have hi : i ∈ qs := hr.subset (by simp)
      have hT := hM ps i (by simpa only [hps.labels] using hr) hps.toHistoryOK
      have hE : ((used ps).edgeFinset.card : ℝ) ≤ P * L := hps.edge_bound.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr'.length_le.trans hP) hL0)
      have hF (z : V) (_ : z ∈ C) : ((used ps).degree z : ℝ) ≤ A + 2 + w :=
        (hps.degree_bound z).trans (add_le_add le_rfl (by exact_mod_cast
          ((endLoad_prefix hr' z).trans (hw z))))
      obtain ⟨p, hp, hl, hf, hc, hint⟩ := greedy_step (F := used ps) (T := extra i ps) hs hδ hpos hA hE
        (show ((extra i ps).card : ℝ) ≤ M by exact_mod_cast hT) hF
        (by simpa only [← mul_assoc] using hsafe) (by simpa only [← mul_assoc] using hbudget)
        (hends i hi).1 (hends i hi).2
      let t : Leg G src dst := ⟨i, p, hp⟩
      exact ⟨ps ++ [t], hps.snoc (t := t) ⟨hl.trans hL, hc, hint⟩ hf⟩
  obtain ⟨ps, hps⟩ := build qs (List.prefix_refl _)
  exact ⟨ps, hps, hps.maxDegree_le hA.le hw⟩

/- A concrete adaptive policy for colors. -/

variable {K : Type*} [DecidableEq K]

/-- Reserve `base i` (for example, all terminals of this color), and the entire
supports of previously routed requests of the same color. -/
def colorExtra (color : ι → K) (base : ι → Finset V) (i : ι) : List (Leg G src dst) → Finset V
  | [] => base i
  | t :: ps => if color t.request = color i then t.walk.support.toFinset ∪ colorExtra color base i ps
    else colorExtra color base i ps

omit [Fintype V] in
theorem mem_colorExtra {color : ι → K} {base : ι → Finset V} {i : ι} {ps : List (Leg G src dst)}
    {z : V} : z ∈ colorExtra color base i ps ↔ z ∈ base i ∨
      ∃ t ∈ ps, color t.request = color i ∧ z ∈ t.walk.support := by
  induction ps with
  | nil => simp [colorExtra]
  | cons t ps ih =>
    by_cases he : color t.request = color i <;> simp [colorExtra, he, ih]
    tauto

omit [Fintype V] in
/-- Budget for the concrete color policy: each earlier request of that color
contributes at most `L + 1` vertices, not the length of the entire history. -/
theorem card_colorExtra_le (color : ι → K) (base : ι → Finset V) (i : ι) {ps : List (Leg G src dst)}
    {L : ℝ} (hl : ∀ t ∈ ps, (t.walk.length : ℝ) ≤ L) :
    ((colorExtra color base i ps).card : ℝ) ≤ (base i).card +
      ((ps.map Leg.request).countP (fun j => color j = color i) : ℝ) * (L + 1) := by
  induction ps with
  | nil => simp [colorExtra]
  | cons t ps ih =>
    have hr := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
    by_cases he : color t.request = color i
    · have hn : (t.walk.support.toFinset.card : ℝ) ≤ (t.walk.length : ℝ) + 1 := by
        exact_mod_cast t.walk.support.toFinset_card_le.trans_eq t.walk.length_support
      have hu : ((t.walk.support.toFinset ∪ colorExtra color base i ps).card : ℝ) ≤
          (t.walk.support.toFinset.card : ℝ) + (colorExtra color base i ps).card := by
        exact_mod_cast card_union_le ..
      simp only [List.countP_map] at hr
      simp [colorExtra, he]
      linarith [hl t List.mem_cons_self]
    · simpa [colorExtra, he, List.countP_cons] using hr

omit [DecidableEq V] in
/-- Obtain the length hypothesis for `card_colorExtra_le` from the history
available in `exists_routing`'s budget callback. -/
theorem HistoryOK.short_of_mem {C : Finset V} {L A : ℝ} {extra : ι → List (Leg G src dst) → Finset V}
    {ps : List (Leg G src dst)} (h : HistoryOK C L A extra ps) (t : Leg G src dst) (ht : t ∈ ps) :
    (t.walk.length : ℝ) ≤ L := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
  exact (h.step j j.isLt).short

/-- No new internal vertex is reserved or was visited by any earlier path of
this color. Endpoints are intentionally exempt, allowing pieces to be joined. -/
theorem StepOK.color_fresh {color : ι → K} {base : ι → Finset V} {C : Finset V} {L A : ℝ}
    {ps : List (Leg G src dst)} {t : Leg G src dst} (h : StepOK C L A (colorExtra color base) ps t)
    {z : V} (hz : z ∈ t.walk.support) (hx : z ≠ src t.request) (hy : z ≠ dst t.request) :
    z ∉ base t.request ∧ ∀ u ∈ ps, color u.request = color t.request → z ∉ u.walk.support := by
  have hf := (h.internal z hz hx hy).1
  rw [mem_colorExtra] at hf
  exact ⟨fun hb => hf (Or.inl hb), fun u hu he hm => hf (Or.inr ⟨u, hu, he, hm⟩)⟩

end EG184.Routing
