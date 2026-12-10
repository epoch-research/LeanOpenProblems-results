import Submission.ColoredLift.DegreeProfile

/-!
# Quadratic frozen-degree profiles for proper colored lifts

Freeze any bounds `D a ≥ H.degree a` and put `R a = Nat.log 2 (D a + 1) + 1`.
Partition original edges by `j = Nat.log 2 (min (R u) (R v))`. The actual
support of a bin satisfies `2^j ≤ R a`. Each edge is owned by an endpoint of
minimum frozen degree (hence minimum rank); only owners need the upper bound
on degree. The resulting *average-density* bound permits arbitrarily high-rank
nonowners in a low bin.

Apply the existing support-local density theorem in each bin and concatenate
its exact lifted edge partitions. Properness makes those lifted edge sets
disjoint even when colors recur between bins. Geometric support accounting
gives at most `64 * ∑ a, (Nat.log 2 (D a + 1) + 1)^2` pieces, with no color-count
term. Empty original-vertex and color types are included.

Main APIs are `ColoredLift.decomposition_log_geometric_of_degree_le` and
`ColoredLift.exists_decomposition_log_geometric_of_degree_le`; the latter
accepts a coloring defined only on actual edges and exposes the exact finite
partition. This is a local weighted supporting theorem, not the global linear
Erdős–Gallai conjecture. No specification is imported or changed.

The geometric-series argument is adapted from the shared `LogGeometricCharge`
arithmetic helper; the endpoint data and exact graph assembly are reused from
`DegreeProfile` rather than redefined.
-/

namespace ColoredLift.LogGeometric

open DegreeProfile
open scoped BigOperators

/-- The positive degree rank is monotone in the frozen degree bound. -/
lemma degreeRank_mono {d e : ℕ} (h : d ≤ e) : degreeRank d ≤ degreeRank e :=
  Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right h 1)) 1

/-- A frozen degree is strictly below two to its positive rank. -/
lemma degree_lt_two_pow_rank (d : ℕ) : d < 2 ^ degreeRank d := by
  exact (Nat.lt_succ_self d).trans (Nat.lt_pow_succ_log_self (by decide) (d + 1))

/-- Powers of four are squares of powers of two. -/
lemma four_pow_eq_two_pow_sq (j : ℕ) : (4 : ℕ) ^ j = (2 ^ j) ^ 2 := by
  simp [pow_two, ← mul_pow]

/-- Division-free geometric-series identity. -/
lemma three_mul_sum_range_four_pow_add_one (n : ℕ) :
    3 * (∑ j ∈ Finset.range n, (4 : ℕ) ^ j) + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- All occupied log-geometric levels of one vertex have quadratic total weight.
The statement includes rank zero and an empty collection of levels. -/
lemma three_mul_sum_four_pow_le (J : Finset ℕ) (r : ℕ)
    (hR : ∀ j ∈ J, 2 ^ j ≤ r) :
    3 * (∑ j ∈ J, 4 ^ j) ≤ 4 * r ^ 2 := by
  obtain hJ | hJ := J.eq_empty_or_nonempty
  · simp [hJ]
  let m := J.max' hJ
  have hm : 2 ^ m ≤ r := hR m (J.max'_mem hJ)
  have hsubset : J ⊆ Finset.range (m + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (J.le_max' j hj))
  have hsum : (∑ j ∈ J, 4 ^ j) ≤ ∑ j ∈ Finset.range (m + 1), 4 ^ j :=
    Finset.sum_le_sum_of_subset hsubset
  have hsq : 4 ^ m ≤ r ^ 2 := by
    rw [four_pow_eq_two_pow_sq]
    exact Nat.pow_le_pow_left hm 2
  calc
    3 * (∑ j ∈ J, 4 ^ j) ≤ 3 * (∑ j ∈ Finset.range (m + 1), 4 ^ j) :=
      Nat.mul_le_mul_left 3 hsum
    _ ≤ 4 ^ (m + 1) := by
      have hgeom := three_mul_sum_range_four_pow_add_one (m + 1)
      omega
    _ = 4 * 4 ^ m := by rw [pow_succ, Nat.mul_comm]
    _ ≤ 4 * r ^ 2 := Nat.mul_le_mul_left 4 hsq

/-- Double-count the geometric weights on actual supports; supports may overlap. -/
lemma three_mul_sum_card_mul_four_pow_le {V : Type*} [Fintype V]
    (J : Finset ℕ) (S : ℕ → Finset V) (R : V → ℕ)
    (hR : ∀ j ∈ J, ∀ v ∈ S j, 2 ^ j ≤ R v) :
    3 * (∑ j ∈ J, (S j).card * 4 ^ j) ≤ 4 * ∑ v, R v ^ 2 := by
  classical
  rw [sum_card_weight_eq_sum_incidence, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  apply three_mul_sum_four_pow_le
  intro j hj
  exact hR j (Finset.mem_filter.mp hj).1 v (Finset.mem_filter.mp hj).2

section FrozenData

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- A minimum-degree owner is also a minimum-rank endpoint. -/
lemma rank_owner (D : DegreeData V E) (e : E) :
    degreeRank (D.degree (D.owner e)) =
      min (degreeRank (D.degree (D.left e))) (degreeRank (D.degree (D.right e))) := by
  rw [D.degree_owner]
  rcases le_total (D.degree (D.left e)) (D.degree (D.right e)) with h | h
  · rw [min_eq_left h, min_eq_left (degreeRank_mono h)]
  · rw [min_eq_right h, min_eq_right (degreeRank_mono h)]

/-- Log-geometric level of the minimum frozen endpoint rank. -/
def level (D : DegreeData V E) (e : E) : ℕ :=
  Nat.log 2 (min (degreeRank (D.degree (D.left e))) (degreeRank (D.degree (D.right e))))

/-- Only finitely many log-geometric levels are occupied. -/
def indices (D : DegreeData V E) : Finset ℕ := D.edges.image (level D)

/-- Original edge tokens at one log-geometric level. -/
def group (D : DegreeData V E) (j : ℕ) : Finset E := D.edges.filter (level D · = j)

/-- Actual endpoint support, including high-rank nonowner endpoints. -/
def support (D : DegreeData V E) (j : ℕ) : Finset V :=
  (group D j).biUnion (fun e => {D.left e, D.right e})

@[simp] lemma mem_group (D : DegreeData V E) (j : ℕ) (e : E) :
    e ∈ group D j ↔ e ∈ D.edges ∧ level D e = j := Finset.mem_filter

@[simp] lemma mem_support (D : DegreeData V E) (j : ℕ) (v : V) :
    v ∈ support D j ↔ ∃ e ∈ group D j, v = D.left e ∨ v = D.right e := by
  simp [support]

/-- Distinct levels contain disjoint original edges. -/
lemma group_disjoint (D : DegreeData V E) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (group D i) (group D j) := by
  apply Finset.disjoint_left.mpr
  intro e hei hej
  exact hij (((mem_group D i e).mp hei).2.symm.trans ((mem_group D j e).mp hej).2)

/-- The finite family of bins covers exactly the original edge tokens. -/
lemma biUnion_groups (D : DegreeData V E) : (indices D).biUnion (group D) = D.edges := by
  ext e
  simp only [Finset.mem_biUnion, mem_group]
  constructor
  · rintro ⟨j, _, he, _⟩
    exact he
  · intro he
    exact ⟨level D e, Finset.mem_image_of_mem (level D) he, he, rfl⟩

lemma owner_mem_support (D : DegreeData V E) {j : ℕ} {e : E} (he : e ∈ group D j) :
    D.owner e ∈ support D j :=
  (mem_support D j (D.owner e)).mpr ⟨e, he, D.owner_endpoint e⟩

/-- Only the owner's rank needs the upper cutoff. -/
lemma owner_rank_bounds (D : DegreeData V E) {j : ℕ} {e : E} (he : e ∈ group D j) :
    2 ^ j ≤ degreeRank (D.degree (D.owner e)) ∧
      degreeRank (D.degree (D.owner e)) < 2 ^ (j + 1) := by
  have hlog : Nat.log 2 (degreeRank (D.degree (D.owner e))) = j := by
    rw [rank_owner]
    exact ((mem_group D j e).mp he).2
  rw [← hlog]
  exact ⟨Nat.pow_log_le_self 2 (by simp [degreeRank]),
    Nat.lt_pow_succ_log_self (by decide) _⟩

/-- Both endpoints, not just owners, satisfy the lower rank cutoff. -/
lemma support_rank_lower (D : DegreeData V E) {j : ℕ} {v : V}
    (hv : v ∈ support D j) : 2 ^ j ≤ degreeRank (D.degree v) := by
  obtain ⟨e, he, hv⟩ := (mem_support D j v).mp hv
  have howner := (owner_rank_bounds D he).1
  rw [rank_owner] at howner
  rcases hv with rfl | rfl
  · exact howner.trans (min_le_left _ _)
  · exact howner.trans (min_le_right _ _)

/-- A true owner, unlike a general support vertex, has bounded frozen degree. -/
lemma owner_degree_lt (D : DegreeData V E) {j : ℕ} {e : E} (he : e ∈ group D j) :
    D.degree (D.owner e) < 2 ^ (2 ^ (j + 1) - 1) := by
  apply (degree_lt_two_pow_rank _).trans_le
  apply Nat.pow_le_pow_right (by decide)
  have h := (owner_rank_bounds D he).2
  omega

/-- An owner fiber is contained in the full original incidence set at that vertex. -/
lemma owner_fiber_le_degree (D : DegreeData V E) (j : ℕ) (v : V) :
    ((group D j).filter (fun e => D.owner e = v)).card ≤ D.degree v := by
  apply le_trans (Finset.card_le_card ?_) (D.degree_bound v)
  intro e he
  obtain ⟨heg, hev⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨((mem_group D j e).mp heg).1, ?_⟩
  have ho := D.owner_endpoint e
  rw [hev] at ho
  exact ho.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

/-- Owner counting gives an average-density bound on the bin. This does not
assert a maximum-degree bound on its actual support. -/
lemma card_group_le_card_support_mul_pow (D : DegreeData V E) (j : ℕ) :
    (group D j).card ≤ (support D j).card * 2 ^ (2 ^ (j + 1) - 1) := by
  have himage : (group D j).image D.owner ⊆ support D j := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    exact owner_mem_support D he
  calc
    (group D j).card =
        ∑ v ∈ (group D j).image D.owner, ((group D j).filter (D.owner · = v)).card :=
      Finset.card_eq_sum_card_image D.owner (group D j)
    _ ≤ ∑ _v ∈ (group D j).image D.owner, 2 ^ (2 ^ (j + 1) - 1) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact (owner_fiber_le_degree D j _).trans (owner_degree_lt D he).le
    _ = ((group D j).image D.owner).card * 2 ^ (2 ^ (j + 1) - 1) := by simp
    _ ≤ (support D j).card * 2 ^ (2 ^ (j + 1) - 1) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card himage)

/-- The geometric costs of all actual supports sum to a quadratic rank profile. -/
lemma weighted_support_cost_le [Fintype V] (D : DegreeData V E) :
    (∑ j ∈ indices D, 48 * (support D j).card * 4 ^ j) ≤
      64 * ∑ v, degreeRank (D.degree v) ^ 2 := by
  have hgeom := three_mul_sum_card_mul_four_pow_le (indices D) (support D)
    (fun v => degreeRank (D.degree v)) (fun _ _ _ hv => support_rank_lower D hv)
  calc
    _ = 16 * (3 * (∑ j ∈ indices D, (support D j).card * 4 ^ j)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ 16 * (4 * ∑ v, degreeRank (D.degree v) ^ 2) := Nat.mul_le_mul_left 16 hgeom
    _ = 64 * ∑ v, degreeRank (D.degree v) ^ 2 := by ring

end FrozenData

open SimpleGraph

section GraphBins

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

open scoped Classical in
/-- Reuse the original endpoint-incidence data with arbitrary frozen degree bounds. -/
noncomputable def frozenData (H : SimpleGraph A) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) : DegreeData A (Sym2 A) where
  edges := H.edgeFinset
  left := fun e => e.out.1
  right := fun e => e.out.2
  degree := D
  degree_bound a := by
    rw [filter_out_eq_incidence, H.card_incidenceFinset_eq_degree]
    exact hD a

open scoped Classical in
@[simp] lemma frozenData_edges (H : SimpleGraph A) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) : (frozenData H D hD).edges = H.edgeFinset := rfl

open scoped Classical in
@[simp] lemma frozenData_degree (H : SimpleGraph A) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) (a : A) : (frozenData H D hD).degree a = D a := rfl

open scoped Classical in
/-- The level is independent of the chosen representatives of an unordered pair. -/
lemma frozenData_level_mk (H : SimpleGraph A) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) (u v : A) :
    level (frozenData H D hD) s(u, v) =
      Nat.log 2 (min (degreeRank (D u)) (degreeRank (D v))) := by
  change Nat.log 2 (min (degreeRank (D (s(u, v).out.1)))
    (degreeRank (D (s(u, v).out.2)))) = _
  have he : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq _
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, min_comm]

open scoped Classical in
/-- A spanning original subgraph, restricted by log-geometric level rather than color. -/
noncomputable def bin (H : SimpleGraph A) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) (j : ℕ) : SimpleGraph A :=
  restrictColors H (level (frozenData H D hD)) {j}

open scoped Classical in
lemma bin_le (H : SimpleGraph A) (D : A → ℕ) (hD : ∀ a, H.degree a ≤ D a) (j : ℕ) :
    bin H D hD j ≤ H := restrictColors_le H _ _

open scoped Classical in
@[simp] lemma mem_edgeSet_bin (H : SimpleGraph A) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) (j : ℕ) (e : Sym2 A) :
    e ∈ (bin H D hD j).edgeSet ↔ e ∈ group (frozenData H D hD) j := by
  simp only [bin, mem_edgeSet_restrictColors, Finset.mem_singleton,
    mem_group, frozenData_edges, mem_edgeFinset]

open scoped Classical in
@[simp] lemma edgeFinset_bin (H : SimpleGraph A) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) (j : ℕ) :
    (bin H D hD j).edgeFinset = group (frozenData H D hD) j := by
  classical
  ext e
  rw [mem_edgeFinset, mem_edgeSet_bin]

open scoped Classical in
/-- Bins are pairwise disjoint as original graphs, not merely in an arithmetic model. -/
lemma bin_disjoint (H : SimpleGraph A) (D : A → ℕ) (hD : ∀ a, H.degree a ≤ D a)
    {i j : ℕ} (hij : i ≠ j) : Disjoint (bin H D hD i) (bin H D hD j) := by
  classical
  apply disjoint_edgeSet.mp
  apply Set.disjoint_left.mpr
  intro e hei hej
  exact Finset.disjoint_left.mp (group_disjoint (frozenData H D hD) hij)
    ((mem_edgeSet_bin H D hD i e).mp hei) ((mem_edgeSet_bin H D hD j e).mp hej)

open scoped Classical in
/-- The finite union of occupied bin graphs is exactly the original graph. -/
lemma bins_sup (H : SimpleGraph A) (D : A → ℕ) (hD : ∀ a, H.degree a ≤ D a) :
    (indices (frozenData H D hD)).sup (bin H D hD) = H := by
  classical
  apply le_antisymm (Finset.sup_le (fun j _ => bin_le H D hD j))
  intro u v huv
  have he : s(u, v) ∈ (frozenData H D hD).edges := by
    simpa only [frozenData_edges, mem_edgeFinset, mem_edgeSet] using huv
  have hi : level (frozenData H D hD) s(u, v) ∈ indices (frozenData H D hD) :=
    Finset.mem_image_of_mem _ he
  exact (Finset.le_sup (f := bin H D hD) hi)
    ((mem_edgeSet_bin H D hD _ _).mpr (Finset.mem_filter.mpr ⟨he, rfl⟩))

open scoped Classical in
/-- Every endpoint of a bin edge belongs to the actual support used for its cost. -/
lemma bin_supported (H : SimpleGraph A) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) (j : ℕ) :
    ∀ u v, (bin H D hD j).Adj u v → u ∈ support (frozenData H D hD) j := by
  intro u v huv
  have he : s(u, v) ∈ group (frozenData H D hD) j := (mem_edgeSet_bin H D hD j _).mp huv
  exact (mem_support (frozenData H D hD) j u).mpr
    ⟨s(u, v), he, (mem_iff_out s(u, v) u).mp (Sym2.mem_mk_left u v)⟩

open scoped Classical in
/-- A bin's actual lifted graph has a support-local exact decomposition.
The parameter `t = 2^(j+1)-1` gives cost `12|S|(t+1)^2 = 48|S|4^j`. -/
theorem bin_decomposition (H : SimpleGraph A) (c : Sym2 A → B) (hp : Proper H c)
    (D : A → ℕ) (hD : ∀ a, H.degree a ≤ D a) (j : ℕ) :
    HasDecomposition (graph (bin H D hD j) c)
      (48 * (support (frozenData H D hD) j).card * 4 ^ j) := by
  classical
  let t := 2 ^ (j + 1) - 1
  have ht : t + 1 = 2 ^ (j + 1) := by
    have hpos : 0 < 2 ^ (j + 1) := pow_pos (by decide) _
    dsimp [t]
    omega
  have h := decomposition_of_support_edge_le_dyadic (bin H D hD j) c
    (hp.mono (bin_le H D hD j))
    (Subtype.val : (support (frozenData H D hD) j) → A) Subtype.val_injective
    (fun u v huv => ⟨⟨u, bin_supported H D hD j u v huv⟩, rfl⟩) t (by
      rw [edgeFinset_bin, Fintype.card_coe]
      exact (card_group_le_card_support_mul_pow (frozenData H D hD) j).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))))
  have hcost : 12 * (support (frozenData H D hD) j).card * (t + 1) ^ 2 =
      48 * (support (frozenData H D hD) j).card * 4 ^ j := by
    rw [ht, ← four_pow_eq_two_pow_sq, pow_succ]
    ring
  simpa only [Fintype.card_coe, hcost] using h

end GraphBins
end ColoredLift.LogGeometric

namespace ColoredLift

open SimpleGraph LogGeometric
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

open scoped Classical in
/-- **Quadratic frozen-degree profile.** This is an exact decomposition of the
proper colored lift. The frozen bounds may be arbitrarily slack, high-rank
nonowners are allowed, and there is no term depending on the number of colors. -/
theorem decomposition_log_geometric_of_degree_le (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) (D : A → ℕ) (hD : ∀ a, H.degree a ≤ D a) :
    HasDecomposition (graph H c) (64 * ∑ a, (Nat.log 2 (D a + 1) + 1) ^ 2) := by
  classical
  have h := HasDecomposition.lift_partition H c hp (indices (frozenData H D hD))
    (bin H D hD) (fun j => 48 * (support (frozenData H D hD) j).card * 4 ^ j)
    (fun j _ => bin_le H D hD j)
    (fun _ _ _ _ hij => bin_disjoint H D hD hij) (bins_sup H D hD)
    (fun j _ => bin_decomposition H c hp D hD j)
  apply h.mono
  simpa only [DegreeProfile.degreeRank, frozenData_degree] using
    weighted_support_cost_le (frozenData H D hD)

open scoped Classical in
/-- The quadratic profile with the original degrees themselves as frozen bounds. -/
theorem decomposition_log_geometric (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) :
    HasDecomposition (graph H c) (64 * ∑ a, (Nat.log 2 (H.degree a + 1) + 1) ^ 2) :=
  decomposition_log_geometric_of_degree_le H c hp (fun a => H.degree a) (fun _ => le_rfl)

open scoped Classical in
/-- The frozen-degree theorem for a coloring defined only on actual edges.
No nonemptiness assumption is made on either vertex type. -/
theorem edgeColoring_decomposition_log_geometric_of_degree_le (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) :
    HasDecomposition (edgeColorGraph H c) (64 * ∑ a, (Nat.log 2 (D a + 1) + 1) ^ 2) := by
  classical
  cases isEmpty_or_nonempty B with
  | inl hB =>
    let : IsEmpty B := hB
    rw [edgeColorGraph_eq_bot_of_isEmpty]
    refine ⟨∅, by simp, ?_, by simp⟩
    simp [IsDecomposition]
  | inr hB =>
    let : Nonempty B := hB
    rw [edgeColorGraph_eq_extend]
    exact decomposition_log_geometric_of_degree_le H (extendColor H c)
      (extendColor_proper hp) D hD

open scoped Classical in
/-- The original-degree quadratic profile for an edge-subtype coloring. -/
theorem edgeColoring_decomposition_log_geometric (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) :
    HasDecomposition (edgeColorGraph H c)
      (64 * ∑ a, (Nat.log 2 (H.degree a + 1) + 1) ^ 2) :=
  edgeColoring_decomposition_log_geometric_of_degree_le H c hp
    (fun a => H.degree a) (fun _ => le_rfl)

open scoped Classical in
/-- Explicit exact finite partition for a total coloring and arbitrary frozen bounds. -/
theorem exists_decomposition_log_geometric_total_of_degree_le (H : SimpleGraph A)
    (c : Sym2 A → B) (hp : Proper H c) (D : A → ℕ) (hD : ∀ a, H.degree a ≤ D a) :
    ∃ P : Finset (graph H c).Subgraph,
      (∀ K ∈ P, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      IsDecomposition (graph H c) P ∧
      P.card ≤ 64 * ∑ a, (Nat.log 2 (D a + 1) + 1) ^ 2 :=
  decomposition_log_geometric_of_degree_le H c hp D hD

open scoped Classical in
/-- Explicit exact finite partition for an edge-subtype coloring and frozen bounds. -/
theorem exists_decomposition_log_geometric_of_degree_le (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) (D : A → ℕ)
    (hD : ∀ a, H.degree a ≤ D a) :
    ∃ P : Finset (edgeColorGraph H c).Subgraph,
      (∀ K ∈ P, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      IsDecomposition (edgeColorGraph H c) P ∧
      P.card ≤ 64 * ∑ a, (Nat.log 2 (D a + 1) + 1) ^ 2 :=
  edgeColoring_decomposition_log_geometric_of_degree_le H c hp D hD

open scoped Classical in
/-- Explicit quadratic original-degree profile, including empty vertex/color types. -/
theorem exists_decomposition_log_geometric (H : SimpleGraph A)
    (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) :
    ∃ P : Finset (edgeColorGraph H c).Subgraph,
      (∀ K ∈ P, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      IsDecomposition (edgeColorGraph H c) P ∧
      P.card ≤ 64 * ∑ a, (Nat.log 2 (H.degree a + 1) + 1) ^ 2 :=
  edgeColoring_decomposition_log_geometric H c hp

end ColoredLift
