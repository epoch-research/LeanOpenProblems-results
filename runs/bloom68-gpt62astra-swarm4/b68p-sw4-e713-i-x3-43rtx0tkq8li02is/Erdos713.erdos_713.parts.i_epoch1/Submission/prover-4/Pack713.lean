import FormalConjecturesUtil

/-!
# Packing near-twins in a finite graph

Finite form of the “actual clusters” step (§81). `ndist` counts the symmetric
difference of two neighborhoods, without normalizing by a degree scale. The balls below range over **all** vertices, not just `good`.
`exists_packing` produces disjoint clusters indexed by a finset of good centers:
each cluster contains its entire small ball and is contained in a ball of three
times the radius. No transitivity of a twin relation is needed.

`Packing.covered_card_bounds` counts the fibers. `Packing.edge_loss_le` bounds
edge loss on deleting the uncovered vertices using the global squared degree error.
-/

namespace Erdos713.Compress

open scoped BigOperators symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Unnormalized neighborhood distance: the number of vertices adjacent to exactly one endpoint. -/
def ndist (x y : V) : ℝ :=
  (((G.neighborFinset x \ G.neighborFinset y) ∪ (G.neighborFinset y \ G.neighborFinset x)).card : ℝ)

@[simp] theorem ndist_self (x : V) : ndist G x x = 0 := by simp [ndist]

theorem ndist_nonneg (x y : V) : 0 ≤ ndist G x y := Nat.cast_nonneg _

theorem ndist_comm (x y : V) : ndist G x y = ndist G y x := by
  unfold ndist
  rw [Finset.union_comm]

private theorem card_triangle (s t u : Finset V) :
    (s ∆ u).card ≤ (s ∆ t).card + (t ∆ u).card :=
  (Finset.card_le_card (symmDiff_triangle s t u)).trans (Finset.card_union_le _ _)

theorem ndist_triangle (x y z : V) : ndist G x z ≤ ndist G x y + ndist G y z := by
  unfold ndist
  exact_mod_cast card_triangle (G.neighborFinset x) (G.neighborFinset y) (G.neighborFinset z)

/-- Closed ball, including vertices outside any set of good centers. -/
noncomputable def ball (x : V) (r : ℝ) : Finset V :=
  Finset.univ.filter fun y => ndist G x y ≤ r

variable {G} in
@[simp] theorem mem_ball {x y : V} {r : ℝ} : y ∈ ball G x r ↔ ndist G x y ≤ r := by
  simp [ball]

variable {G} in
theorem ball_mono {x : V} {r t : ℝ} (h : r ≤ t) : ball G x r ⊆ ball G x t :=
  fun _ hy => mem_ball.mpr ((mem_ball.mp hy).trans h)

/-- A maximal separated family of good vertices covers `good` at the same radius. -/
theorem exists_separated_net (good : Finset V) {r : ℝ} (hr : 0 ≤ r) :
    ∃ s : Finset V, s ⊆ good ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ndist G i j) ∧
      ∀ x ∈ good, ∃ c ∈ s, ndist G c x ≤ r := by
  classical
  let ok (s : Finset V) : Prop := s ⊆ good ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ndist G i j
  have he : ok ∅ := by simp [ok]
  obtain ⟨s, _, hs⟩ := Finite.exists_le_maximal he
  obtain ⟨hgood, hsep⟩ := hs.prop
  refine ⟨s, hgood, hsep, ?_⟩
  intro x hx
  by_contra! hfar
  have hins : ok (insert x s) := by
    refine ⟨Finset.insert_subset hx hgood, ?_⟩
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with hi' | hi'
    · rcases Finset.mem_insert.mp hj with hj' | hj'
      · exact (hij (hi'.trans hj'.symm)).elim
      · rw [hi', ndist_comm]
        exact hfar j hj'
    · rcases Finset.mem_insert.mp hj with hj' | hj'
      · rw [hj']
        exact hfar i hi'
      · exact hsep i hi' j hj' hij
  have hxs : x ∈ s := hs.le_of_ge hins (Finset.subset_insert x s) (Finset.mem_insert_self x s)
  exact (not_lt_of_ge hr) (by simpa using hfar x hxs)

/-- A packing certificate. The index type `↑centers` is finite even when `good` is empty. -/
structure Packing (good : Finset V) (rad lo hi : ℝ) where
  centers : Finset V
  centers_good : centers ⊆ good
  C : ↑centers → Finset V
  rad_nonneg : 0 ≤ rad
  separated : Pairwise fun i j : ↑centers => 3 * rad < ndist G i j
  small_subset : ∀ i : ↑centers, ball G i rad ⊆ C i
  subset_ball : ∀ i, C i ⊆ ball G i (3 * rad)
  disjoint : Pairwise fun i j => Disjoint (C i) (C j)
  cover : ∀ x ∈ good, ∃ i, x ∈ C i
  size_lo : ∀ i, lo ≤ ((C i).card : ℝ)
  size_hi : ∀ i, ((C i).card : ℝ) ≤ hi

/-- Pack the good vertices, assuming size bounds on the small and large balls about them.
The clusters themselves may include non-good vertices (needed for the small-ball guarantee). -/
theorem exists_packing (good : Finset V) {rad lo hi : ℝ} (hrad : 0 ≤ rad)
    (hlo : ∀ x ∈ good, lo ≤ ((ball G x rad).card : ℝ))
    (hhi : ∀ x ∈ good, ((ball G x (6 * rad)).card : ℝ) ≤ hi) :
    Nonempty (Packing G good rad lo hi) := by
  classical
  obtain ⟨s, hgood, hsep, hnet⟩ := exists_separated_net G good (show 0 ≤ 3 * rad by linarith)
  -- Truncate the Voronoi cells at radius `3 * rad`. Choosing only on `U` avoids
  -- needing an arbitrary center when there are no centers at all.
  let U := s.biUnion fun c => ball G c (3 * rad)
  have hnear (x : ↑U) : ∃ c : ↑s, ndist G c x ≤ 3 * rad ∧
      ∀ b : ↑s, ndist G c x ≤ ndist G b x := by
    obtain ⟨b, hb, hbx⟩ := Finset.mem_biUnion.mp x.property
    obtain ⟨c, hc, hmin⟩ := s.exists_min_image (fun c => ndist G c x) ⟨b, hb⟩
    exact ⟨⟨c, hc⟩, (hmin b hb).trans (mem_ball.mp hbx), fun b => hmin b b.property⟩
  choose nearest hclose hmin using hnear
  let C (i : ↑s) : Finset V :=
    Finset.univ.filter fun x => ∃ hx : x ∈ U, nearest ⟨x, hx⟩ = i
  have memC {i : ↑s} {x : V} : x ∈ C i ↔ ∃ hx : x ∈ U, nearest ⟨x, hx⟩ = i := by simp [C]
  have hsmall (i : ↑s) : ball G i rad ⊆ C i := by
    intro x hx
    have hix := mem_ball.mp hx
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨i, i.property, mem_ball.mpr (by linarith)⟩
    refine memC.mpr ⟨hxU, ?_⟩
    let j := nearest ⟨x, hxU⟩
    change j = i
    by_contra hji
    have hfar := hsep j j.property i i.property (fun h => hji (Subtype.ext h))
    have hnear : ndist G j x ≤ ndist G i x := hmin ⟨x, hxU⟩ i
    have ht := ndist_triangle G (j : V) x (i : V)
    rw [ndist_comm G x (i : V)] at ht
    linarith
  have hsub (i : ↑s) : C i ⊆ ball G i (3 * rad) := by
    intro x hx
    obtain ⟨hxU, rfl⟩ := memC.mp hx
    exact mem_ball.mpr (hclose ⟨x, hxU⟩)
  refine ⟨{ centers := s, centers_good := hgood, C := C, rad_nonneg := hrad,
            separated := fun i j h => hsep i i.property j j.property (fun e => h (Subtype.ext e)),
            small_subset := hsmall, subset_ball := hsub,
            disjoint := ?_, cover := ?_, size_lo := ?_, size_hi := ?_ }⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
    obtain ⟨_, hei⟩ := memC.mp hxi
    obtain ⟨_, hej⟩ := memC.mp hxj
    exact hij (hei.symm.trans hej)
  · intro x hx
    obtain ⟨c, hc, hcx⟩ := hnet x hx
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨c, hc, mem_ball.mpr hcx⟩
    exact ⟨nearest ⟨x, hxU⟩, memC.mpr ⟨hxU, rfl⟩⟩
  · intro i
    exact (hlo i (hgood i.property)).trans (Nat.cast_le.mpr (Finset.card_le_card (hsmall i)))
  · intro i
    refine le_trans ?_ (hhi i (hgood i.property))
    exact_mod_cast Finset.card_le_card ((hsub i).trans (ball_mono (by linarith : 3 * rad ≤ 6 * rad)))

/-- A degree discrepancy cannot exceed the number of mismatched neighbors. -/
theorem abs_degree_sub_le_ndist (x y : V) : |(G.degree x : ℝ) - G.degree y| ≤ ndist G x y := by
  have h (a b : V) : (G.degree a : ℝ) ≤ ndist G a b + G.degree b := by
    have hc := card_triangle (G.neighborFinset a) (G.neighborFinset b) ∅
    simp only [Finset.symmDiff_def, Finset.sdiff_empty, Finset.empty_sdiff, Finset.union_empty,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    unfold ndist
    exact_mod_cast hc
  have hy := h y x
  rw [ndist_comm G y x] at hy
  exact abs_le.mpr ⟨by linarith, by linarith [h x y]⟩

namespace Packing

variable {G} {good : Finset V} {rad lo hi : ℝ} (P : Packing G good rad lo hi)

theorem center_mem (i : ↑P.centers) : (i : V) ∈ P.C i :=
  P.small_subset i (mem_ball.mpr (by simpa using P.rad_nonneg))

theorem nonempty (i : ↑P.centers) : (P.C i).Nonempty := ⟨i, P.center_mem i⟩

theorem diam_le (i : ↑P.centers) {x y : V} (hx : x ∈ P.C i) (hy : y ∈ P.C i) :
    ndist G x y ≤ 6 * rad := by
  have hix := mem_ball.mp (P.subset_ball i hx)
  have hiy := mem_ball.mp (P.subset_ball i hy)
  have ht := ndist_triangle G x (i : V) y
  rw [ndist_comm G x (i : V)] at ht
  linarith

/-- Degree typicality at good centers propagates to the entire cluster. -/
theorem degree_close {d err : ℝ} (hdeg : ∀ c ∈ good, |(G.degree c : ℝ) - d| ≤ err)
    (i : ↑P.centers) {x : V} (hx : x ∈ P.C i) : |(G.degree x : ℝ) - d| ≤ 3 * rad + err := by
  refine (abs_sub_le _ (G.degree (i : V) : ℝ) _).trans (add_le_add ?_ (hdeg i (P.centers_good i.property)))
  rw [abs_sub_comm]
  exact (abs_degree_sub_le_ndist G i x).trans (mem_ball.mp (P.subset_ball i hx))

/-- The domain of the partial partition, as a finset on the original vertex type. -/
def covered : Finset V := Finset.univ.biUnion P.C

@[simp] theorem mem_covered {x : V} : x ∈ P.covered ↔ ∃ i, x ∈ P.C i := by simp [covered]

theorem existsUnique_cluster {x : V} (hx : x ∈ P.covered) : ∃! i, x ∈ P.C i := by
  obtain ⟨i, hxi⟩ := P.mem_covered.mp hx
  refine ⟨i, hxi, fun j hxj => ?_⟩
  by_contra hji
  exact Finset.disjoint_left.mp (P.disjoint hji) hxj hxi

theorem good_subset_covered : good ⊆ P.covered := fun x hx => P.mem_covered.mpr (P.cover x hx)

theorem card_uncovered_le : (Finset.univ \ P.covered).card ≤ (Finset.univ \ good).card :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff_right Finset.univ P.good_subset_covered)

theorem card_uncovered_add_card_covered :
    (Finset.univ \ P.covered).card + P.covered.card = Fintype.card V := by
  simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P.covered)

/-- A weight can be summed either over covered vertices or over the disjoint fibers. -/
theorem sum_covered {M : Type*} [AddCommMonoid M] (w : V → M) :
    ∑ x ∈ P.covered, w x = ∑ i, ∑ x ∈ P.C i, w x :=
  Finset.sum_biUnion fun _ _ _ _ hij => P.disjoint hij

theorem card_covered : P.covered.card = ∑ i, (P.C i).card :=
  Finset.card_biUnion fun _ _ _ _ hij => P.disjoint hij

/-- Cardinal bounds in multiplication form: there are no sign or nonzero side conditions. -/
theorem covered_card_bounds : (P.centers.card : ℝ) * lo ≤ P.covered.card ∧
    (P.covered.card : ℝ) ≤ P.centers.card * hi := by
  rw [P.card_covered, Nat.cast_sum]
  constructor
  · calc
      (P.centers.card : ℝ) * lo = ∑ _i : ↑P.centers, lo := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => P.size_lo i
  · calc
      _ ≤ ∑ _i : ↑P.centers, hi := Finset.sum_le_sum fun i _ => P.size_hi i
      _ = (P.centers.card : ℝ) * hi := by simp

/-- Bounds on the index count using only `good.card` and the ambient order. -/
theorem centers_card_bounds : (good.card : ℝ) ≤ P.centers.card * hi ∧
    (P.centers.card : ℝ) * lo ≤ Fintype.card V :=
  ⟨(Nat.cast_le.mpr (Finset.card_le_card P.good_subset_covered)).trans P.covered_card_bounds.2,
    P.covered_card_bounds.1.trans (Nat.cast_le.mpr P.covered.card_le_univ)⟩

theorem centers_card_div_bounds (hlo : 0 < lo) (hhi : 0 < hi) :
    good.card / hi ≤ (P.centers.card : ℝ) ∧ (P.centers.card : ℝ) ≤ Fintype.card V / lo :=
  ⟨(div_le_iff₀ hhi).mpr P.centers_card_bounds.1, (le_div_iff₀ hlo).mpr P.centers_card_bounds.2⟩

end Packing

/- Degree volume of a small deleted set. -/

omit [DecidableEq V] in
/-- Deterministic Cauchy–Schwarz: the error on any set is controlled by its size and the
*global* sum of squared errors. The reference weight `d` need not be the actual mean. -/
theorem sum_deviation_sq_le (w : V → ℝ) (s : Finset V) (d : ℝ) :
    ((∑ x ∈ s, w x) - s.card * d) ^ 2 ≤ s.card * ∑ x : V, (w x - d) ^ 2 := by
  calc
    _ = (∑ x ∈ s, (w x - d)) ^ 2 := by simp [Finset.sum_sub_distrib]
    _ ≤ s.card * ∑ x ∈ s, (w x - d) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun x _ _ => sq_nonneg (w x - d)))
      (Nat.cast_nonneg _)

omit [DecidableEq V] in
/-- Total degree incident at the dropped vertices, before deleting them. -/
theorem degree_volume_le (s : Finset V) (d : ℝ) :
    (∑ x ∈ s, (G.degree x : ℝ)) ≤ s.card * d +
      Real.sqrt (s.card * ∑ x : V, ((G.degree x : ℝ) - d) ^ 2) := by
  linarith only [Real.le_sqrt_of_sq_le (sum_deviation_sq_le (fun x => (G.degree x : ℝ)) s d)]

omit [DecidableEq V] in
/-- Fractional version: dropping at most `η n` vertices with squared degree error at most
`ε n d²` costs at most `(η + √(η ε)) n d` degree volume. No division, even for `n = 0`. -/
theorem degree_volume_le_of_small (s : Finset V) {d η ε : ℝ}
    (hd : 0 ≤ d) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hs : (s.card : ℝ) ≤ η * Fintype.card V)
    (hvar : (∑ x : V, ((G.degree x : ℝ) - d) ^ 2) ≤ ε * Fintype.card V * d ^ 2) :
    (∑ x ∈ s, (G.degree x : ℝ)) ≤ (η + Real.sqrt (η * ε)) * Fintype.card V * d := by
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine (degree_volume_le G s d).trans ?_
  calc
    _ ≤ η * n * d + Real.sqrt ((η * n) * (ε * n * d ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_right hs hd) (Real.sqrt_le_sqrt
        (mul_le_mul hs hvar (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hη hn)))
    _ = _ := by
      rw [show η * n * (ε * n * d ^ 2) = (η * ε) * (n * d) ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg hη hε), Real.sqrt_sq (mul_nonneg hn hd)]
      dsimp [n]
      ring

variable {G} in
/-- Apply the fractional degree-volume estimate directly to the vertices skipped by a packing. -/
theorem Packing.dropped_volume_le {good : Finset V} {rad lo hi : ℝ} (P : Packing G good rad lo hi)
    {d η ε : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hbad : ((Finset.univ \ good).card : ℝ) ≤ η * Fintype.card V)
    (hvar : (∑ x : V, ((G.degree x : ℝ) - d) ^ 2) ≤ ε * Fintype.card V * d ^ 2) :
    (∑ x ∈ Finset.univ \ P.covered, (G.degree x : ℝ)) ≤
      (η + Real.sqrt (η * ε)) * Fintype.card V * d :=
  degree_volume_le_of_small G _ hd hη hε ((Nat.cast_le.mpr P.card_uncovered_le).trans hbad) hvar

/-- When inducing on `keep`, each lost edge can be charged to at least one outside endpoint. -/
theorem edge_count_le_induce_add_volume (keep : Finset V) :
    G.edgeFinset.card ≤ (G.induce (keep : Set V)).edgeFinset.card +
      ∑ x ∈ Finset.univ \ keep, G.degree x := by
  classical
  let p (e : Sym2 V) : Prop := e.toFinset ⊆ keep
  have hsplit := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) p
  have hkeep : (G.edgeFinset.filter p).card = (G.induce (keep : Set V)).edgeFinset.card :=
    SimpleGraph.card_filter_edgeFinset_toFinset_subset keep
  have hsub : (G.edgeFinset.filter fun e => ¬p e) ⊆
      (Finset.univ \ keep).biUnion (fun x => G.incidenceFinset x) := by
    intro e he
    obtain ⟨heG, hout⟩ := Finset.mem_filter.mp he
    obtain ⟨v, hve, hv⟩ := Finset.not_subset.mp hout
    refine Finset.mem_biUnion.mpr ⟨v, by simp [hv], ?_⟩
    rw [G.incidenceFinset_eq_filter]
    exact Finset.mem_filter.mpr ⟨heG, Sym2.mem_toFinset.mp hve⟩
  rw [← hsplit, hkeep]
  apply Nat.add_le_add_left
  simpa only [SimpleGraph.card_incidenceFinset_eq_degree] using
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le

variable {G} in
/-- The same error budget controls the actual number of (unordered) edges lost. -/
theorem Packing.edge_loss_le {good : Finset V} {rad lo hi : ℝ} (P : Packing G good rad lo hi)
    {d η ε : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hbad : ((Finset.univ \ good).card : ℝ) ≤ η * Fintype.card V)
    (hvar : (∑ x : V, ((G.degree x : ℝ) - d) ^ 2) ≤ ε * Fintype.card V * d ^ 2) :
    (G.edgeFinset.card : ℝ) - (G.induce (P.covered : Set V)).edgeFinset.card ≤
      (η + Real.sqrt (η * ε)) * Fintype.card V * d := by
  have hedges : (G.edgeFinset.card : ℝ) ≤ (G.induce (P.covered : Set V)).edgeFinset.card +
      ∑ x ∈ Finset.univ \ P.covered, (G.degree x : ℝ) := by
    exact_mod_cast edge_count_le_induce_add_volume G P.covered
  linarith only [hedges, P.dropped_volume_le hd hη hε hbad hvar]

end Erdos713.Compress
