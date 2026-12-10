import Submission.Defs

/-!
# Two-threshold pruning for edges touching a vertex set

All the tests in the pruning procedure range over the *ambient* vertices,
not just the complement of the initial set. For each threshold we keep a
sum of capped degrees into the active set. Erasing a bad vertex uses up at
least one unit of the sum of the two normalized potentials.

`exists_pruned` gives the exact two-threshold bound. `exists_power_pruned`
gives size and degree bounds on three explicit bands as soon as `24 ≤ n ^ a`;
`exists_pruned_core_large` specializes this to sufficiently large orders at `a = 10⁻⁶`.
-/

open SimpleGraph

namespace EG184

variable {V : Type*} [Fintype V]

open Classical in
/-- Degree of `y` into `A`, regardless of whether `y` itself lies in `A`. -/
noncomputable def degInto (G : SimpleGraph V) (A : Finset V) (y : V) : ℕ :=
  (G.neighborFinset y ∩ A).card

/-- Unfold `degInto` also when the caller supplies its own finiteness/decidability instances. -/
lemma degInto_eq_card_inter (G : SimpleGraph V) (A : Finset V) (y : V)
    [DecidableEq V] [Fintype (G.neighborSet y)] :
    degInto G A y = (G.neighborFinset y ∩ A).card := by
  unfold degInto
  congr 1
  ext z
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]

/-- On a vertex of `A`, degree into `A` is degree in the induced graph on `A`. -/
lemma degree_induce_eq_degInto (G : SimpleGraph V) (A : Finset V) (x : (A : Set V))
    [Fintype ((G.induce (A : Set V)).neighborSet x)] :
    (G.induce (A : Set V)).degree x = degInto G A x := by
  classical
  have h := congrArg Finset.card
    (SimpleGraph.map_neighborFinset_induce (G := G) (s := (A : Set V)) x)
  simp only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, Finset.toFinset_coe] at h
  exact (congrArg (fun f => @SimpleGraph.degree _ (G.induce (A : Set V)) x f)
    (Subsingleton.elim _ _)).trans h

lemma degInto_mono (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) (y : V) :
    degInto G A y ≤ degInto G B y := by
  classical
  exact Finset.card_le_card (Finset.inter_subset_inter_left h)

open Classical in
/-- Neighbors of `x` with degree into `A` strictly below the real cutoff `q`. -/
noncomputable def lowNeighbors (G : SimpleGraph V) (A : Finset V) (q : ℝ) (x : V) : Finset V :=
  (G.neighborFinset x).filter fun y => (degInto G A y : ℝ) < q

@[simp] lemma mem_lowNeighbors {G : SimpleGraph V} {A : Finset V} {q : ℝ} {x y : V} :
    y ∈ lowNeighbors G A q x ↔ G.Adj x y ∧ (degInto G A y : ℝ) < q := by
  classical
  simp [lowNeighbors]

/-- Read `lowNeighbors` as a filter of the ambient neighborhood. -/
lemma lowNeighbors_eq_filter (G : SimpleGraph V) (A : Finset V) (q : ℝ) (x : V)
    [Fintype (G.neighborSet x)] : lowNeighbors G A q x =
      (G.neighborFinset x).filter (fun y => (degInto G A y : ℝ) < q) := by
  ext y
  rw [mem_lowNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset]

private noncomputable def capSum (G : SimpleGraph V) (A : Finset V) (q : ℝ) : ℝ :=
  ∑ y : V, min q (degInto G A y : ℝ)

private lemma capSum_nonneg (G : SimpleGraph V) (A : Finset V) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ capSum G A q :=
  Finset.sum_nonneg fun _ _ => le_min hq (Nat.cast_nonneg _)

private lemma capSum_le (G : SimpleGraph V) (A : Finset V) (q : ℝ) :
    capSum G A q ≤ Fintype.card V * q := by
  calc
    _ ≤ ∑ _y : V, q := Finset.sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp

/-- Every low neighbor loses a full unit: its *old* degree is already under
the cap. The other summands cannot increase. -/
private lemma capSum_erase [DecidableEq V] (G : SimpleGraph V) (A : Finset V) (q : ℝ)
    {x : V} (hx : x ∈ A) :
    capSum G (A.erase x) q + (lowNeighbors G A q x).card ≤ capSum G A q := by
  classical
  have hcount : ((lowNeighbors G A q x).card : ℝ) =
      ∑ y : V, if y ∈ lowNeighbors G A q x then (1 : ℝ) else 0 := by
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hcount, capSum, capSum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hmono : (degInto G (A.erase x) y : ℝ) ≤ degInto G A y := by
    exact_mod_cast degInto_mono G (Finset.erase_subset x A) y
  by_cases hy : y ∈ lowNeighbors G A q x
  · obtain ⟨hxy, hq⟩ := mem_lowNeighbors.mp hy
    rw [if_pos hy, min_eq_right (hmono.trans hq.le), min_eq_right hq.le]
    have hm : x ∈ G.neighborFinset y ∩ A :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hx⟩
    have he : degInto G (A.erase x) y + 1 = degInto G A y := by
      rw [degInto_eq_card_inter, degInto_eq_card_inter, Finset.inter_erase]
      exact Finset.card_erase_add_one hm
    exact le_of_eq (by exact_mod_cast he)
  · rw [if_neg hy, add_zero]
    exact min_le_min_left q hmono

/-- Deterministic pruning with two thresholds. The loss bound uses the order
of the whole graph; in particular there is no independence hypothesis on `S`. -/
theorem exists_pruned [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {L r b T : ℝ}
    (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ b) (hT : 0 < T) :
    ∃ A ⊆ S, (∀ u ∈ A, ((lowNeighbors G A r u).card : ℝ) ≤ L ∧
        ((lowNeighbors G A b u).card : ℝ) ≤ T) ∧
      ((S \ A).card : ℝ) ≤ Fintype.card V * r / L + Fintype.card V * b / T := by
  classical
  let P (A : Finset V) := capSum G A r / L + capSum G A b / T
  let GoodAt (A : Finset V) (u : V) := ((lowNeighbors G A r u).card : ℝ) ≤ L ∧
    ((lowNeighbors G A b u).card : ℝ) ≤ T
  have drop (A : Finset V) {u : V} (hu : u ∈ A) (hbad : ¬ GoodAt A u) :
      P (A.erase u) + 1 ≤ P A := by
    have h₁ := div_le_div_of_nonneg_right (capSum_erase G A r hu) hL.le
    have h₂ := div_le_div_of_nonneg_right (capSum_erase G A b hu) hT.le
    rw [add_div] at h₁ h₂
    have hcharge : 1 ≤ ((lowNeighbors G A r u).card : ℝ) / L + (lowNeighbors G A b u).card / T := by
      by_cases hl : ((lowNeighbors G A r u).card : ℝ) ≤ L
      · have ht : T ≤ (lowNeighbors G A b u).card := le_of_not_ge fun h => hbad ⟨hl, h⟩
        exact le_add_of_nonneg_of_le (by positivity) ((one_le_div hT).mpr ht)
      · exact le_add_of_le_of_nonneg ((one_le_div hL).mpr (le_of_not_ge hl)) (by positivity)
    dsimp only [P]
    linarith only [h₁, h₂, hcharge]
  have run (B : Finset V) : ∃ A ⊆ B, (∀ u ∈ A, GoodAt A u) ∧
      (B.card : ℝ) - A.card + P A ≤ P B := by
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      by_cases hg : ∀ u ∈ B, GoodAt B u
      · exact ⟨B, Finset.Subset.rfl, hg, by simp⟩
      · obtain ⟨u, hu'⟩ := not_forall.mp hg
        obtain ⟨hu, hbad⟩ := Classical.not_imp.mp hu'
        obtain ⟨A, hA, hgA, hcost⟩ := ih (B.erase u) (Finset.erase_ssubset hu)
        refine ⟨A, hA.trans (Finset.erase_subset u B), hgA, ?_⟩
        have he : ((B.erase u).card : ℝ) + 1 = B.card := by
          exact_mod_cast Finset.card_erase_add_one hu
        linarith only [hcost, he, drop B hu hbad]
  obtain ⟨A, hA, hg, hcost⟩ := run S
  refine ⟨A, hA, hg, ?_⟩
  rw [Finset.cast_card_sdiff hA]
  have hnonneg : 0 ≤ P A := add_nonneg (div_nonneg (capSum_nonneg G A hr) hL.le)
    (div_nonneg (capSum_nonneg G A hb) hT.le)
  have hS : P S ≤ _ := add_le_add (div_le_div_of_nonneg_right (capSum_le G S r) hL.le)
    (div_le_div_of_nonneg_right (capSum_le G S b) hT.le)
  linarith only [hnonneg, hcost, hS]

/- The vertex bands and their degrees in `touch G A`. -/

open Classical in
/-- Thick vertices outside the *final* active set. -/
noncomputable def thick (G : SimpleGraph V) (A : Finset V) (r : ℝ) : Finset V :=
  Aᶜ.filter fun x => r ≤ (degInto G A x : ℝ)

open Classical in
/-- Middle vertices: the lower cutoff is inclusive, the upper one exclusive. -/
noncomputable def middle (G : SimpleGraph V) (A : Finset V) (r b : ℝ) : Finset V :=
  Aᶜ.filter fun x => b ≤ (degInto G A x : ℝ) ∧ (degInto G A x : ℝ) < r

open Classical in
/-- Thin vertices outside the final active set (which can include vertices erased from `S`). -/
noncomputable def thin (G : SimpleGraph V) (A : Finset V) (b : ℝ) : Finset V :=
  Aᶜ.filter fun x => (degInto G A x : ℝ) < b

open Classical in
/-- The active set together with all thick outsiders. -/
noncomputable def pruneCore (G : SimpleGraph V) (A : Finset V) (r : ℝ) : Finset V :=
  A ∪ thick G A r

/-- The attachment graph has precisely the edges from `A` to thin outsiders. -/
noncomputable abbrev thinAttachment (G : SimpleGraph V) (A : Finset V) (b : ℝ) : SimpleGraph V :=
  touch (touch G A) (thin G A b)

@[simp] lemma mem_thick {G : SimpleGraph V} {A : Finset V} {r : ℝ} {x : V} :
    x ∈ thick G A r ↔ x ∉ A ∧ r ≤ (degInto G A x : ℝ) := by
  classical
  simp [thick]

@[simp] lemma mem_middle {G : SimpleGraph V} {A : Finset V} {r b : ℝ} {x : V} :
    x ∈ middle G A r b ↔ x ∉ A ∧ b ≤ (degInto G A x : ℝ) ∧ (degInto G A x : ℝ) < r := by
  classical
  simp [middle]

@[simp] lemma mem_thin {G : SimpleGraph V} {A : Finset V} {b : ℝ} {x : V} :
    x ∈ thin G A b ↔ x ∉ A ∧ (degInto G A x : ℝ) < b := by
  classical
  simp [thin]

@[simp] lemma mem_pruneCore {G : SimpleGraph V} {A : Finset V} {r : ℝ} {x : V} :
    x ∈ pruneCore G A r ↔ x ∈ A ∨ r ≤ (degInto G A x : ℝ) := by
  classical
  simp only [pruneCore, Finset.mem_union, mem_thick]
  tauto

/-- After including the active vertices in the core, the three bands partition all vertices. -/
theorem pruneCore_partition [DecidableEq V] (G : SimpleGraph V) (A : Finset V) {r b : ℝ}
    (hbr : b ≤ r) :
    Disjoint (pruneCore G A r) (middle G A r b) ∧ Disjoint (pruneCore G A r) (thin G A b) ∧
    Disjoint (middle G A r b) (thin G A b) ∧
    pruneCore G A r ∪ middle G A r b ∪ thin G A b = Finset.univ := by
  classical
  simp only [Finset.disjoint_left, mem_pruneCore, mem_middle, mem_thin, Finset.ext_iff,
    Finset.mem_union, Finset.mem_univ, iff_true]
  grind

omit [Fintype V] in
lemma neighborFinset_touch_of_mem (G : SimpleGraph V) {A : Finset V} {x : V}
    [Fintype ((touch G A).neighborSet x)] [Fintype (G.neighborSet x)] (hx : x ∈ A) :
    (touch G A).neighborFinset x = G.neighborFinset x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  simp [touch, hx]

omit [Fintype V] in
lemma neighborFinset_touch_of_notMem [DecidableEq V] (G : SimpleGraph V) {A : Finset V} {x : V}
    [Fintype ((touch G A).neighborSet x)] [Fintype (G.neighborSet x)] (hx : x ∉ A) :
    (touch G A).neighborFinset x = G.neighborFinset x ∩ A := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  simp [touch, hx]

@[simp] lemma degInto_touch (G : SimpleGraph V) (A : Finset V) (x : V) :
    degInto (touch G A) A x = degInto G A x := by
  classical
  by_cases hx : x ∈ A
  · simp only [degInto, neighborFinset_touch_of_mem G hx]
  · simp only [degInto, neighborFinset_touch_of_notMem G hx, Finset.inter_assoc, Finset.inter_self]

/-- For an active vertex, only low neighbors can be lost in passing to the core. -/
lemma degree_le_core_add_low (G : SimpleGraph V) (A : Finset V) (r : ℝ) {x : V}
    [Fintype (G.neighborSet x)] (hx : x ∈ A) :
    G.degree x ≤ degInto (touch G A) (pruneCore G A r) x + (lowNeighbors G A r x).card := by
  classical
  have hs : G.neighborFinset x ⊆ ((touch G A).neighborFinset x ∩ pruneCore G A r) ∪
      lowNeighbors G A r x := by
    intro y hy
    by_cases hd : (degInto G A y : ℝ) < r
    · exact Finset.mem_union_right _ (mem_lowNeighbors.mpr ⟨(G.mem_neighborFinset x y).mp hy, hd⟩)
    · apply Finset.mem_union_left
      rw [neighborFinset_touch_of_mem G hx]
      exact Finset.mem_inter.mpr ⟨hy, mem_pruneCore.mpr (Or.inr (le_of_not_gt hd))⟩
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

/-- Minimum internal degree on the core, counting edges only in `touch G A`. -/
theorem pruneCore_degree_lower (G : SimpleGraph V) [G.LocallyFinite] (A : Finset V) {d L r : ℝ}
    (hdeg : ∀ x ∈ A, d ≤ (G.degree x : ℝ))
    (hlow : ∀ x ∈ A, ((lowNeighbors G A r x).card : ℝ) ≤ L) {x : V} (hx : x ∈ pruneCore G A r) :
    min (d - L) r ≤ (degInto (touch G A) (pruneCore G A r) x : ℝ) := by
  classical
  rcases mem_pruneCore.mp hx with ha | hthick
  · apply (min_le_left _ _).trans
    have hd : (G.degree x : ℝ) ≤ degInto (touch G A) (pruneCore G A r) x +
        ((lowNeighbors G A r x).card : ℝ) := by exact_mod_cast degree_le_core_add_low G A r ha
    linarith only [hd, hdeg x ha, hlow x ha]
  · have hs : A ⊆ pruneCore G A r := Finset.subset_union_left
    have hd := degInto_mono (touch G A) hs x
    rw [degInto_touch] at hd
    exact (min_le_right _ _).trans (hthick.trans (by exact_mod_cast hd))

/-- Bounding the maximum degree of the entire thin attachment bounds both sides at once. -/
theorem thinAttachment_degree_le (G : SimpleGraph V) (A : Finset V) {b T : ℝ} (hT : 0 ≤ T)
    (hlow : ∀ u ∈ A, ((lowNeighbors G A b u).card : ℝ) ≤ T) (x : V)
    [Fintype ((thinAttachment G A b).neighborSet x)] :
    ((thinAttachment G A b).degree x : ℝ) ≤ max b T := by
  classical
  by_cases hx : x ∈ A
  · have hn : x ∉ thin G A b := fun h => (mem_thin.mp h).1 hx
    have hs : G.neighborFinset x ∩ thin G A b ⊆ lowNeighbors G A b x := by
      intro y hy
      obtain ⟨hnbr, hthin⟩ := Finset.mem_inter.mp hy
      exact mem_lowNeighbors.mpr ⟨(G.mem_neighborFinset x y).mp hnbr, (mem_thin.mp hthin).2⟩
    have hd : (thinAttachment G A b).degree x ≤ (lowNeighbors G A b x).card := by
      unfold thinAttachment SimpleGraph.degree
      rw [neighborFinset_touch_of_notMem (touch G A) hn,
        neighborFinset_touch_of_mem G hx]
      exact Finset.card_le_card hs
    exact (show ((thinAttachment G A b).degree x : ℝ) ≤ (lowNeighbors G A b x).card by
      exact_mod_cast hd).trans ((hlow x hx).trans (le_max_right _ _))
  · by_cases ht : x ∈ thin G A b
    · unfold thinAttachment SimpleGraph.degree
      rw [neighborFinset_touch_of_mem (touch G A) ht,
        neighborFinset_touch_of_notMem G hx]
      exact (mem_thin.mp ht).2.le.trans (le_max_left _ _)
    · have hi : A ∩ thin G A b = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_left.mpr fun _ ha ht => (mem_thin.mp ht).1 ha)
      unfold thinAttachment SimpleGraph.degree
      rw [neighborFinset_touch_of_notMem (touch G A) ht,
        neighborFinset_touch_of_notMem G hx, Finset.inter_assoc, hi, Finset.inter_empty,
        Finset.card_empty, Nat.cast_zero]
      exact hT.trans (le_max_right _ _)

/- Power cutoffs. -/

/-- The quantitative conclusions for the final active set. The graph used for the
core and middle degrees is `J = touch G A`, not the ambient graph on the core. -/
structure PrunedCoreBounds (G : SimpleGraph V) (A : Finset V) (n a : ℝ) : Prop where
  low_r : ∀ u ∈ A, ((lowNeighbors G A (n ^ (1 - 4 * a)) u).card : ℝ) ≤ n ^ (1 - 2 * a)
  low_b : ∀ u ∈ A, ((lowNeighbors G A (n ^ (1 - 90 * a)) u).card : ℝ) ≤ n ^ (1 - 72 * a)
  core_degree : ∀ x ∈ pruneCore G A (n ^ (1 - 4 * a)), n ^ (1 - 6 * a) ≤
    (degInto (touch G A) (pruneCore G A (n ^ (1 - 4 * a))) x : ℝ)
  middle_degree : ∀ x ∈ middle G A (n ^ (1 - 4 * a)) (n ^ (1 - 90 * a)), n ^ (1 - 100 * a) ≤
    (degInto (touch G A) A x : ℝ)
  thin_degree : ∀ (x : V) [Fintype ((thinAttachment G A (n ^ (1 - 90 * a))).neighborSet x)],
    ((thinAttachment G A (n ^ (1 - 90 * a))).degree x : ℝ) ≤ n ^ (1 - 72 * a)

/-- A direct `minDegree` interface for the induced core (on a nonempty vertex set). -/
theorem PrunedCoreBounds.core_minDegree {G : SimpleGraph V} {A : Finset V} {n a : ℝ}
    [DecidableRel ((touch G A).induce (pruneCore G A (n ^ (1 - 4 * a)) : Set V)).Adj]
    (h : PrunedCoreBounds G A n a) (hW : (pruneCore G A (n ^ (1 - 4 * a))).Nonempty) :
    n ^ (1 - 6 * a) ≤
      (((touch G A).induce (pruneCore G A (n ^ (1 - 4 * a)) : Set V)).minDegree : ℝ) := by
  classical
  let W := pruneCore G A (n ^ (1 - 4 * a))
  let : Nonempty (W : Set V) := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  obtain ⟨x, he⟩ := ((touch G A).induce (W : Set V)).exists_minimal_degree_vertex
  rw [he, degree_induce_eq_degInto]
  exact h.core_degree x x.property

/-- A direct `maxDegree` interface for the thin attachment. -/
theorem PrunedCoreBounds.thin_maxDegree {G : SimpleGraph V} {A : Finset V} {n a : ℝ}
    [DecidableRel (thinAttachment G A (n ^ (1 - 90 * a))).Adj]
    (h : PrunedCoreBounds G A n a) (hn : 0 ≤ n) :
    ((thinAttachment G A (n ^ (1 - 90 * a))).maxDegree : ℝ) ≤ n ^ (1 - 72 * a) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    rw [SimpleGraph.maxDegree_of_subsingleton, Nat.cast_zero]
    exact Real.rpow_nonneg hn _
  | inr hne =>
    obtain ⟨x, he⟩ := (thinAttachment G A (n ^ (1 - 90 * a))).exists_maximal_degree_vertex
    rw [he]
    exact h.thin_degree x

private lemma mul_rpow_le_of_gap {n a c p q : ℝ} (hn : 1 ≤ n) (hc : c ≤ n ^ a)
    (hpq : a + p ≤ q) : c * n ^ p ≤ n ^ q := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  calc
    _ ≤ n ^ a * n ^ p := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn0.le _)
    _ = n ^ (a + p) := (Real.rpow_add hn0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn hpq

/-- For any `a > 0`, `24 ≤ n^a` suffices. Take `L = n^(1 - 2a)` and `T = n^(1 - 72a)`:
then each term of the deletion budget is at most `n/24`, and the surviving size is
at least half the initial size. Degrees on `S` in the hypothesis are ambient degrees. -/
theorem exists_power_pruned (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) {a : ℝ}
    (ha : 0 < a) (hlarge : 24 ≤ (Fintype.card V : ℝ) ^ a)
    (hsize : (Fintype.card V : ℝ) ≤ 6 * S.card)
    (hdeg : ∀ x ∈ S, (Fintype.card V : ℝ) ^ (1 - a) ≤ G.degree x) :
    ∃ A ⊆ S, (S.card : ℝ) ≤ 2 * A.card ∧ PrunedCoreBounds G A (Fintype.card V) a := by
  classical
  let n : ℝ := Fintype.card V
  have hn1 : 1 ≤ n := by
    have hn : 1 ≤ Fintype.card V := by
      by_contra! h
      have hz : Fintype.card V = 0 := by omega
      norm_num [hz, Real.zero_rpow ha.ne'] at hlarge
    change (1 : ℝ) ≤ Fintype.card V
    exact_mod_cast hn
  have hn0 : 0 < n := zero_lt_one.trans_le hn1
  have pos (e : ℝ) : 0 < n ^ e := Real.rpow_pos_of_pos hn0 e
  have mono {p q : ℝ} (h : p ≤ q) : n ^ p ≤ n ^ q := Real.rpow_le_rpow_of_exponent_le hn1 h
  change 24 ≤ n ^ a at hlarge
  change n ≤ 6 * S.card at hsize
  have loss (p q : ℝ) (hgap : a + p ≤ q) : n * n ^ p / n ^ q ≤ n / 24 := by
    apply (div_le_iff₀ (pos q)).mpr
    calc
      _ = (n / 24) * (24 * n ^ p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_rpow_le_of_gap hn1 hlarge hgap) (by positivity)
  obtain ⟨A, hAS, hlow, hdel⟩ := exists_pruned G S (pos (1 - 2 * a)) (pos (1 - 4 * a)).le
    (pos (1 - 90 * a)).le (pos (1 - 72 * a))
  refine ⟨A, hAS, ?_, ?_⟩
  · rw [Finset.cast_card_sdiff hAS] at hdel
    change (S.card : ℝ) - A.card ≤ n * n ^ (1 - 4 * a) / n ^ (1 - 2 * a) +
      n * n ^ (1 - 90 * a) / n ^ (1 - 72 * a) at hdel
    linarith only [hdel, hsize, loss (1 - 4 * a) (1 - 2 * a) (by linarith),
      loss (1 - 90 * a) (1 - 72 * a) (by linarith)]
  refine ⟨fun u hu => (hlow u hu).1, fun u hu => (hlow u hu).2, ?_, ?_, ?_⟩
  · intro x hx
    have hcore := pruneCore_degree_lower G A (fun y hy => hdeg y (hAS hy))
      (fun y hy => (hlow y hy).1) hx
    change min (n ^ (1 - a) - n ^ (1 - 2 * a)) (n ^ (1 - 4 * a)) ≤ _ at hcore
    refine (le_min ?_ ?_).trans hcore
    · have h₂ : 2 * n ^ (1 - 2 * a) ≤ n ^ (1 - a) :=
        mul_rpow_le_of_gap hn1 ((by norm_num : (2 : ℝ) ≤ 24).trans hlarge) (by linarith)
      have h₆ : n ^ (1 - 6 * a) ≤ n ^ (1 - 2 * a) := mono (by linarith)
      change n ^ (1 - 6 * a) ≤ n ^ (1 - a) - n ^ (1 - 2 * a)
      linarith only [h₂, h₆]
    · exact mono (by linarith)
  · intro x hx
    rw [degInto_touch]
    exact (mono (show 1 - 100 * a ≤ 1 - 90 * a by linarith)).trans (mem_middle.mp hx).2.1
  · intro x _
    exact (thinAttachment_degree_le G A (pos (1 - 72 * a)).le (fun u hu => (hlow u hu).2) x).trans
      (max_le (mono (by linarith)) le_rfl)

/-- The exponent `10⁻⁶` as an exact real number. -/
noncomputable def pruneExponent : ℝ := 1 / 1000000

theorem pruneExponent_pos : 0 < pruneExponent := by norm_num [pruneExponent]

open Classical in
/-- Uniform sufficiently-large-order version at the concrete exponent `10⁻⁶`. -/
theorem exists_pruned_core_large.{v} :
    ∃ N : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) (S : Finset V),
      N ≤ Fintype.card V → (Fintype.card V : ℝ) ≤ 6 * S.card →
      (∀ x ∈ S, (Fintype.card V : ℝ) ^ (1 - pruneExponent) ≤ G.degree x) →
      ∃ A ⊆ S, (S.card : ℝ) ≤ 2 * A.card ∧ PrunedCoreBounds G A (Fintype.card V) pruneExponent := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ pruneExponent) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop pruneExponent_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp ht 24
  exact ⟨N, fun G S hn => exists_power_pruned G S pruneExponent_pos (hN _ hn)⟩

end EG184
