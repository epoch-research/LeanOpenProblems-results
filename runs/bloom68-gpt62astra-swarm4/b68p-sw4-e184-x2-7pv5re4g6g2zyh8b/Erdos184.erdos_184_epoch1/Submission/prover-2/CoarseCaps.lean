import Submission.AbsDefs

/-!
# Capped reservoirs between clusters

The reservoirs consist of unordered edges of the original graph. A maximum-cardinality
feasible subset gives the greedy maximality property. The test sets used to control
incidences with a sample are the (unweighted) degree levels of the reservoirs.
-/

open Finset

namespace Erdos184Aux

variable {V : Type*} [DecidableEq V]

/-- Number of edges of `F` incident to `v`. -/
def reservoirDegree (F : Finset (Sym2 V)) (v : V) : ℕ := (F.filter (v ∈ ·)).card

/-- Feasibility and the single-edge extension property of a capped edge reservoir. -/
structure IsCappedReservoir (cap r : ℕ) (E F : Finset (Sym2 V)) : Prop where
  subset : F ⊆ E
  card_le : F.card ≤ cap
  degree_le : ∀ v, reservoirDegree F v ≤ r
  covers : F.card < cap → ∀ e ∈ E, (∀ v ∈ e, reservoirDegree F v < r) → e ∈ F

/-- A capped reservoir exists for any finite collection of unordered edges. -/
theorem exists_cappedReservoir (cap r : ℕ) (E : Finset (Sym2 V)) :
    ∃ F, IsCappedReservoir cap r E F := by
  classical
  let S := E.powerset.filter (fun F ↦ F.card ≤ cap ∧ ∀ v, reservoirDegree F v ≤ r)
  have hS : S.Nonempty := ⟨∅, mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simp [reservoirDegree]⟩⟩
  obtain ⟨F, hF, hmax⟩ := S.exists_max_image card hS
  obtain ⟨hsub, hcap, hd⟩ := mem_filter.mp hF
  have hFE := mem_powerset.mp hsub
  refine ⟨F, ⟨hFE, hcap, hd, ?_⟩⟩
  intro hlt e he hends
  by_contra hn
  have hcard := card_insert_of_notMem hn
  have hdeg (v : V) : reservoirDegree (insert e F) v ≤ r := by
    by_cases hv : v ∈ e
    · have hn' : e ∉ F.filter (v ∈ ·) := fun h ↦ hn (mem_filter.mp h).1
      simpa only [reservoirDegree, filter_insert, if_pos hv, card_insert_of_notMem hn']
        using Nat.succ_le_of_lt (hends v hv)
    · simpa only [reservoirDegree, filter_insert, if_neg hv] using hd v
  have hi : insert e F ∈ S := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he hFE), by omega, hdeg⟩
  have := hmax _ hi
  omega

/-- The unordered cut does not depend on the order of its shores. -/
theorem cutEdgeFinset_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    cutEdgeFinset G S T = cutEdgeFinset G T S := by
  have incl (S T : Finset V) : cutEdgeFinset G S T ⊆ cutEdgeFinset G T S := by
    intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨(y, x), G.mk_mem_interedges_comm.mp hxy, Sym2.eq_swap⟩
  exact Subset.antisymm (incl S T) (incl T S)

/-- Count incidences with `A` in the two possible orders. -/
theorem sum_reservoirDegree (F : Finset (Sym2 V)) (A : Finset V) :
    ∑ v ∈ A, reservoirDegree F v = ∑ e ∈ F, (A.filter (· ∈ e)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v e ↦ v ∈ e)

variable [Fintype V]

/-- Each unordered pair has at most two distinct endpoints. -/
theorem sum_reservoirDegree_le (F : Finset (Sym2 V)) :
    ∑ v, reservoirDegree F v ≤ 2 * F.card := by
  rw [sum_reservoirDegree]
  calc
    _ ≤ ∑ _e ∈ F, 2 := by
      apply sum_le_sum
      intro e _
      have he : univ.filter (· ∈ e) = e.toFinset := by ext v; simp
      rw [he, Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- Vertices that cannot accommodate a further edge at degree cap `r`. -/
def reservoirSaturated (r : ℕ) (F : Finset (Sym2 V)) : Finset V :=
  univ.filter (fun v ↦ r ≤ reservoirDegree F v)

/-- The incidence budget for excluding all saturated vertices of one reservoir. -/
theorem reservoirSaturated_card_mul (r : ℕ) (F : Finset (Sym2 V)) :
    (reservoirSaturated r F).card * r ≤ 2 * F.card := calc
  _ = ∑ _v ∈ reservoirSaturated r F, r := by simp
  _ ≤ ∑ v ∈ reservoirSaturated r F, reservoirDegree F v :=
    sum_le_sum fun _ hv ↦ (mem_filter.mp hv).2
  _ ≤ ∑ v, reservoirDegree F v := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  _ ≤ _ := sum_reservoirDegree_le _

/-- Zero-based indexing: this is the set of vertices of degree at least `j + 1`. -/
def reservoirLevel (F : Finset (Sym2 V)) (j : ℕ) : Finset V :=
  univ.filter (fun v ↦ j < reservoirDegree F v)

/-- Unweighted tests: at most one vertex set per positive degree up to `r`. -/
def reservoirDeck (r : ℕ) (F : Finset (Sym2 V)) : Finset (Finset V) :=
  (range r).image (reservoirLevel F)

theorem card_reservoirDeck_le (r : ℕ) (F : Finset (Sym2 V)) : (reservoirDeck r F).card ≤ r :=
  card_image_le.trans_eq (card_range _)

/-- Layer-cake identity on an arbitrary test sample `A`. -/
theorem sum_reservoirLevels {r : ℕ} (F : Finset (Sym2 V))
    (hd : ∀ v, reservoirDegree F v ≤ r) (A : Finset V) :
    ∑ j ∈ range r, (A ∩ reservoirLevel F j).card = ∑ v ∈ A, reservoirDegree F v := by
  have hj (j : ℕ) : A ∩ reservoirLevel F j = A.filter (fun v ↦ j < reservoirDegree F v) := by
    ext v; simp [reservoirLevel]
  have hv (v : V) : (range r).filter (· < reservoirDegree F v) = range (reservoirDegree F v) := by
    ext j
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun h ↦ ⟨h.trans_le (hd v), h⟩⟩
  calc
    _ = ∑ j ∈ range r, (A.filter (fun v ↦ j < reservoirDegree F v)).card := by simp only [hj]
    _ = ∑ v ∈ A, ((range r).filter (· < reservoirDegree F v)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun j v ↦ j < reservoirDegree F v)
    _ = _ := by simp only [hv, card_range]

/-- Summing the `ThinOn` inequalities costs at most `q^10` sampled vertices per
level where the test is too small to give a relative bound. -/
theorem thinOn_reservoirDegree_bound {q r : ℕ} {A : Finset V} {F : Finset (Sym2 V)}
    (hd : ∀ v, reservoirDegree F v ≤ r) (hthin : ThinOn q A (reservoirDeck r F)) :
    8 * (∑ v ∈ A, reservoirDegree F v) ≤ 2 * F.card + 8 * (r * q ^ 10) := by
  have hlevel (j : ℕ) (hj : j ∈ range r) :
      8 * (A ∩ reservoirLevel F j).card ≤ (reservoirLevel F j).card + 8 * q ^ 10 := by
    have hsub : (A ∩ reservoirLevel F j).card ≤ (reservoirLevel F j).card :=
      card_le_card inter_subset_right
    rcases hthin _ (mem_image_of_mem _ hj) with h | h <;> omega
  have htotal := sum_reservoirLevels F hd univ
  simp only [univ_inter] at htotal
  calc
    _ = ∑ j ∈ range r, 8 * (A ∩ reservoirLevel F j).card := by
      rw [← mul_sum, sum_reservoirLevels F hd]
    _ ≤ ∑ j ∈ range r, ((reservoirLevel F j).card + 8 * q ^ 10) := sum_le_sum hlevel
    _ = (∑ v, reservoirDegree F v) + 8 * (r * q ^ 10) := by
      rw [sum_add_distrib, htotal]; simp [Nat.mul_left_comm]
    _ ≤ _ := Nat.add_le_add_right (sum_reservoirDegree_le F) _

/-- Edges meeting `A` are dominated by incidences with `A`. -/
theorem card_reservoir_meeting_le (F : Finset (Sym2 V)) (A : Finset V) :
    (F \ (Aᶜ).sym2).card ≤ ∑ v ∈ A, reservoirDegree F v := by
  rw [sum_reservoirDegree]
  calc
    _ = ∑ _e ∈ F \ (Aᶜ).sym2, 1 := by simp
    _ ≤ ∑ e ∈ F \ (Aᶜ).sym2, (A.filter (· ∈ e)).card := by
      apply sum_le_sum
      intro e he
      have hn := (mem_sdiff.mp he).2
      simp only [mem_sym2_iff, mem_compl, not_forall, not_not] at hn
      obtain ⟨v, hve, hv⟩ := hn
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hve⟩⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ ↦ Nat.zero_le _)

/-- On a rich reservoir the additive level errors fit in the unused incidence budget. -/
theorem rich_reservoirDegree_bound {q : ℕ} (hq : 2 ≤ q) {A : Finset V} {F : Finset (Sym2 V)}
    (hd : ∀ v, reservoirDegree F v ≤ q ^ 40) (hr : q ^ 80 ≤ F.card)
    (hthin : ThinOn q A (reservoirDeck (q ^ 40) F)) :
    2 * (∑ v ∈ A, reservoirDegree F v) ≤ F.card := by
  have hconst : 4 ≤ q ^ 30 := (by decide : 4 ≤ 2 ^ 30).trans (Nat.pow_le_pow_left hq 30)
  have hroom : 4 * (q ^ 40 * q ^ 10) ≤ F.card := calc
    _ ≤ q ^ 30 * (q ^ 40 * q ^ 10) := Nat.mul_le_mul_right _ hconst
    _ = q ^ 80 := by rw [← pow_add, ← pow_add]
    _ ≤ _ := hr
  have hweight := thinOn_reservoirDegree_bound hd hthin
  omega

/-- At most half the edges of a rich reservoir meet the sample. Thus at least half
have both ends outside and at most half have both ends inside. The multiplied
inequalities avoid any rounding loss at odd cardinalities. -/
theorem rich_reservoir_bounds {q : ℕ} (hq : 2 ≤ q) {A : Finset V} {F : Finset (Sym2 V)}
    (hd : ∀ v, reservoirDegree F v ≤ q ^ 40) (hr : q ^ 80 ≤ F.card)
    (hthin : ThinOn q A (reservoirDeck (q ^ 40) F)) :
    F.card ≤ 2 * (F ∩ (Aᶜ).sym2).card ∧ 2 * (F ∩ A.sym2).card ≤ F.card := by
  have hweight := rich_reservoirDegree_bound hq hd hr hthin
  have hmeet := card_reservoir_meeting_le F A
  have hpart := card_sdiff_add_card_inter F (Aᶜ).sym2
  have hsub : F ∩ A.sym2 ⊆ F \ (Aᶜ).sym2 := by
    intro e he
    obtain ⟨heF, heA⟩ := mem_inter.mp he
    refine mem_sdiff.mpr ⟨heF, fun h ↦ ?_⟩
    exact mem_compl.mp (mem_sym2_iff.mp h _ (Sym2.out_fst_mem e))
      (mem_sym2_iff.mp heA _ (Sym2.out_fst_mem e))
  have := card_le_card hsub
  omega

variable {t : ℕ}

/-- Vertices saturated in at least one reservoir. -/
def coarseBad (q : ℕ) (F : Fin t → Fin t → Finset (Sym2 V)) : Finset V :=
  univ.biUnion (fun p : Fin t × Fin t ↦ reservoirSaturated (q ^ 40) (F p.1 p.2))

/-- The common level deck for the reservoir family, fixed before sampling `A`. -/
def coarseDeck (q : ℕ) (F : Fin t → Fin t → Finset (Sym2 V)) : Finset (Finset V) :=
  univ.biUnion (fun p : Fin t × Fin t ↦ reservoirDeck (q ^ 40) (F p.1 p.2))

theorem coarseDeck_card_le (q : ℕ) (F : Fin t → Fin t → Finset (Sym2 V)) :
    (coarseDeck q F).card ≤ t ^ 2 * q ^ 40 := by
  simpa only [coarseDeck, card_univ, Fintype.card_prod, Fintype.card_fin, pow_two] using
    card_biUnion_le_card_mul univ (fun p : Fin t × Fin t ↦ reservoirDeck (q ^ 40) (F p.1 p.2))
      (q ^ 40) (fun _ _ ↦ card_reservoirDeck_le ..)

private theorem pair_count_bound {q : ℕ} (ht : t ≤ q ^ 4) : t ^ 2 ≤ q ^ 8 := by
  rw [pow_two]
  exact (Nat.mul_le_mul ht ht).trans_eq (pow_add q 4 4).symm

/-- A stronger form of both `|B| ≤ m/q` and `100|B| ≤ m`. -/
theorem coarseBad_card_mul_le {q m : ℕ} (hq : 2 ≤ q) (ht : t ≤ q ^ 4)
    (F : Fin t → Fin t → Finset (Sym2 V)) (hc : ∀ i j, (F i j).card ≤ 10 * m) :
    (coarseBad q F).card * q ^ 27 ≤ m := by
  let S (p : Fin t × Fin t) := reservoirSaturated (q ^ 40) (F p.1 p.2)
  have hsize : (coarseBad q F).card * q ^ 40 ≤ t ^ 2 * (20 * m) := calc
    _ ≤ (∑ p, (S p).card) * q ^ 40 := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ p, (S p).card * q ^ 40 := sum_mul ..
    _ ≤ ∑ _p : Fin t × Fin t, 20 * m := by
      apply sum_le_sum
      intro p _
      exact (reservoirSaturated_card_mul _ _).trans (by have := hc p.1 p.2; omega)
    _ = _ := by simp [pow_two]
  have hc20 : 20 ≤ q ^ 5 := (by decide : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hq 5)
  have hprod : (coarseBad q F).card * q ^ 27 * q ^ 13 ≤ m * q ^ 13 := calc
    _ = (coarseBad q F).card * q ^ 40 := by rw [Nat.mul_assoc, ← pow_add]
    _ ≤ t ^ 2 * (20 * m) := hsize
    _ = t ^ 2 * 20 * m := (Nat.mul_assoc ..).symm
    _ ≤ (q ^ 8 * q ^ 5) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul (pair_count_bound ht) hc20)
    _ = _ := by rw [← pow_add, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hprod (pow_pos (by omega) _)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All original `A`–`A` edges across small, distinct cluster pairs; the union
is a finset of unordered edges, so repeated orientations do not double its size. -/
def coarseSmallEdges (q : ℕ) (C : Fin t → Finset V) (F : Fin t → Fin t → Finset (Sym2 V))
    (A : Finset V) : Finset (Sym2 V) :=
  (univ.filter (fun p : Fin t × Fin t ↦ p.1 ≠ p.2 ∧ (F p.1 p.2).card < q ^ 80)).biUnion
    (fun p ↦ cutEdgeFinset G (C p.1) (C p.2) ∩ A.sym2)

omit [Fintype V] in
private theorem coarseSmallEdges_bound {q m : ℕ} (C : Fin t → Finset V)
    (F : Fin t → Fin t → Finset (Sym2 V)) (A : Finset V) (hroom : q ^ 80 ≤ 10 * m)
    (hcover : ∀ {i j}, i ≠ j → (F i j).card < 10 * m →
      cutEdgeFinset G (C i) (C j) ∩ A.sym2 ⊆ F i j) :
    (coarseSmallEdges G q C F A).card ≤ t ^ 2 * q ^ 80 := by
  let P := univ.filter (fun p : Fin t × Fin t ↦ p.1 ≠ p.2 ∧ (F p.1 p.2).card < q ^ 80)
  have hP : P.card ≤ t ^ 2 := (card_filter_le ..).trans_eq (by simp [pow_two])
  calc
    _ ≤ P.card * q ^ 80 := by
      apply card_biUnion_le_card_mul
      intro p hp
      obtain ⟨hne, hlt⟩ := (mem_filter.mp hp).2
      exact (card_le_card (hcover hne (hlt.trans_le hroom))).trans hlt.le
    _ ≤ _ := Nat.mul_le_mul_right _ hP

/-- Public interface for the simultaneously chosen reservoirs, exclusions and tests. -/
structure CoarseCaps (q m : ℕ) (C : Fin t → Finset V) (F : Fin t → Fin t → Finset (Sym2 V))
    (B : Finset V) (L : Finset (Finset V)) : Prop where
  symm : ∀ i j, F i j = F j i
  diag : ∀ i, F i i = ∅
  sub_cut : ∀ i j, F i j ⊆ cutEdgeFinset G (C i) (C j)
  card_le : ∀ i j, (F i j).card ≤ 10 * m
  degree_le : ∀ i j v, reservoirDegree (F i j) v ≤ q ^ 40
  saturated : ∀ i j, reservoirSaturated (q ^ 40) (F i j) ⊆ B
  bad_le : B.card ≤ m / q
  bad_fraction : 100 * B.card ≤ m
  levels : ∀ i j, reservoirDeck (q ^ 40) (F i j) ⊆ L
  deck_le : L.card ≤ q ^ 1000
  covers : ∀ {A}, Disjoint A B → ∀ {i j}, i ≠ j → (F i j).card < 10 * m →
    cutEdgeFinset G (C i) (C j) ∩ A.sym2 ⊆ F i j
  rich : ∀ {A}, ThinOn q A L → ∀ i j, q ^ 80 ≤ (F i j).card →
    (F i j).card ≤ 2 * (F i j ∩ (Aᶜ).sym2).card ∧ 2 * (F i j ∩ A.sym2).card ≤ (F i j).card
  small : ∀ {A}, Disjoint A B → (coarseSmallEdges G q C F A).card ≤ t ^ 2 * q ^ 80
  small_budget : t ^ 2 * q ^ 80 ≤ m

/-- Choose a symmetric family of actual intercluster edge reservoirs, a single small
exclusion set `B` and a single polynomial deck `L`. In fact `q ≥ 2` suffices, and neither
disjointness of the clusters nor the upper bound `m ≤ q^101` is needed here. -/
theorem exists_coarseCaps_with_levels {q m : ℕ} (hq : 2 ≤ q) (hm : q ^ 100 ≤ m) (ht : t ≤ q ^ 4)
    (C : Fin t → Finset V) : ∃ F, CoarseCaps G q m C F (coarseBad q F) (coarseDeck q F) := by
  let R (E : Finset (Sym2 V)) := (exists_cappedReservoir (10 * m) (q ^ 40) E).choose
  let E (i j : Fin t) := if i = j then ∅ else cutEdgeFinset G (C i) (C j)
  let F (i j : Fin t) := R (E i j)
  have hF (i j : Fin t) : IsCappedReservoir (10 * m) (q ^ 40) (E i j) (F i j) :=
    (exists_cappedReservoir ..).choose_spec
  let B := coarseBad q F
  let L := coarseDeck q F
  have hdiag (i : Fin t) : F i i = ∅ := by simpa [E] using (hF i i).subset
  have hsat (i j : Fin t) : reservoirSaturated (q ^ 40) (F i j) ⊆ B := fun _ hv ↦
    mem_biUnion.mpr ⟨(i, j), mem_univ _, hv⟩
  have hlev (i j : Fin t) : reservoirDeck (q ^ 40) (F i j) ⊆ L := fun _ hT ↦
    mem_biUnion.mpr ⟨(i, j), mem_univ _, hT⟩
  have hcov {A : Finset V} (hAB : Disjoint A B) {i j : Fin t} (hne : i ≠ j)
      (hc : (F i j).card < 10 * m) : cutEdgeFinset G (C i) (C j) ∩ A.sym2 ⊆ F i j := by
    intro e he
    obtain ⟨heE, heA⟩ := mem_inter.mp he
    apply (hF i j).covers hc e (by simpa only [E, if_neg hne] using heE)
    intro v hv
    by_contra! hs
    exact disjoint_left.mp hAB (mem_sym2_iff.mp heA v hv)
      (hsat i j (mem_filter.mpr ⟨mem_univ _, hs⟩))
  have hpos : 0 < q := by omega
  have hb : B.card * q ^ 27 ≤ m := coarseBad_card_mul_le hq ht F fun i j ↦ (hF i j).card_le
  refine ⟨F, {
    symm := ?_, diag := hdiag, sub_cut := ?_, card_le := fun i j ↦ (hF i j).card_le,
    degree_le := fun i j ↦ (hF i j).degree_le, saturated := hsat, bad_le := ?_, bad_fraction := ?_,
    levels := hlev, deck_le := ?_, covers := hcov, rich := ?_, small := ?_, small_budget := ?_ }⟩
  · intro i j
    apply congrArg R
    by_cases hij : i = j
    · subst j; rfl
    · simpa only [E, if_neg hij, if_neg (Ne.symm hij)] using cutEdgeFinset_comm G (C i) (C j)
  · intro i j
    by_cases hij : i = j
    · subst j; rw [hdiag]; exact empty_subset _
    · simpa only [E, if_neg hij] using (hF i j).subset
  · have hq27 := Nat.pow_le_pow_right hpos (by decide : 1 ≤ 27)
    rw [pow_one] at hq27
    exact (Nat.le_div_iff_mul_le hpos).mpr ((Nat.mul_le_mul_left _ hq27).trans hb)
  · have h100 : 100 ≤ q ^ 27 := (by decide : 100 ≤ 2 ^ 27).trans (Nat.pow_le_pow_left hq 27)
    rw [Nat.mul_comm 100]
    exact (Nat.mul_le_mul_left _ h100).trans hb
  · calc
      L.card ≤ t ^ 2 * q ^ 40 := coarseDeck_card_le q F
      _ ≤ q ^ 8 * q ^ 40 := Nat.mul_le_mul_right _ (pair_count_bound ht)
      _ = q ^ 48 := (pow_add q 8 40).symm
      _ ≤ _ := Nat.pow_le_pow_right hpos (by decide)
  · intro A hthin i j hr
    exact rich_reservoir_bounds hq (hF i j).degree_le hr fun T hT ↦ hthin T (hlev i j hT)
  · intro A hAB
    have h80 := (Nat.pow_le_pow_right hpos (by decide : 80 ≤ 100)).trans hm
    exact coarseSmallEdges_bound G C F A (m := m) (by omega) (hcov hAB)
  · calc
      t ^ 2 * q ^ 80 ≤ q ^ 8 * q ^ 80 := Nat.mul_le_mul_right _ (pair_count_bound ht)
      _ = q ^ 88 := (pow_add q 8 80).symm
      _ ≤ q ^ 100 := Nat.pow_le_pow_right hpos (by decide)
      _ ≤ m := hm

/-- Existential form of `exists_coarseCaps_with_levels` for use when only the
`CoarseCaps` interface is needed. -/
theorem exists_coarseCaps {q m : ℕ} (hq : 2 ≤ q) (hm : q ^ 100 ≤ m) (ht : t ≤ q ^ 4)
    (C : Fin t → Finset V) : ∃ F B L, CoarseCaps G q m C F B L := by
  obtain ⟨F, hF⟩ := exists_coarseCaps_with_levels G hq hm ht C
  exact ⟨F, _, _, hF⟩

end Erdos184Aux
