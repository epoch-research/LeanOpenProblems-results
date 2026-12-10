import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite rank bins on a boundary arc

Sort the distinct actual heights, and put a cut just before each index `k, 2*k, …`
that still indexes a height (zero-based indexing). Each such gap admits a cut
outside any prescribed finite forbidden set. The rank at index `j` is then `j / k`.
The construction only needs a densely ordered linear order, in particular `ℝ`.

`exists_scalar_bins` gives the sorted formula. `exists_arc_bins` pulls the bounds
back along an injective coordinate on the finite dataset. `sum_cells_le` counts
one base cell per coarse component plus the cuts, charged to disjoint data.
-/

namespace Erdos104.ArcBins

open Finset

variable {H α ι : Type*} [LinearOrder H]

/-- The label of a height: the number of cuts strictly to its left. -/
def rank (C : Finset H) (x : H) : ℕ := (C.filter (· < x)).card

theorem rank_le (C : Finset H) (x : H) : rank C x ≤ C.card :=
  card_filter_le _ _

/-- For ordered heights, the ranks agree exactly when no cut lies in `[x, y)`.
For heights disjoint from the cuts this is just the open gap test. -/
theorem rank_eq_iff (C : Finset H) {x y : H} (hxy : x ≤ y) :
    rank C x = rank C y ↔ ∀ c ∈ C, c ∉ Set.Ico x y := by
  have hsub : C.filter (· < x) ⊆ C.filter (· < y) := by
    intro c hc
    obtain ⟨hc, hcx⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc, hcx.trans_le hxy⟩
  constructor
  · intro he c hc hbetween
    have h := eq_of_subset_of_card_le hsub he.ge
    have hmem : c ∈ C.filter (· < y) := mem_filter.mpr ⟨hc, hbetween.2⟩
    have hmem' : c ∈ C.filter (· < x) := h.symm ▸ hmem
    have hlt : c < x := (mem_filter.mp hmem').2
    exact hbetween.1.not_gt hlt
  · intro hn
    apply congrArg Finset.card
    apply Finset.Subset.antisymm hsub
    intro c hc
    obtain ⟨hc, hcy⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc, lt_of_not_ge fun hxc => hn c hc ⟨hxc, hcy⟩⟩

/-- This bound counts only occupied labels; it needs no regularity or injectivity. -/
theorem card_labels_le (A : Finset α) (h : α → H) (C : Finset H) :
    (A.image (fun a => rank C (h a))).card ≤ C.card + 1 := by
  calc
    _ ≤ (range (C.card + 1)).card := by
      apply card_le_card
      intro r hr
      obtain ⟨a, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.lt_succ_of_le (rank_le C (h a)))
    _ = _ := card_range _

/-- `c` is strictly between two *consecutive actual* heights of `T`:
there is no element of `T` strictly between the witnesses `l` and `u`. -/
def InGap (T : Finset H) (c : H) : Prop :=
  ∃ l ∈ T, ∃ u ∈ T, l < c ∧ c < u ∧ ∀ x ∈ T, x ≤ l ∨ u ≤ x

theorem InGap.notMem {T : Finset H} {c : H} (hc : InGap T c) : c ∉ T := by
  obtain ⟨l, _, u, _, hl, hu, h⟩ := hc
  intro hmem
  exact (h c hmem).elim hl.not_ge hu.not_ge

/-- Properties of cuts on the actual finite dataset `A` with coordinate `h`.
There is no hypothesis on points outside `A`. -/
structure IsBinning (A : Finset α) (h : α → H) (B : Finset H) (k : ℕ) (C : Finset H) : Prop where
  avoid : Disjoint C B
  gap : ∀ c ∈ C, InGap (A.image h) c
  budget : k * C.card ≤ A.card
  fiber_le : ∀ r : ℕ, (A.filter (fun a => rank C (h a) = r)).card ≤ k

theorem IsBinning.disjoint_heights {A : Finset α} {h : α → H} {B C : Finset H} {k : ℕ}
    (P : IsBinning A h B k C) : Disjoint C (A.image h) :=
  disjoint_left.mpr fun _ hc => (P.gap _ hc).notMem

theorem IsBinning.card_le_div {A : Finset α} {h : α → H} {B C : Finset H} {k : ℕ}
    (P : IsBinning A h B k C) (hk : 0 < k) : C.card ≤ A.card / k :=
  (Nat.le_div_iff_mul_le hk).mpr (Nat.mul_comm k C.card ▸ P.budget)

/-- Choose one allowed cut just before the height with positive sorted index `b`. -/
private theorem cut_before [DenselyOrdered H] (T B : Finset H) (b : Fin T.card) (hb : 0 < b.val) :
    ∃ c, c ∉ B ∧ InGap T c ∧
      ∀ j : Fin T.card, c < T.orderEmbOfFin rfl j ↔ b ≤ j := by
  let e := T.orderEmbOfFin rfl
  let p : Fin T.card := ⟨b.val - 1, (Nat.sub_le ..).trans_lt b.isLt⟩
  have hpb : p < b := Nat.sub_lt hb Nat.one_pos
  obtain ⟨c, ⟨hpc, hcb⟩, hc⟩ :=
    (Set.Ioo_infinite (e.strictMono hpb)).exists_notMem_finset B
  have side (j : Fin T.card) : j ≤ p ∨ b ≤ j := by
    change j.val ≤ b.val - 1 ∨ b.val ≤ j.val
    omega
  refine ⟨c, hc, ⟨e p, T.orderEmbOfFin_mem rfl p, e b, T.orderEmbOfFin_mem rfl b,
    hpc, hcb, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ : x ∈ Set.range e := by simpa only [e, range_orderEmbOfFin, mem_coe] using hx
    exact (side j).imp (fun h => e.monotone h) (fun h => e.monotone h)
  · intro j
    constructor
    · intro hj
      rcases side j with hp | hb'
      · exact ((e.monotone hp).not_gt (hpc.trans hj)).elim
      · exact hb'
    · exact fun hj => hcb.trans_le (e.monotone hj)

/-- A fixed quotient restricts the indices to a half-open interval of length `k`. -/
private theorem div_fiber_le (m k r : ℕ) (hk : 0 < k) :
    ((univ : Finset (Fin m)).filter (fun j => j.val / k = r)).card ≤ k := by
  calc
    _ ≤ (Finset.Ico (r * k) (r * k + k)).card := by
      apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
      intro j hj
      have he : j.val / k = r := (mem_filter.mp hj).2
      obtain ⟨hlo, hhi⟩ := (Nat.div_eq_iff hk).mp he
      exact mem_Ico.mpr ⟨hlo, by omega⟩
    _ = k := by simp

/-- Scalar primitive, including the exact cut count and the sorted rank formula.
There is no terminal cut, even when `k` divides the number of heights. -/
theorem exists_scalar_bins [DenselyOrdered H] (T B : Finset H) {k : ℕ} (hk : 0 < k) :
    ∃ C : Finset H, IsBinning T id B k C ∧ C.card = (T.card - 1) / k ∧
      ∀ j : Fin T.card, rank C (T.orderEmbOfFin rfl j) = j.val / k := by
  classical
  let e := T.orderEmbOfFin rfl
  let n := (T.card - 1) / k
  have hb_lt (i : Fin n) : (i.val + 1) * k < T.card := by
    have hle : (i.val + 1) * k ≤ T.card - 1 := (Nat.le_div_iff_mul_le hk).mp i.isLt
    have hpos : 0 < (i.val + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
    have ht : 0 < T.card := hpos.trans_le (hle.trans (Nat.sub_le ..))
    exact hle.trans_lt (Nat.sub_lt ht Nat.one_pos)
  let b (i : Fin n) : Fin T.card := ⟨(i.val + 1) * k, hb_lt i⟩
  have hb (i : Fin n) : 0 < (b i).val := Nat.mul_pos (Nat.succ_pos i.val) hk
  have hbm : StrictMono b := fun _ _ hij => Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hij) hk
  choose g gB gGap gOrder using fun i => cut_before T B (b i) (hb i)
  -- The actual height at `b i` separates the cut `g i` from every later cut.
  have hgm : StrictMono g := by
    intro i j hij
    exact ((gOrder i (b i)).mpr le_rfl).trans_le
      (le_of_not_gt fun hj => (hbm hij).not_ge ((gOrder j (b i)).mp hj))
  let C := univ.image g
  have hcard : C.card = n := by simp [C, card_image_of_injective _ hgm.injective]
  have hrel (i : Fin n) (j : Fin T.card) : g i < e j ↔ i.val < j.val / k :=
    (gOrder i j).trans (Nat.le_div_iff_mul_le hk).symm
  have hrank (j : Fin T.card) : rank C (e j) = j.val / k := by
    change ((univ.image g).filter (· < e j)).card = _
    rw [filter_image, card_image_of_injective _ hgm.injective]
    simp_rw [hrel]
    have hj : j.val / k ≤ n := Nat.div_le_div_right (by have := j.isLt; omega)
    exact Fin.card_filter_val_lt.trans (min_eq_right hj)
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩, hcard, hrank⟩
  · apply disjoint_left.mpr
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact gB i
  · intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    simpa only [image_id] using gGap i
  · rw [hcard, Nat.mul_comm]
    exact (Nat.div_mul_le_self (T.card - 1) k).trans (Nat.sub_le ..)
  · intro r
    calc
      _ = ((univ.image e).filter (fun x => rank C x = r)).card := by
        rw [show univ.image e = T from T.image_orderEmbOfFin_univ rfl]; rfl
      _ = (univ.filter (fun j : Fin T.card => j.val / k = r)).card := by
        rw [filter_image, card_image_of_injective _ e.injective]
        simp_rw [hrank]
      _ ≤ k := div_fiber_le _ _ _ hk

/-- Pull back a scalar binning. Injectivity on `A` suffices for both the budget
and the fiber cap: no point is lost when taking its height. -/
theorem IsBinning.pullback {A : Finset α} {h : α → H} {B C : Finset H} {k : ℕ}
    (P : IsBinning (A.image h) id B k C) (hinj : Set.InjOn h A) : IsBinning A h B k C := by
  refine ⟨P.avoid, ?_, ?_, ?_⟩
  · simpa only [image_id] using P.gap
  · simpa only [card_image_of_injOn hinj] using P.budget
  · intro r
    have hf : Set.InjOn h (A.filter (fun a => rank C (h a) = r)) :=
      hinj.mono (filter_subset _ _)
    simpa only [id_eq, filter_image, card_image_of_injOn hf] using P.fiber_le r

/-- Binning the actual points on one arc in an injective coordinate. -/
theorem exists_arc_bins [DenselyOrdered H] (A : Finset α) (h : α → H)
    (hinj : Set.InjOn h A) (B : Finset H) {k : ℕ} (hk : 0 < k) :
    ∃ C : Finset H, IsBinning A h B k C := by
  obtain ⟨C, P, _, _⟩ := exists_scalar_bins (A.image h) B hk
  exact ⟨C, P.pullback hinj⟩

/-- Every cut is attained on any preconnected carrier containing the data,
provided the coordinate is continuous there. No endpoint closure is needed. -/
theorem IsBinning.cuts_attained [TopologicalSpace α] [TopologicalSpace H] [OrderClosedTopology H]
    {A : Finset α} {h : α → H} {B C : Finset H} {k : ℕ} (P : IsBinning A h B k C)
    {S : Set α} (hAS : (A : Set α) ⊆ S) (hS : IsPreconnected S) (hh : ContinuousOn h S) :
    (C : Set H) ⊆ h '' S := by
  intro c hc
  obtain ⟨l, hl, u, hu, hlc, hcu, _⟩ := P.gap c hc
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
  exact hS.intermediate_value (hAS ha) (hAS hb) hh ⟨hlc.le, hcu.le⟩

section Components

variable [DecidableEq α] {I : Finset ι} {A : ι → Finset α} {h : ι → α → H}
  {B C : ι → Finset H} {k : ℕ}

/-- Cut charges sum without multiplicity on pairwise disjoint coarse components. -/
theorem sum_cut_budget (hdis : (I : Set ι).PairwiseDisjoint A)
    (P : ∀ i ∈ I, IsBinning (A i) (h i) (B i) k (C i)) :
    k * (∑ i ∈ I, (C i).card) ≤ (I.biUnion A).card := by
  rw [mul_sum, card_biUnion hdis]
  exact sum_le_sum fun i hi => (P i hi).budget

/-- Total number of possible rank cells, allowing one base cell per coarse component. -/
theorem sum_cells_le (hk : 0 < k) (hdis : (I : Set ι).PairwiseDisjoint A)
    (P : ∀ i ∈ I, IsBinning (A i) (h i) (B i) k (C i)) :
    (∑ i ∈ I, ((C i).card + 1)) ≤ I.card + (I.biUnion A).card / k := by
  calc
    _ = I.card + ∑ i ∈ I, (C i).card := by simp [sum_add_distrib, Nat.add_comm]
    _ ≤ _ := Nat.add_le_add_left ((Nat.le_div_iff_mul_le hk).mpr (by
      rw [Nat.mul_comm]; exact sum_cut_budget hdis P)) _

/-- The same bound for occupied cells, with labels counted separately on each component. -/
theorem sum_labels_le (hk : 0 < k) (hdis : (I : Set ι).PairwiseDisjoint A)
    (P : ∀ i ∈ I, IsBinning (A i) (h i) (B i) k (C i)) :
    (∑ i ∈ I, ((A i).image (fun a => rank (C i) (h i a))).card) ≤
      I.card + (I.biUnion A).card / k :=
  (sum_le_sum fun i _ => card_labels_le (A i) (h i) (C i)).trans (sum_cells_le hk hdis P)

end Components

end Erdos104.ArcBins
