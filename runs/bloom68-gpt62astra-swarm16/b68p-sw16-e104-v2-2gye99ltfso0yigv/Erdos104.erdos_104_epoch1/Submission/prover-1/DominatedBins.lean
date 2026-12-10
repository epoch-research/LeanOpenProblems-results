import Mathlib

/-!
# Dyadic thinning for bounded odometers

A mark carries a finite set of `(site, time)` slots. Loads count distinct marks,
not incidences. We sweep the actual dyadic intervals from large to small. Each
positive low bin is paid for only once: its whole area disappears from the
occupied cover, and refining the remaining cover cannot increase its area.

We use an intermediate cut of this *single* sweep, not necessarily its final
survivors. A plateau lemma for the cuts controls the union of the bad marks over
all sites and all levels of each standard window. No independence, stationarity,
or per-site injectivity of the odometers is needed.

* `exists_thinning` gives the stopping property on the supplied ultrafilter,
  with pointwise loss at most `c * (C+1) * N²` and eventual bad mass at most `η * N²`.
* `exists_thinning_with_exception` bounds all the standard windows using the same
  exceptional marks at each index.
* `exists_thinning_subsequence` is the ordinary subsequence version.
-/

noncomputable section

namespace Erdos104.DominatedBins

open Finset Filter
open scoped Classical

variable {A V : Type*}

/-- The label of a slot at level `j`: a site and a dyadic quotient. -/
def tag (j : ℕ) (p : V × ℕ) : V × ℕ := (p.1, p.2 / 2^j)

/-- The actual slots in the half-open bin `[d * 2^j, (d+1) * 2^j)` at its site. -/
def cell (j : ℕ) (b : V × ℕ) : Finset (V × ℕ) :=
  {b.1} ×ˢ Ico (b.2 * 2^j) ((b.2 + 1) * 2^j)

lemma mem_cell {p b : V × ℕ} {j : ℕ} : p ∈ cell j b ↔ tag j p = b := by
  obtain ⟨v,t⟩ := p
  obtain ⟨w,d⟩ := b
  simp only [cell, mem_product, mem_singleton, mem_Ico, tag, Prod.mk.injEq, Nat.add_mul,
    Nat.one_mul, Nat.div_eq_iff (show 0 < 2^j by positivity)]
  have : 0 < 2^j := Nat.two_pow_pos j
  constructor <;> rintro ⟨hvw, hlo, hhi⟩ <;> exact ⟨hvw, hlo, by omega⟩

@[simp] lemma card_cell (j : ℕ) (b : V × ℕ) : (cell j b).card = 2^j := by
  simp [cell, Nat.add_mul]

variable (slot : A → Finset (V × ℕ))

/-- Labels of bins touched by this mark; one mark may touch many bins. -/
def labels (j : ℕ) (a : A) := (slot a).image (tag j)

/-- The subfamily touching a given bin. -/
def hits (H : Finset A) (j : ℕ) (b : V × ℕ) := H.filter fun a => b ∈ labels slot j a

/-- Membership expressed using the half-open interval, including its left endpoint. -/
lemma mem_hits {H : Finset A} {a : A} {j : ℕ} {b : V × ℕ} :
    a ∈ hits slot H j b ↔ a ∈ H ∧ ∃ p ∈ slot a, p ∈ cell j b := by
  simp [hits, labels, mem_cell]

/-- Distinct retained marks touching at least one low bin at a level in `[lo,hi]`.
The test is in `H` itself, not in an earlier family. -/
def badMarks (H : Finset A) (c : ℝ) (lo hi : ℕ) :=
  H.filter fun a => ∃ j ∈ Icc lo hi, ∃ b ∈ labels slot j a,
    ((hits slot H j b).card : ℝ) < c * 2^j

lemma badMarks_mono_hi (H : Finset A) (c : ℝ) (lo : ℕ) {J J' : ℕ} (h : J ≤ J') :
    badMarks slot H c lo J ⊆ badMarks slot H c lo J' := by
  intro a ha
  obtain ⟨ha,j,hj,b,hb,hlo⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, j, Icc_subset_Icc le_rfl h hj, b, hb, hlo⟩

private def occupied (H : Finset A) (j : ℕ) := H.biUnion (labels slot j)

private def cover (H : Finset A) (j : ℕ) := (occupied slot H j).biUnion (cell j)

private lemma card_cover (H : Finset A) (j : ℕ) :
    (cover slot H j).card = (occupied slot H j).card * 2^j := by
  unfold cover
  rw [card_biUnion]
  · simp
  · intro b _ b' _ hne
    exact disjoint_left.mpr fun _ hp hp' => hne ((mem_cell.mp hp).symm.trans (mem_cell.mp hp'))

private lemma mem_cover {H : Finset A} {j : ℕ} {p : V × ℕ} :
    p ∈ cover slot H j ↔ ∃ a ∈ H, ∃ q ∈ slot a, tag j q = tag j p := by
  simp [cover, occupied, labels, mem_cell]

private lemma refine_cover (H : Finset A) (j : ℕ) : cover slot H j ⊆ cover slot H (j+1) := by
  intro p hp
  obtain ⟨a, ha, q, hq, he⟩ := (mem_cover slot).mp hp
  refine (mem_cover slot).mpr ⟨a, ha, q, hq, ?_⟩
  simpa only [tag, pow_succ, Nat.div_div_eq_div_mul] using
    congrArg (fun b : V × ℕ => (b.1, b.2 / 2)) he

private lemma cover_bound {H : Finset A} {S : Finset V} {C n j : ℕ}
    (hslot : ∀ a ∈ H, ∀ p ∈ slot a, p.1 ∈ S ∧ p.2 ≤ C*n) (hj : 2^j ≤ n) :
    (cover slot H j).card ≤ S.card * ((C+1)*n) := by
  rw [← card_range ((C+1)*n), ← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨a, ha, q, hq, he⟩ := (mem_cover slot).mp hp
  obtain ⟨hv, ht⟩ := hslot a ha q hq
  have hp' := mem_product.mp ((mem_cell).mpr (show tag j p = tag j q from he.symm))
  have hd := (mem_Ico.mp hp'.2).2
  change p.2 < (q.2 / 2^j + 1) * 2^j at hd
  rw [Nat.add_mul, Nat.one_mul] at hd
  have hv' := congrArg Prod.fst he
  change q.1 = p.1 at hv'
  exact mem_product.mpr ⟨hv' ▸ hv, mem_range.mpr (by
    rw [Nat.add_mul, Nat.one_mul]
    exact hd.trans_le (Nat.add_le_add ((Nat.div_mul_le_self ..).trans ht) hj))⟩

private def offenders (H : Finset A) (c : ℝ) (j : ℕ) :=
  (occupied slot H j).filter fun b => ((hits slot H j b).card : ℝ) < c * 2^j

private def victims (H : Finset A) (c : ℝ) (j : ℕ) :=
  (offenders slot H c j).biUnion (hits slot H j)

private def prune (H : Finset A) (c : ℝ) (j : ℕ) := H \ victims slot H c j

private lemma prune_sub (H : Finset A) (c : ℝ) (j : ℕ) : prune slot H c j ⊆ H :=
  sdiff_subset

private lemma survivors {H : Finset A} {a : A} {b : V × ℕ} {c : ℝ} {j : ℕ}
    (ha : a ∈ prune slot H c j) (hb : b ∈ labels slot j a) :
    c * 2^j ≤ ((hits slot H j b).card : ℝ) := by
  apply le_of_not_gt
  intro hlo
  obtain ⟨hin,hout⟩ := mem_sdiff.mp ha
  exact hout (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_biUnion.mpr ⟨a, hin, hb⟩, hlo⟩,
    mem_filter.mpr ⟨hin, hb⟩⟩)

/-- Charge each deleted mark to a positive low bin. The loss of occupied area
at this very level pays for all of these bins, even if marks have many roles. -/
private lemma prune_charge (H : Finset A) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    (H.card : ℝ) - (prune slot H c j).card + c * (cover slot (prune slot H c j) j).card ≤
      c * (cover slot H j).card := by
  let O := offenders slot H c j
  let D := victims slot H c j
  let K := prune slot H c j
  have hD : D ⊆ H := by
    intro a ha
    obtain ⟨b, _, hb⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hb).1
  have hcost : (D.card : ℝ) ≤ O.card * (c * 2^j) := calc
    _ ≤ ((∑ b ∈ O, (hits slot H j b).card : ℕ) : ℝ) := by
      exact_mod_cast (card_biUnion_le : D.card ≤ _)
    _ = ∑ b ∈ O, ((hits slot H j b).card : ℝ) := by simp
    _ ≤ ∑ _b ∈ O, c * 2^j := sum_le_sum fun _ hb => (mem_filter.mp hb).2.le
    _ = _ := by simp
  have hok : occupied slot K j ⊆ occupied slot H j \ O := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := mem_biUnion.mp hb
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a, prune_sub slot H c j ha, hab⟩,
      fun h => (survivors slot ha hab).not_gt (mem_filter.mp h).2⟩
  have hsum : (occupied slot K j).card + O.card ≤ (occupied slot H j).card := by
    have h := card_le_card hok
    have : (occupied slot H j \ O).card + O.card = (occupied slot H j).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _ : O ⊆ occupied slot H j)
    omega
  have hsum' : ((occupied slot K j).card : ℝ) + O.card ≤ (occupied slot H j).card := by
    exact_mod_cast hsum
  have hcount : (K.card : ℝ) = H.card - D.card := cast_card_sdiff hD
  change (H.card : ℝ) - K.card + c * (cover slot K j).card ≤ _
  rw [card_cover, card_cover, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpaid := mul_le_mul_of_nonneg_right hsum' (show 0 ≤ c * 2^j by positivity)
  linarith only [hcount, hcost, hpaid]

/-- Sweep levels `j+k-1, ..., j`, in that order, starting from `H`. -/
private def sweep (H : Finset A) (c : ℝ) (j k : ℕ) : Finset A :=
  match k with
  | 0 => H
  | k+1 => prune slot (sweep H c (j+1) k) c j

private lemma sweep_sub (H : Finset A) (c : ℝ) (j k : ℕ) : sweep slot H c j k ⊆ H := by
  induction k generalizing j with
  | zero => exact Subset.rfl
  | succ k ih => exact (prune_sub slot _ _ _).trans (ih (j+1))

/-- The area term telescopes: there is no factor for the number of swept levels. -/
private lemma sweep_charge (H : Finset A) {c : ℝ} (hc : 0 ≤ c) (j k : ℕ) :
    (H.card : ℝ) - (sweep slot H c j k).card + c * (cover slot (sweep slot H c j k) j).card ≤
      c * (cover slot H (j+k)).card := by
  induction k generalizing j with
  | zero => simp [sweep]
  | succ k ih =>
    let K := sweep slot H c (j+1) k
    have hstep := prune_charge slot K hc j
    have href : ((cover slot K j).card : ℝ) ≤ (cover slot K (j+1)).card := by
      exact_mod_cast card_le_card (refine_cover slot K j)
    have hi := ih (j+1)
    change (H.card : ℝ) - K.card + c * (cover slot K (j+1)).card ≤ _ at hi
    rw [show j+1+k = j+(k+1) by omega] at hi
    change (H.card : ℝ) - (prune slot K c j).card + c * (cover slot (prune slot K c j) j).card ≤ _
    linarith only [hstep, hi, mul_le_mul_of_nonneg_left href hc]
/-- The intermediate family after sweeping the levels in `[j,top)` in descending
order. If `j ≥ top`, this is the initial family. -/
def sweepCut (H : Finset A) (c : ℝ) (top j : ℕ) := sweep slot H c j (top-j)

lemma sweepCut_subset (H : Finset A) (c : ℝ) (top j : ℕ) : sweepCut slot H c top j ⊆ H :=
  sweep_sub ..

private lemma cut_of_ge (H : Finset A) (c : ℝ) {top j : ℕ} (hj : top ≤ j) :
    sweepCut slot H c top j = H := by simp [sweepCut, Nat.sub_eq_zero_of_le hj, sweep]

private lemma cut_step (H : Finset A) (c : ℝ) {top j : ℕ} (hj : j < top) :
    sweepCut slot H c top j = prune slot (sweepCut slot H c top (j+1)) c j := by
  unfold sweepCut
  rw [show top-j = top-(j+1)+1 by omega]
  rfl

lemma sweepCut_mono (H : Finset A) (c : ℝ) (top : ℕ) : Monotone (sweepCut slot H c top) := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases hj : j < top
  · rw [cut_step slot H c hj]
    exact prune_sub ..
  · rw [cut_of_ge slot H c (by omega : top ≤ j), cut_of_ge slot H c (by omega : top ≤ j+1)]

/-- All intermediate families lose at most the one-time dyadic area budget.
Only slots of initial marks need obey the site and time bounds. -/
theorem sweepCut_loss_le {H : Finset A} {S : Finset V} {C n : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hS : S.card ≤ n)
    (hslot : ∀ a ∈ H, ∀ p ∈ slot a, p.1 ∈ S ∧ p.2 ≤ C*n) (j : ℕ) :
    (H.card : ℝ) - (sweepCut slot H c n.log2 j).card ≤ c * (C+1) * (n:ℝ)^2 := by
  by_cases hj : j < n.log2
  · have hn : n ≠ 0 := by rintro rfl; simp at hj
    have h := sweep_charge slot H hc j (n.log2-j)
    rw [show j+(n.log2-j) = n.log2 by omega] at h
    have hb : (cover slot H n.log2).card ≤ (C+1)*n^2 := calc
      _ ≤ S.card * ((C+1)*n) := cover_bound slot hslot (Nat.log2_self_le hn)
      _ ≤ n * ((C+1)*n) := Nat.mul_le_mul_right _ hS
      _ = _ := by ring
    have hb' : ((cover slot H n.log2).card : ℝ) ≤ ((C:ℝ)+1)*(n:ℝ)^2 := by exact_mod_cast hb
    have hpos : 0 ≤ c * ((cover slot (sweep slot H c j (n.log2-j)) j).card : ℝ) := by positivity
    unfold sweepCut
    linarith only [h, hpos, mul_le_mul_of_nonneg_left hb' hc]
  · rw [cut_of_ge slot H c (by omega), sub_self]
    positivity

/-- If we retain the family at a cut *above* a window, a mark bad in that
retained family cannot survive the sweep through the bottom of the window. -/
theorem bad_sweepCut_subset (H : Finset A) (c : ℝ) {lo hi k top : ℕ}
    (hk : hi < k) (ht : hi < top) :
    badMarks slot (sweepCut slot H c top k) c lo hi ⊆
      sweepCut slot H c top k \ sweepCut slot H c top lo := by
  intro a ha
  obtain ⟨ha, j, hj, b, hb, hlow⟩ := mem_filter.mp ha
  obtain ⟨hjlo,hjhi⟩ := mem_Icc.mp hj
  refine mem_sdiff.mpr ⟨ha, fun hin => ?_⟩
  have haj : a ∈ sweepCut slot H c top j := sweepCut_mono slot H c top hjlo hin
  rw [cut_step slot H c (hjhi.trans_lt ht)] at haj
  have hsub := sweepCut_mono slot H c top (show j+1 ≤ k by omega)
  have hle : ((hits slot (sweepCut slot H c top (j+1)) j b).card : ℝ) ≤
      (hits slot (sweepCut slot H c top k) j b).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ hsub)
  exact hlow.not_ge ((survivors slot haj hb).trans hle)

section Scales
variable {I : Type*}

/-- Choose the lowest attainable strip of width `η` for the losses in units of `w`.
The ultrafilter is used to negate eventual bounds one fixed cut at a time. -/
private lemma loss_plateau (u : Ultrafilter I) (loss : I → ℕ → ℝ) (w : I → ℝ)
    {B η : ℝ} (hη : 0 < η) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i j, 0 ≤ loss i j ∧ loss i j ≤ B * w i) :
    ∃ lo, ∀ j, ∀ᶠ i in u, loss i lo ≤ loss i j + η * w i := by
  let P (q : ℕ) := ∃ j, ∀ᶠ i in u, loss i j ≤ (q:ℝ) * η * w i
  have hex : ∃ q, P q := by
    obtain ⟨q, hq⟩ := exists_nat_ge (B/η)
    exact ⟨q, 0, Eventually.of_forall fun i => (hb i 0).2.trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hq) (hw i))⟩
  obtain ⟨lo,hlo⟩ := Nat.find_spec hex
  refine ⟨lo, fun j => ?_⟩
  cases he : Nat.find hex with
  | zero =>
    filter_upwards [hlo] with i hi
    rw [he, Nat.cast_zero, zero_mul, zero_mul] at hi
    exact hi.trans (add_nonneg (hb i j).1 (mul_nonneg hη.le (hw i)))
  | succ k =>
    have hmin : ¬P k := Nat.find_min hex (by omega)
    have hn : ∀ᶠ i in u, ¬(loss i j ≤ (k:ℝ) * η * w i) :=
      Ultrafilter.eventually_not.mpr fun h => hmin ⟨j,h⟩
    filter_upwards [hlo, hn] with i hi hl
    rw [he, Nat.cast_succ] at hi
    linarith only [hi, not_le.mp hl]

/-- A slow diagonal, using only finite maxima. The fallback `lo` ensures the
constraint and the lower cut hold even off the large sets of the filter. -/
private lemma slow_cut (f : Filter I) (cap : I → ℕ) (hcap : Tendsto cap f atTop)
    (P : I → ℕ → Prop) (lo : ℕ) (base : ∀ i, P i lo) (hP : ∀ j, ∀ᶠ i in f, P i j) :
    ∃ k : I → ℕ, (∀ i, lo ≤ k i ∧ P i (k i)) ∧ Tendsto k f atTop := by
  let D (i : I) := insert lo ((range (cap i + 1)).filter (P i))
  have hd i : (D i).Nonempty := ⟨lo, mem_insert_self ..⟩
  let k i := (D i).max' (hd i)
  refine ⟨k, fun i => ⟨le_max' _ _ (mem_insert_self ..), ?_⟩, tendsto_atTop.mpr ?_⟩
  · rcases mem_insert.mp ((D i).max'_mem (hd i)) with h | h
    · rw [show k i = lo from h]; exact base i
    · exact (mem_filter.mp h).2
  · intro j
    filter_upwards [hcap.eventually_ge_atTop j, hP j] with i hi hp
    exact le_max' (D i) j (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩))

end Scales

section Thinning

variable {I : Type*} {M W : I → Type*}

/-- Dyadic domination along a prescribed ultrafilter. The exceptional set `E i`
is fixed *independently* of the standard upper level `J`. The low-bin test is in
`K i` (including `E i`); one must not first remove `E i` and recompute the loads.
There is no bound on the number of roles of a mark, and no density or upper bound
on the cardinality of the input family is needed. -/
theorem exists_thinning_with_exception (u : Ultrafilter I) (N : I → ℕ)
    (hN : Tendsto N u atTop) (H : (i : I) → Finset (M i)) (S : (i : I) → Finset (W i))
    (slots : (i : I) → M i → Finset (W i × ℕ)) {C : ℕ} {c η : ℝ}
    (hc : 0 ≤ c) (hη : 0 < η) (hS : ∀ i, (S i).card ≤ N i)
    (hslots : ∀ i, ∀ a ∈ H i, ∀ p ∈ slots i a, p.1 ∈ S i ∧ p.2 ≤ C * N i) :
    ∃ (K E : (i : I) → Finset (M i)) (j₀ : ℕ),
      (∀ i, K i ⊆ H i ∧ (((H i \ K i).card : ℝ) ≤ c * (C+1) * (N i:ℝ)^2) ∧
        E i ⊆ K i ∧ ((E i).card : ℝ) ≤ η * (N i:ℝ)^2) ∧
      ∀ J, ∀ᶠ i in u, badMarks (slots i) (K i) c j₀ J ⊆ E i := by
  let top i := (N i).log2
  let F i := sweepCut (slots i) (H i) c (top i)
  let w i : ℝ := (N i:ℝ)^2
  let D i j := ((H i).card : ℝ) - (F i j).card
  have hw i : 0 ≤ w i := sq_nonneg _
  have hsub i j : F i j ⊆ H i := sweepCut_subset ..
  have hD i j : 0 ≤ D i j ∧ D i j ≤ (c * (C+1)) * w i := by
    refine ⟨sub_nonneg.mpr ?_, sweepCut_loss_le (slots i) hc (hS i) (hslots i) j⟩
    exact_mod_cast card_le_card (hsub i j)
  obtain ⟨lo,hlo⟩ := loss_plateau u D w hη hw hD
  have htop : Tendsto top u atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [hN.eventually_ge_atTop (2^j)] with i hi
    exact (Nat.le_log2 (by have := Nat.two_pow_pos j; omega)).mpr hi
  obtain ⟨k,hk,hk_top⟩ := slow_cut (u : Filter I) top htop
    (fun i j => D i lo ≤ D i j + η * w i) lo
    (fun i => le_add_of_nonneg_right (mul_nonneg hη.le (hw i))) hlo
  let K i := F i (k i)
  let E i := K i \ F i lo
  refine ⟨K, E, lo, ?_, ?_⟩
  · intro i
    have hinc : F i lo ⊆ K i := sweepCut_mono (slots i) (H i) c (top i) (hk i).1
    refine ⟨hsub i (k i), ?_, sdiff_subset, ?_⟩
    · rw [cast_card_sdiff (hsub i (k i))]; exact (hD i (k i)).2
    · have he : ((E i).card : ℝ) = (K i).card - (F i lo).card := cast_card_sdiff hinc
      have h := (hk i).2
      change (H i).card - ((F i lo).card : ℝ) ≤ (H i).card - ((K i).card : ℝ) + η * w i at h
      change ((E i).card : ℝ) ≤ η * w i
      linarith only [he, h]
  · intro J
    filter_upwards [hk_top.eventually_ge_atTop (J+1), htop.eventually_ge_atTop (J+1)] with i hi ht
    exact bad_sweepCut_subset (slots i) (H i) c (Nat.lt_of_succ_le hi) (Nat.lt_of_succ_le ht)

/-- The fixed-window stopping property, with a pointwise loss bound. -/
theorem exists_thinning (u : Ultrafilter I) (N : I → ℕ) (hN : Tendsto N u atTop)
    (H : (i : I) → Finset (M i)) (S : (i : I) → Finset (W i))
    (slots : (i : I) → M i → Finset (W i × ℕ)) {C : ℕ} {c η : ℝ}
    (hc : 0 ≤ c) (hη : 0 < η) (hS : ∀ i, (S i).card ≤ N i)
    (hslots : ∀ i, ∀ a ∈ H i, ∀ p ∈ slots i a, p.1 ∈ S i ∧ p.2 ≤ C * N i) :
    ∃ (K : (i : I) → Finset (M i)) (j₀ : ℕ),
      (∀ i, K i ⊆ H i ∧ ((H i \ K i).card : ℝ) ≤ c * (C+1) * (N i:ℝ)^2) ∧
      ∀ J, ∀ᶠ i in u, ((badMarks (slots i) (K i) c j₀ J).card : ℝ) ≤ η * (N i:ℝ)^2 := by
  obtain ⟨K,E,lo,hk,he⟩ := exists_thinning_with_exception u N hN H S slots hc hη hS hslots
  refine ⟨K,lo, fun i => ⟨(hk i).1, (hk i).2.1⟩, fun J => ?_⟩
  filter_upwards [he J] with i hi
  exact (Nat.cast_le.mpr (card_le_card hi)).trans (hk i).2.2.2

end Thinning

/-- For a nonprincipal ultrafilter on `ℕ` the size map in `exists_thinning` can
be taken to be `id`. -/
lemma tendsto_id_of_nonprincipal (u : Ultrafilter ℕ) (h : ∀ n, u ≠ pure n) :
    Tendsto id (u : Filter ℕ) atTop := by
  apply tendsto_id'.mpr
  rw [← Nat.cofinite_eq_atTop]
  exact u.le_cofinite_or_eq_pure.resolve_right fun ⟨n,hn⟩ => h n hn

/-- Ordinary sequence formulation. At subsequence index `k` the conclusion holds
for *every* `J ≤ k`; in particular for each fixed `J` it holds eventually along
one strictly increasing subsequence. The estimates on the thinning hold for all
original indices, not just this subsequence. -/
theorem exists_thinning_subsequence {M W : ℕ → Type*}
    (H : (n : ℕ) → Finset (M n)) (S : (n : ℕ) → Finset (W n))
    (slots : (n : ℕ) → M n → Finset (W n × ℕ)) {C : ℕ} {c η : ℝ}
    (hc : 0 ≤ c) (hη : 0 < η) (hS : ∀ n, (S n).card ≤ n)
    (hslots : ∀ n, ∀ a ∈ H n, ∀ p ∈ slots n a, p.1 ∈ S n ∧ p.2 ≤ C * n) :
    ∃ (K : (n : ℕ) → Finset (M n)) (j₀ : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, K n ⊆ H n ∧ ((H n \ K n).card : ℝ) ≤ c * (C+1) * (n:ℝ)^2) ∧
      ∀ k J, J ≤ k → ((badMarks (slots (φ k)) (K (φ k)) c j₀ J).card : ℝ) ≤ η * (φ k:ℝ)^2 := by
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨K,lo,hK,he⟩ := exists_thinning u id (tendsto_id'.mpr hu) H S slots hc hη hS hslots
  obtain ⟨φ,hφ,hg⟩ := extraction_forall_of_frequently fun J => (he J).frequently.filter_mono hu
  refine ⟨K,lo,φ,hφ,hK,fun k J hJ => ?_⟩
  exact (Nat.cast_le.mpr (card_le_card (badMarks_mono_hi _ _ c lo hJ))).trans (hg k)

end Erdos104.DominatedBins
