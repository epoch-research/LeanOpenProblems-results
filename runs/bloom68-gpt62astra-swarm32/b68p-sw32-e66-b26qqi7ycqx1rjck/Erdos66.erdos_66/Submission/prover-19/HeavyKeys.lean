import Submission.IndexedMean
import Submission.FiberDigits
import Submission.MaskRows

/-! # Edge multiplicities for fixed keys and the locus of heavy edges -/

namespace Erdos66.Roll.HeavyKeys
open Finset
open Erdos66.ChartRows
open Erdos66.DigitMean (digit localRow)

/-- Cyclic refined-pair count in a physical slot at an arbitrary residue. -/
def tagHits (s : Roll.Slot) (u v : ℕ) (z : ℤ) : Finset ℕ :=
  (range s.r).filter fun x => s.lab x = some u ∧ s.lab (digit s.r (z-x)) = some v

/-- Every joint fiber is at most double, and single if the raw tags differ. -/
def LocalCaps (c : Chart) (raw : ℕ → ℕ → ℕ) : Prop := ∀ j u v z,
  (tagHits (c.slot j) u v z).card ≤ if raw j u = raw j v then 2 else 1

/-- The set of positions where the two raw parameters agree and both endpoints are constrained. -/
def clashes (c : Chart) (raw : ℕ → ℕ → ℕ) (u v : Key) : Finset ℕ :=
  (c.active u.i ∩ c.active v.i).filter fun j => raw j (u.labels j) = raw j (v.labels j)

@[simp] lemma mem_clashes {c : Chart} {raw : ℕ → ℕ → ℕ} {u v : Key} {j : ℕ} :
    j ∈ clashes c raw u v ↔ (j ∈ c.active u.i ∧ j ∈ c.active v.i) ∧
      raw j (u.labels j) = raw j (v.labels j) := by simp [clashes]

/-- Weights in each fixed pair of key-fibers. -/
noncomputable def pairSlot (c : Chart) (u v : Key) (j : ℕ) : DigitMean.Slot := by
  classical
  exact { base := (c.slot j).r, positive := (c.slot j).pos,
          total := fun x y => if c.fiberAllows u j x ∧ c.fiberAllows v j y then 1 else 0,
          marked := fun _ _ => 0,
          total_nonneg := fun _ _ => by split_ifs <;> norm_num,
          marked_nonneg := fun _ _ => le_rfl }

lemma allows_active {c : Chart} {k : Key} {j : ℕ} (ha : j ∈ c.active k.i) (x : ℕ) :
    c.fiberAllows k j x ↔ (c.slot j).lab x = some (k.labels j) := by
  have ⟨h0,h1⟩ := mem_Ico.mp ha
  simp [Chart.fiberAllows, Nat.not_lt.mpr h0, h1]

lemma allows_inactive {c : Chart} {k : Key} {j : ℕ} (ha : j ∉ c.active k.i) :
    ∃ q, ∀ x, c.fiberAllows k j x ↔ x = q := by
  by_cases h : j < c.lo k.i
  · exact ⟨c.digit k.bot j, fun x => by simp [Chart.fiberAllows,h]⟩
  · have hh : ¬ j < c.hi k.i := fun h' => ha (mem_Ico.mpr ⟨le_of_not_gt h,h'⟩)
    exact ⟨c.digit (c.place (c.hi k.i) * k.top) j, fun x => by simp [Chart.fiberAllows,h,hh]⟩

private lemma sum_pin_le (q x : ℕ) : (∑ i ∈ range q, (if i=x then 1 else 0 : ℝ)) ≤ 1 := by
  rw [sum_ite_eq']; split <;> norm_num

/-- No loss in the number of carries: after fixing lower digits, every shared slot has at
most two possibilities (at most one if raw tags differ), every nonshared slot at most one. -/
theorem local_pair_bound {c : Chart} {raw : ℕ → ℕ → ℕ} (h : LocalCaps c raw)
    (u v : Key) (j : ℕ) (z : ℤ) :
    localRow (c.slot j).r (pairSlot c u v j).total z ≤ if j ∈ clashes c raw u v then 2 else 1 := by
  classical
  by_cases hu : j ∈ c.active u.i
  · by_cases hv : j ∈ c.active v.i
    · have hhit : localRow (c.slot j).r (pairSlot c u v j).total z =
          (tagHits (c.slot j) (u.labels j) (v.labels j) z).card := by
        simp only [localRow, pairSlot, tagHits, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, allows_active hu, allows_active hv]
      rw [hhit]
      have hh := h j (u.labels j) (v.labels j) z
      by_cases he : raw j (u.labels j) = raw j (v.labels j) <;>
        simpa [hu,hv,he] using (Nat.cast_le (α := ℝ)).mpr hh
    · obtain ⟨q,hq⟩ := allows_inactive hv
      have : NeZero (c.slot j).r := ⟨(c.slot j).pos.ne'⟩
      calc
        _ ≤ localRow (c.slot j).r (fun _ y => if y = q then 1 else 0) z := by
          apply sum_le_sum; intro i _
          simp only [pairSlot,hq]; split_ifs <;> simp_all
        _ = _ := DigitMean.localRow_right ..
        _ ≤ _ := by simpa [hu,hv] using sum_pin_le (c.slot j).r q
  · obtain ⟨q,hq⟩ := allows_inactive hu
    calc
      _ ≤ localRow (c.slot j).r (fun x _ => if x = q then 1 else 0) z := by
        apply sum_le_sum; intro i _
        simp only [pairSlot,hq]; split_ifs <;> simp_all
      _ = _ := DigitMean.localRow_left ..
      _ ≤ _ := by simpa [hu] using sum_pin_le (c.slot j).r q

private noncomputable def S (c : Chart) (u v : Key) (d : ℕ) (i : Fin d) := pairSlot c u v i
private lemma Sbase (c : Chart) (u v : Key) {d} (i : Fin d) :
    (S c u v d i).base = (c.slot i).r := rfl

private lemma period_S (c : Chart) (u v : Key) (d : ℕ) :
    DigitMean.period (List.ofFn (S c u v d)) = c.place d := by
  rw [DigitMean.period_ofFn]
  exact Fin.prod_univ_eq_prod_range (fun i => (c.slot i).r) d

private lemma wt_eq_one_of_fibers (c : Chart) (u v : Key) {a b : ℕ}
    (ha : c.inFiber u a) (hb : c.inFiber v b) (d : ℕ) :
    DigitMean.wt (List.ofFn (S c u v d)) a b = 1 := by
  classical
  rw [DigitMean.wt_ofFn]
  apply prod_eq_one; intro i _
  have hd (t : ℕ) : DigitMean.digAt (S c u v d) t i = c.digit t i := by
    rw [DigitMean.digAt_nat, DigitMean.place_eq_prod_range _ (r := fun j => (c.slot j).r) (Sbase c u v) i]; rfl
  rw [hd a,hd b]
  simp [S,pairSlot, c.fiberAllows_of_mem ha i, c.fiberAllows_of_mem hb i]

private lemma edge_le_row (c : Chart) (D : Finset (ℕ×ℕ)) {n d : ℕ} (hD : D ⊆ antidiagonal n)
    (hn : n < c.place d) (u v : Key) :
    (Mask.edge c.key D u v : ℝ) ≤ DigitMean.row (List.ofFn (S c u v d)) n := by
  classical
  let L := List.ofFn (S c u v d)
  have h1 : (Mask.edge c.key D u v : ℝ) ≤ ∑ ab ∈ antidiagonal n, DigitMean.wt L ab.1 ab.2 := by
    rw [Mask.edge_cast]
    refine (?_ : _ ≤ ∑ ab ∈ D, DigitMean.wt L ab.1 ab.2).trans ?_
    · apply sum_le_sum; intro ab _
      split_ifs with H
      · exact (wt_eq_one_of_fibers c u v H.1 H.2 d).symm.le
      · exact DigitMean.wt_nonneg ..
    · exact sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => DigitMean.wt_nonneg ..)
  apply h1.trans
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold DigitMean.row
  change (∑ a ∈ range (n+1), DigitMean.wt L a (↑(n-a : ℕ))) ≤
    ∑ a ∈ range (DigitMean.period L), DigitMean.wt L a ((n:ℤ)-a)
  have e : (∑ a ∈ range (n+1), DigitMean.wt L a (↑(n-a : ℕ))) =
      ∑ a ∈ range (n+1), DigitMean.wt L a ((n:ℤ)-a) := by
    apply sum_congr rfl; intro i hi
    rw [Int.ofNat_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [e]
  apply sum_le_sum_of_subset_of_nonneg (range_mono _) (fun _ _ _ => DigitMean.wt_nonneg ..)
  exact hn.trans_eq (period_S c u v d).symm

/-- An edge in any sub-row of the physical antidiagonal is at most `2 ^ (#clashes)`. -/
theorem edge_le_two_pow_clashes {c : Chart} {raw : ℕ → ℕ → ℕ} (h : LocalCaps c raw)
    (D : Finset (ℕ × ℕ)) {n : ℕ} (hD : D ⊆ antidiagonal n) (u v : Key) :
    Mask.edge c.key D u v ≤ 2 ^ (clashes c raw u v).card := by
  classical
  let d := n+1
  let s := S c u v d
  let B := clashes c raw u v
  let f (i : Fin d) : ℝ := if i.val ∈ B then 2 else 1
  have hbound : DigitMean.row (List.ofFn s) n ≤ ∏ i, f i :=
    (DigitMean.row_bounds_ofFn s (fun _ => 0) f (fun _ => le_rfl)
      (fun i z => ⟨DigitMean.localRow_nonneg _ _, local_pair_bound h u v i z⟩) _).2
  have hp : (∏ i, f i) ≤ (2:ℝ)^B.card := by
    dsimp only [f]
    rw [Fin.prod_univ_eq_prod_range (fun j => if j ∈ B then (2:ℝ) else 1) d,
      ←prod_filter, prod_const]
    exact pow_le_pow_right₀ (by norm_num) (card_le_card (fun i hi => (mem_filter.mp hi).2))
  have hn : n < c.place d := (Nat.lt_succ_self n).trans_le (c.strictMono_place.id_le d)
  have hh := (edge_le_row c D hD hn u v).trans (hbound.trans hp)
  exact_mod_cast hh

theorem edge_le_two_pow_common {c : Chart} {raw : ℕ → ℕ → ℕ} (h : LocalCaps c raw)
    (D : Finset (ℕ × ℕ)) {n : ℕ} (hD : D ⊆ antidiagonal n) (u v : Key) :
    Mask.edge c.key D u v ≤ 2 ^ (c.active u.i ∩ c.active v.i).card :=
  (edge_le_two_pow_clashes h D hD u v).trans (Nat.pow_le_pow_right (by decide)
    (card_le_card (filter_subset ..)))

/-- A heavy key pair forces a physical mark on *every* representation in the pair.
This is the needed inclusion from thresholded graph weights into a periodized mass estimate. -/
theorem edge_gt_one_implies_mark {c : Chart} {raw : ℕ → ℕ → ℕ} (h : LocalCaps c raw)
    (D : Finset (ℕ × ℕ)) {n : ℕ} (hD : D ⊆ antidiagonal n) {u v : Key}
    (he : 1 < Mask.edge c.key D u v) {a b : ℕ} (ha : c.inFiber u a) (hb : c.inFiber v b) :
    ∃ j ∈ c.active (c.stage a) ∩ c.active (c.stage b),
      raw j (((c.slot j).lab (c.digit a j)).getD 0) = raw j (((c.slot j).lab (c.digit b j)).getD 0) := by
  have hc : (clashes c raw u v).Nonempty := by
    by_contra! hnull
    have ht := edge_le_two_pow_clashes h D hD u v
    rw [hnull] at ht; simp at ht; omega
  obtain ⟨j,hj⟩ := hc
  obtain ⟨⟨hu,hv⟩,heq⟩ := mem_clashes.mp hj
  refine ⟨j, ?_, ?_⟩
  · rw [c.stage_of_mem_fiber ha, c.stage_of_mem_fiber hb, mem_inter]; exact ⟨hu,hv⟩
  · rw [(c.inFiber_properties ha).2.2.2.2.1 j hu, (c.inFiber_properties hb).2.2.2.2.1 j hv]
    exact heq

end Erdos66.Roll.HeavyKeys
