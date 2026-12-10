import Submission.Chart
import Submission.SlotMean
import Submission.PeriodWeighted13

/-! # Normalized physical chart rows

Active slots cost the reciprocal of their physical density and require a valid digit;
all other slots are completely free. One-slot calibrated laws suffice uniformly across
all two-stage windows, including slots active on exactly one side.
-/

namespace Erdos66.ChartMean
open Finset Function Erdos66.Roll

variable (c : Chart)

/-- Physical (incl. guards) digit support. -/
def digits (t : ℕ) : Finset ℕ := (range (c.slot t).r).filter (fun x => ((c.slot t).lab x).isSome)

/-- Inverse density, normalized on a complete physical digit. -/
noncomputable def scale (t : ℕ) : ℝ := (c.slot t).r / (digits c t).card

noncomputable def oneWt (t x : ℕ) : ℝ := if ((c.slot t).lab x).isSome then scale c t else 0

noncomputable def endWt (i t x : ℕ) : ℝ := if t ∈ c.active i then oneWt c t x else 1

noncomputable def normAt (i : ℕ) : ℝ := ∏ t ∈ c.active i, scale c t

open scoped Classical in
noncomputable def valueAt (i a : ℕ) : ℝ := if c.validAt i a then normAt c i else 0

/-- Equality of raw (not hashed) labels at a digit. Values at invalid digits are harmless:
such a mark is multiplied by weight zero in any slot active on both sides. -/
def agrees (raw : ℕ → ℕ → ℕ) (t x y : ℕ) : Prop :=
  raw t (((c.slot t).lab x).getD 0) = raw t (((c.slot t).lab y).getD 0)

/-- Keys with a shared equal-raw slot may have larger edge weights. -/
def heavyKey (raw : ℕ → ℕ → ℕ) (k l : Key) : Prop :=
  ∃ t ∈ c.active k.i ∩ c.active l.i, raw t (k.labels t) = raw t (l.labels t)

theorem heavyKey_keyAt (raw : ℕ → ℕ → ℕ) (i j a b : ℕ) :
    heavyKey c raw (c.keyAt i a) (c.keyAt j b) ↔
      ∃ t ∈ c.active i ∩ c.active j, agrees c raw t (c.digit a t) (c.digit b t) := by
  unfold heavyKey
  simp only [c.keyAt_i]
  constructor <;> rintro ⟨t,ht,e⟩ <;> refine ⟨t,ht,?_⟩ <;>
    simpa [agrees, (mem_inter.mp ht).1, (mem_inter.mp ht).2] using e

noncomputable def stageSlot (raw : ℕ → ℕ → ℕ) (i j t : ℕ) : DigitMean.Slot where
  base := (c.slot t).r
  positive := (c.slot t).pos
  total := fun x y => endWt c i t x * endWt c j t y
  marked := fun x y => by
    classical
    exact if t ∈ c.active i ∩ c.active j ∧ agrees c raw t x y then endWt c i t x * endWt c j t y else 0
  total_nonneg := by intro x y; unfold endWt oneWt scale; split_ifs <;> positivity
  marked_nonneg := by intro x y; unfold endWt oneWt scale; split_ifs <;> positivity

def common (i j : ℕ) : Finset ℕ := c.active i ∩ c.active j

noncomputable def lower (i j t : ℕ) (ε : ℕ → ℝ) : ℝ :=
  (if t ∈ common c i j then 1-ε t else 1)*(c.slot t).r
noncomputable def upper (i j t : ℕ) (ε : ℕ → ℝ) : ℝ :=
  (if t ∈ common c i j then 1+ε t else 1)*(c.slot t).r
noncomputable def rare (i j t : ℕ) (θ : ℕ → ℝ) : ℝ := if t ∈ common c i j then θ t else 0

/-- Raw physical-slot input laws (counts, no density corrections). The tiling transfer
can target natural `card` inequalities for these two cyclic filters. -/
def hits (t : ℕ) (n : ℤ) : Finset ℕ := (digits c t).filter
  (fun x => ((c.slot t).lab (DigitMean.digit (c.slot t).r (n-x))).isSome)

noncomputable def redHits (raw : ℕ → ℕ → ℕ) (t : ℕ) (n : ℤ) : Finset ℕ := by
  classical exact (hits c t n).filter (fun x => agrees c raw t x (DigitMean.digit (c.slot t).r (n-x)))

structure Laws (raw : ℕ → ℕ → ℕ) (ε θ : ℕ → ℝ) : Prop where
  nonempty : ∀ t, (digits c t).Nonempty
  flat : ∀ t n, (1-ε t)*(c.slot t).r ≤ (hits c t n).card * (scale c t)^2 ∧
              (hits c t n).card * (scale c t)^2 ≤ (1+ε t)*(c.slot t).r
  red : ∀ t n, (redHits c raw t n).card * (scale c t)^2 ≤ θ t * (c.slot t).r

omit c in
private lemma sum_ite_const {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (k : ℝ) :
    (∑ i ∈ s, if p i then k else 0) = ((s.filter p).card : ℝ)*k := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem sum_oneWt (t : ℕ) (h : (digits c t).Nonempty) :
    ∑ x ∈ range (c.slot t).r, oneWt c t x = (c.slot t).r := by
  unfold oneWt
  rw [sum_ite_const]; change ((digits c t).card : ℝ)*scale c t = _
  have hD : ((digits c t).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  unfold scale; field_simp

/-- Counts `hits`/`redHits` exactly match the normalized active-active digit rows. -/
theorem localRow_hit (t : ℕ) (n : ℤ) :
    DigitMean.localRow (c.slot t).r (fun x y => oneWt c t x*oneWt c t y) n =
      ((hits c t n).card : ℝ)*(scale c t)^2 := by
  classical
  unfold DigitMean.localRow
  let p := fun x : ℕ => ((c.slot t).lab x).isSome = true ∧
    ((c.slot t).lab (DigitMean.digit (c.slot t).r (n-x))).isSome = true
  calc _ = ∑ x ∈ range (c.slot t).r, if p x then (scale c t)^2 else 0 := by
             apply sum_congr rfl; intro x _; simp only [p, oneWt]; split_ifs <;> simp_all [pow_two]
       _ = _ := by rw [sum_ite_const]; simp only [hits, digits, filter_filter, p]

theorem localRow_red (raw : ℕ → ℕ → ℕ) (t : ℕ) (n : ℤ) :
    DigitMean.localRow (c.slot t).r (fun x y =>
       @ite _ (agrees c raw t x y) (Classical.propDecidable _) (oneWt c t x*oneWt c t y) 0) n =
      ((redHits c raw t n).card : ℝ)*(scale c t)^2 := by
  classical
  unfold DigitMean.localRow
  let p := fun x : ℕ => (((c.slot t).lab x).isSome = true ∧
    ((c.slot t).lab (DigitMean.digit (c.slot t).r (n-x))).isSome = true) ∧
    agrees c raw t x (DigitMean.digit (c.slot t).r (n-x))
  calc _ = ∑ x ∈ range (c.slot t).r, if p x then (scale c t)^2 else 0 := by
             apply sum_congr rfl; intro x _; simp only [p,oneWt]; split_ifs <;> simp_all [pow_two]
       _ = _ := by rw [sum_ite_const]; simp only [redHits, hits, digits, filter_filter, p]

/-- The same slot bounds cover free/free, active/free, free/active and active/active. -/
theorem Laws.slot_bounds {ε θ : ℕ → ℝ} {raw : ℕ → ℕ → ℕ} (h : Laws c raw ε θ)
    (hε : ∀ t, 0 ≤ ε t) (hθ : ∀ t, 0 ≤ θ t) (i j t : ℕ) (n : ℤ) :
    let s := stageSlot c raw i j t
    lower c i j t ε ≤ DigitMean.localRow s.base s.total n ∧
    DigitMean.localRow s.base s.total n ≤ upper c i j t ε ∧
    DigitMean.localRow s.base s.marked n ≤ rare c i j t θ * upper c i j t ε := by
  classical
  have : NeZero (c.slot t).r := ⟨(c.slot t).pos.ne'⟩
  by_cases hI : t ∈ c.active i <;> by_cases hJ : t ∈ c.active j
  · simp only [stageSlot, endWt, hI, hJ, if_true, common, mem_inter, and_self, true_and,
      lower, upper, rare, localRow_hit, localRow_red]
    exact ⟨(h.flat _ _).1,(h.flat _ _).2,(h.red t n).trans (mul_le_mul_of_nonneg_left (by
      have hR : (0:ℝ) ≤ (c.slot t).r := by positivity
      nlinarith [mul_nonneg (hε t) hR]) (hθ _))⟩
  · simp [stageSlot, endWt, hI, hJ, common, lower, upper, rare, sum_oneWt c t (h.nonempty _), DigitMean.localRow]
  · have he := (DigitMean.localRow_right (c.slot t).r (oneWt c t) n).trans (sum_oneWt c t (h.nonempty _))
    unfold DigitMean.localRow at he
    simp [stageSlot, endWt, hI, hJ, common, lower, upper, rare, DigitMean.localRow, he]
  · simp [stageSlot, endWt, hI, hJ, common, lower, upper, rare, DigitMean.localRow]

lemma prod_endWt (i a D : ℕ) (hD : c.hi i ≤ D) :
    (∏ t ∈ range D, endWt c i t (c.digit a t)) = valueAt c i a := by
  classical
  have hs : c.active i ⊆ range D := fun t ht => mem_range.mpr ((mem_Ico.mp ht).2.trans_le hD)
  rw [show (∏ t ∈ range D, endWt c i t (c.digit a t)) =
       ∏ t ∈ c.active i, oneWt c t (c.digit a t) by
    unfold endWt; rw [prod_ite_mem, inter_eq_right.mpr hs]]
  unfold oneWt valueAt normAt Chart.validAt
  rw [prod_ite_zero]
  split <;> rfl

lemma prod_total (raw : ℕ → ℕ → ℕ) (i j a b D : ℕ) (hi : c.hi i ≤ D) (hj : c.hi j ≤ D) :
    ∏ t ∈ range D, (stageSlot c raw i j t).total (c.digit a t) (c.digit b t) =
      valueAt c i a * valueAt c j b := by
  unfold stageSlot; simp only [prod_mul_distrib, prod_endWt c _ _ D hi, prod_endWt c _ _ D hj]

theorem prod_clean (raw : ℕ → ℕ → ℕ) (i j a b D : ℕ) (hi : c.hi i ≤ D) (hj : c.hi j ≤ D) :
    (∏ t ∈ range D, ((stageSlot c raw i j t).total (c.digit a t) (c.digit b t) -
      (stageSlot c raw i j t).marked (c.digit a t) (c.digit b t))) =
    @ite _ (heavyKey c raw (c.keyAt i a) (c.keyAt j b)) (Classical.propDecidable _) 0
      (valueAt c i a * valueAt c j b) := by
  classical
  rw [←prod_total c raw i j a b D hi hj]
  by_cases h : heavyKey c raw (c.keyAt i a) (c.keyAt j b)
  · rw [if_pos h]; rcases (heavyKey_keyAt c raw i j a b).1 h with ⟨t,ht,ht'⟩
    exact prod_eq_zero (mem_range.mpr (((mem_Ico.mp (mem_inter.mp ht).1).2).trans_le hi))
      (by simp [stageSlot,ht,ht'])
  · rw [if_neg h]; apply prod_congr rfl; intro t _
    have hn : ¬(t ∈ c.active i ∩ c.active j ∧ agrees c raw t (c.digit a t) (c.digit b t)) :=
      fun ht => h <| (heavyKey_keyAt c raw i j a b).2 ⟨t,ht.1,ht.2⟩
    simp only [stageSlot,if_neg hn,sub_zero]

end Erdos66.ChartMean
