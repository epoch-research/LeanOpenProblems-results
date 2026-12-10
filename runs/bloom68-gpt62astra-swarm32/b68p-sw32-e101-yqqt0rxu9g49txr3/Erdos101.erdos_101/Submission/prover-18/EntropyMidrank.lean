import Submission.EntropySplit

/-!
# Finite mid-CDF ranks and the independent close-pair bound

`midCDF h t` is the halfway point in the CDF jump at score `t`. This is a
function of a *real threshold*, so one may use the same test for slots in
two different alphabets. Only the second marginal is needed to define it.
The close-pair estimate omits equal **scores**; its constant has no
correction term involving the largest atom, even if the alphabets overlap.
-/

namespace Erdos101.EntropySplit.Law

noncomputable section
open Finset
open scoped Classical BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Independent product of two finite laws. -/
def prod (p : Law α) (q : Law β) : Law (α × β) where
  mass z := p z.1 * q z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum]

@[simp] theorem prod_apply (p : Law α) (q : Law β) (z : α × β) :
    p.prod q z = p z.1 * q z.2 := rfl

/-- The mass strictly below `t`. -/
def cdfBelow (p : Law α) (h : α → ℝ) (t : ℝ) : ℝ :=
  ∑ a ∈ univ.filter (fun a => h a < t), p a

/-- The mass at or below `t`. -/
def cdfUpto (p : Law α) (h : α → ℝ) (t : ℝ) : ℝ :=
  ∑ a ∈ univ.filter (fun a => h a ≤ t), p a

/-- The normalized midpoint rank (mid-distribution function). -/
def midCDF (p : Law α) (h : α → ℝ) (t : ℝ) : ℝ :=
  (p.cdfBelow h t + p.cdfUpto h t) / 2

theorem cdfBelow_nonneg (p : Law α) (h : α → ℝ) (t : ℝ) : 0 ≤ p.cdfBelow h t :=
  sum_nonneg fun a _ => p.nonneg a

theorem cdfUpto_le_one (p : Law α) (h : α → ℝ) (t : ℝ) : p.cdfUpto h t ≤ 1 := by
  rw [← p.sum_mass]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => p.nonneg a)

theorem cdfBelow_le_cdfUpto (p : Law α) (h : α → ℝ) (t : ℝ) :
    p.cdfBelow h t ≤ p.cdfUpto h t :=
  sum_le_sum_of_subset_of_nonneg (fun _ ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.le⟩)
    (fun a _ _ => p.nonneg a)

theorem cdfUpto_le_cdfBelow (p : Law α) (h : α → ℝ) {t u : ℝ} (htu : t < u) :
    p.cdfUpto h t ≤ p.cdfBelow h u :=
  sum_le_sum_of_subset_of_nonneg (fun _ ha => mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp ha).2 htu⟩)
    (fun a _ _ => p.nonneg a)

theorem cdfBelow_le_midCDF (p : Law α) (h : α → ℝ) (t : ℝ) :
    p.cdfBelow h t ≤ p.midCDF h t := by
  unfold midCDF; linarith only [p.cdfBelow_le_cdfUpto h t]

theorem midCDF_le_cdfUpto (p : Law α) (h : α → ℝ) (t : ℝ) :
    p.midCDF h t ≤ p.cdfUpto h t := by
  unfold midCDF; linarith only [p.cdfBelow_le_cdfUpto h t]

theorem midCDF_mem_Icc (p : Law α) (h : α → ℝ) (t : ℝ) : p.midCDF h t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(p.cdfBelow_nonneg h t).trans (p.cdfBelow_le_midCDF h t),
    (p.midCDF_le_cdfUpto h t).trans (p.cdfUpto_le_one h t)⟩

theorem monotone_midCDF (p : Law α) (h : α → ℝ) : Monotone (p.midCDF h) := by
  intro t u htu
  rcases htu.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (p.midCDF_le_cdfUpto h t).trans ((p.cdfUpto_le_cdfBelow h hlt).trans
      (p.cdfBelow_le_midCDF h u))

/-- At distinct scores the midpoint distance pays for half the *whole*
atom at either score (not just for an individual label's mass). -/
theorem cdfJump_le_two_mul_dist (p : Law α) (h : α → ℝ) {u t : ℝ} (hne : u ≠ t) :
    p.cdfUpto h u - p.cdfBelow h u ≤ 2 * |p.midCDF h u - p.midCDF h t| := by
  rcases lt_or_gt_of_ne hne with hut | htu
  · have he := p.cdfUpto_le_cdfBelow h hut
    have ht := p.cdfBelow_le_midCDF h t
    rw [abs_of_nonpos (sub_nonpos.mpr (p.monotone_midCDF h hut.le))]
    unfold midCDF at *; linarith only [he, ht]
  · have he := p.cdfUpto_le_cdfBelow h htu
    have ht := p.midCDF_le_cdfUpto h t
    rw [abs_of_nonneg (sub_nonneg.mpr (p.monotone_midCDF h htu.le))]
    unfold midCDF at *; linarith only [he, ht]

/-- The mass of any collection of scores in `[u,v]` fits between the two CDF endpoints. -/
theorem sum_le_cdf_span (p : Law α) (h : α → ℝ) (S : Finset α) {u v : ℝ} (huv : u ≤ v)
    (hS : ∀ a ∈ S, u ≤ h a ∧ h a ≤ v) : ∑ a ∈ S, p a ≤ p.cdfUpto h v - p.cdfBelow h u := by
  let L := univ.filter (fun a => h a < u)
  have hd : Disjoint S L := disjoint_left.mpr fun a ha hb =>
    (not_lt_of_ge (hS a ha).1) (mem_filter.mp hb).2
  have hsub : S ∪ L ⊆ univ.filter (fun a => h a ≤ v) := by
    intro a ha
    apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp ha with ha | ha
    · exact (hS a ha).2
    · exact (le_of_lt (mem_filter.mp ha).2).trans huv
  apply le_sub_iff_add_le.mpr
  change ∑ a ∈ S, p a + ∑ a ∈ L, p a ≤ _
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => p.nonneg a

/-- A fixed-center, tie-excluded small ball has mass at most `4*s`.
There is no bound assumed on the score atoms, and `t` need not be in the support. -/
theorem sum_midCDF_close_le (p : Law α) (h : α → ℝ) (S : Finset α) {t s : ℝ} (hs : 0 ≤ s)
    (hS : ∀ a ∈ S, h a ≠ t ∧ |p.midCDF h (h a) - p.midCDF h t| ≤ s) :
    ∑ a ∈ S, p a ≤ 4 * s := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hs)
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image h hne
  obtain ⟨b, hb, hmax⟩ := S.exists_max_image h hne
  have hspan := p.sum_le_cdf_span h S (hmin b hb) (fun i hi => ⟨hmin i hi, hmax i hi⟩)
  have hlo := (abs_le.mp (hS a ha).2).1
  have hhi := (abs_le.mp (hS b hb).2).2
  have hja := (p.cdfJump_le_two_mul_dist h (hS a ha).1).trans
    (mul_le_mul_of_nonneg_left (hS a ha).2 (by norm_num : (0:ℝ) ≤ 2))
  have hjb := (p.cdfJump_le_two_mul_dist h (hS b hb).1).trans
    (mul_le_mul_of_nonneg_left (hS b hb).2 (by norm_num : (0:ℝ) ≤ 2))
  unfold midCDF at hlo hhi; linarith only [hlo, hhi, hja, hjb, hspan]

/-- The independent-pair test for nearby midranks, explicitly omitting equal scores. -/
def closeTest (q : Law β) (hX : α → ℝ) (hY : β → ℝ) (s : ℝ) (z : α × β) : Bool :=
  decide (hY z.2 ≠ hX z.1 ∧ |q.midCDF hY (hY z.2) - q.midCDF hY (hX z.1)| ≤ s)

/-- Independent-product estimate even with arbitrary ties in that product. -/
theorem prod_closeTest_le (p : Law α) (q : Law β) (hX : α → ℝ) (hY : β → ℝ)
    {s : ℝ} (hs : 0 ≤ s) : (p.prod q).map (q.closeTest hX hY s) true ≤ 4 * s := by
  let C (a : α) (b : β) : Prop := hY b ≠ hX a ∧ |q.midCDF hY (hY b) - q.midCDF hY (hX a)| ≤ s
  have row (a : α) : (∑ b, if C a b then q b else 0) ≤ 4 * s := by
    rw [← sum_filter]
    exact q.sum_midCDF_close_le hY _ hs (fun b hb => (mem_filter.mp hb).2)
  calc
    _ = ∑ a, p a * ∑ b, if C a b then q b else 0 := by
      simp only [map_apply, Fintype.sum_prod_type, closeTest, decide_eq_true_eq, prod_apply,
        mul_sum, mul_ite, mul_zero, C]
    _ ≤ ∑ a, p a * (4 * s) := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (row a) (p.nonneg a)
    _ = 4 * s := by rw [← sum_mul, sum_mass, one_mul]

end
end Erdos101.EntropySplit.Law
