import Submission.Estimate
import Submission.InvData
/-! Statistics of one chain with no masks, and the test at the forbidden residue. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators

/-- Dyadic band containing a prime. -/
def slot (i : SP) := Nat.log 2 i.p

theorem slot_bounds (i : SP) : 2^(slot i) ≤ i.p ∧ i.p < 2^(slot i + 1) :=
  ⟨Nat.pow_log_le_self 2 i.prime.ne_zero, Nat.lt_pow_succ_log_self (by decide) i.p⟩

theorem Band.slot_eq {j : ℕ} {I : Finset SP} (hI : Band j I) {i : SP} (hi : i ∈ I) : slot i = j :=
  Nat.log_eq_of_pow_le_of_lt_pow (hI i hi).1 (hI i hi).2

namespace Start

/-- Number of bits contributed by this coordinate. -/
def price (l : ℕ) (z : Path) (D : Pref) (i : SP) : ℝ :=
  𝔼 t ∈ times l, (Real.log (((part l z clear (D i) t).card:ℝ) /
    (part l z clear (insert i (D i)) t).card) / Real.log 2)

/-- Mean mass of predictions on atoms of density at most 2^b. -/
def light (b l : ℕ) (z : Path) (D : Pref) (i : SP) : ℝ :=
  𝔼 t ∈ times l, (1 - heavy b (predict l z clear D i t))

/-- A summable weighting of transport costs on ordinary dyadic levels. -/
def budget (l : ℕ) (g : Pred) (i : SP) : ℝ :=
  ∑ u ∈ range l, ((3:ℝ)/4)^u * cost l (u+1) g i

/-- The initial test on the forbidden residue; outside the band, cap its value. -/
def dot (j : ℕ) : Tests (j+1) := fun i ↦
  { val := fun x ↦ if x = 0 then min (i.p:ℝ) (E (j+1)) else 0
    lo := by intro x; split <;> positivity
    hi := by intro x; rw [Int.natCast_add_one]; split; exact min_le_right ..; exact E_nonneg _
    mass := by simp }

variable {K j h b l u : ℕ} {I : Finset SP} {i : SP} {z : Path} {M : Mask}

theorem light_le (b l : ℕ) (z : Path) (D : Pref) (i : SP) : light b l z D i ≤ 1 := by
  refine expect_le (times_ne l) fun t ht ↦ ?_
  exact sub_le_self _ (heavy_nn b (predict_good l z clear D i t ht).1)

theorem light_nn (b l : ℕ) (z : Path) (D : Pref) (i : SP) : 0 ≤ light b l z D i := by
  refine expect_nonneg fun t ht ↦ ?_
  have hg := predict_good l z clear D i t ht
  exact sub_nonneg.mpr ((heavy_le b hg.1).trans hg.2)

theorem budget_nn (l : ℕ) (g : Pred) (i : SP) : 0 ≤ budget l g i :=
  sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (cost_nn ..)

theorem dot_mass (hI : Band j I) (hi : I.Nonempty) : mass I (dot j) = 1 := by
  refine (expect_congr rfl (g:=fun _ ↦ (1:ℝ)) fun i h ↦ ?_).trans (expect_const hi _)
  have hp : 0 < (i.p:ℝ) := Nat.cast_pos.mpr i.prime.pos
  simp [Test.mean, dot, min_eq_left (hI.hi h), hp.ne']

theorem dot_score (hI : Band j I) (av : Avoid (2^(j+1)) (2^l) z) :
    score I l z (dot j) clear = 0 := by
  unfold score; apply expect_eq_zero; intro i hi; apply expect_eq_zero; intro t ht
  simp [dot, pos, av i (hI i hi).2.le t (times_mem.mp ht)]

/-- Trimming the prediction cannot produce a translation-average above the cap. -/
theorem waste_heavy (c : ℕ) (f : Test i b) {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) :
    waste c f v ≤ heavy c v := by
  have hp : 0 < (i.p:ℝ) := Nat.cast_pos.mpr i.prime.pos
  have hm (a : F i) : mix (trim c v) f a ≤ E c := by
    have hcap (x : F i) : trim c v x ≤ E c / i.p := by
      rw [le_div_iff₀ hp, mul_comm, trim]
      split
      · simp
      · rename_i he; exact le_of_not_gt he
    refine le_trans (sum_le_sum (g:=fun x ↦ E c / i.p * f (x+a)) fun x _ ↦
      mul_le_mul_of_nonneg_right (hcap x) (f.lo _)) ?_
    rw [← mul_sum,shift_sum]
    exact (mul_le_mul_of_nonneg_left f.mass (by positivity)).trans (div_mul_cancel₀ _ hp.ne').le
  refine (waste_trim c c f hv).trans ?_
  simp [waste, max_eq_right (sub_nonpos.mpr (hm _))]

/-- Spacing limits the value of any translated dot test on a short block. -/
theorem dot_small (sc : Scale K j h) (w : Walk K (2^l) z) (hp : 2^j ≤ i.p)
    (hu : u ≤ l) (hs : 2*u+2*h+2 ≤ j) {t : ℕ} (ht : t ∈ times l) (x : F i) :
    (𝔼 s ∈ blk u t, dot j i (x + pos z i s)) ≤ E ((j:ℤ)+1-u) := by
  have he (s : ℕ) (h1 : s ∈ blk u t) (v : ℕ) (h2 : v ∈ blk u t)
      (h3 : x + pos z i s = 0) (h4 : x + pos z i v = 0) : s = v := by
    have hd := blk_dist (show s ∈ blk u v by rwa [blk_eq h2])
    exact walk_spacing sc w hp (blk_times hu ht h1) (blk_times hu ht h2) hs hd.le
      (add_left_cancel (h3.trans h4.symm))
  have hc : ((blk u t).filter fun s ↦ x + pos z i s = 0).card ≤ 1 := by
    refine card_le_one.mpr fun s hs v hv ↦ ?_
    exact he s (mem_filter.mp hs).1 v (mem_filter.mp hv).1 (mem_filter.mp hs).2 (mem_filter.mp hv).2
  rw [expect_eq_sum_div_card, blk_card, E_natCast, ← E_div]
  refine div_le_div_of_nonneg_right ?_ (E_nonneg _)
  simp only [dot, ← sum_filter, sum_const, nsmul_eq_mul]
  exact (mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)).trans (min_le_right ..)
end Start
end Moat
