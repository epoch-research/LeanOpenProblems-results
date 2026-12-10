import Submission.Proof.Work11.PoolFold
import Submission.Proof.Work32.MarkerScale
import Submission.Proof.W31.Paths

/-! Finite error folding on the occupied marker boxes. The retained estimate is on the
**signed sum over markers at one `(k,d,h)`**; only the discarded error is charged per pair. -/

namespace MarkerFold32
open Finset Real MarkerBox32

/-- Use every passed product (including `1`) at the box's minus-state root. -/
noncomputable def products (X H : ℝ) (k : Tag) : Finset ℕ :=
  (Pass31.State.mk (level X H k) (cutoff k) false).pathProducts

noncomputable def box (X H : ℝ) (k : Tag) : PoolFold11.Box :=
  ⟨edge k.1, edge k.2, level X H k, products X H k⟩

theorem pathProducts_subset_Icc {s : Pass31.State} (h1 : 1 ≤ s.E) :
    s.pathProducts ⊆ Icc 1 ⌊s.E⌋₊ := by
  intro d hd
  obtain ⟨ps, hps, rfl⟩ := mem_image.mp hd
  have hp := Pass31.mem_paths.mp hps
  exact mem_Icc.mpr ⟨hp.prod_pos, Nat.le_floor (hp.prod_le h1)⟩

theorem box_atLevel {X H : ℝ} (hX : 0 ≤ X) (hH : 0 ≤ H) (k : Tag)
    (h1 : 1 ≤ level X H k) : (box X H k).AtLevel (X * H ^ (1 / 100 : ℝ)) := by
  have hp : (0 : ℝ) < edge k.1 := Nat.cast_pos.mpr (edge_pos _)
  have hq : (0 : ℝ) < edge k.2 := Nat.cast_pos.mpr (edge_pos _)
  refine ⟨hp, hq, ?_, pathProducts_subset_Icc (s := ⟨level X H k, cutoff k, false⟩) h1⟩
  change X * H ^ (1 / 100 : ℝ) / (4 * (edge k.1 : ℝ) * edge k.2) ≤
    X * H ^ (1 / 100 : ℝ) / ((edge k.1 : ℝ) * edge k.2)
  exact div_le_div_of_nonneg_left (mul_nonneg hX (rpow_nonneg hH _)) (mul_pos hp hq)
    (by nlinarith only [mul_pos hp hq])

/-- The root product is admissible on every occupied tag, without a separate lower
height hypothesis on `log H`: the two upper marker bands use only `0.56 * log X`. -/
theorem one_le_level {I J : Finset ℕ} {X H : ℝ} (hX : 0 < X) (hL : 1000 ≤ log X)
    (hH : 1 ≤ H) (hI : ∀ p ∈ I, TopBand X p) (hJ : ∀ q ∈ J, LowBand X q)
    {k : Tag} (hk : k ∈ tags I J) : 1 ≤ level X H k := by
  have lim := tag_limits hX hL hI hJ hk
  have hp : (0 : ℝ) < edge k.1 := Nat.cast_pos.mpr (edge_pos _)
  have hq : (0 : ℝ) < edge k.2 := Nat.cast_pos.mpr (edge_pos _)
  have ht := log_le_log hp lim.topHi.le
  have hu := log_le_log hq lim.lowHi.le
  rw [log_rpow hX] at ht hu
  rw [level, le_div_iff₀ (by positivity), one_mul]
  apply le_trans ?_ (le_mul_of_one_le_right hX.le (one_le_rpow hH (by norm_num)))
  apply (log_le_log_iff (by positivity) hX).mp
  rw [log_mul (by positivity) hq.ne', log_mul (by norm_num) hp.ne']
  linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4), hL, ht, hu]

/-- Unit side-count constants: cleaning deletes terms from an integral half-open dyad. -/
theorem pair_count_le {I J : Finset ℕ} (hI : ∀ p ∈ I, p ≠ 0) (hJ : ∀ q ∈ J, q ≠ 0)
    (k : Tag) (d : ℕ) :
    ∑ _p ∈ fiber I k.1, ((clean J k.2 d).card : ℝ) ≤ (edge k.1 : ℝ) * edge k.2 :=
  PoolFold11.pair_count_le_of_side_counts _ (fun _ ↦ clean J k.2 d)
    (Nat.cast_le.mpr (card_fiber_le hI _)) (Nat.cast_nonneg _)
    (fun _ _ ↦ Nat.cast_le.mpr (card_clean_le hJ _ _))

/-- Pool the actual marker supports before taking any norm. -/
def pairSum {E : Type*} [AddCommMonoid E] (I J : Finset ℕ) (k : Tag) (d : ℕ)
    (f : ℕ → ℕ → E) : E := ∑ p ∈ fiber I k.1, ∑ q ∈ clean J k.2 d, f p q

/-- Exact signed reindexing, including the scalar weight and the product mask. -/
theorem weightedFold_pairSum {K E : Type*} [AddCommMonoid E] [DistribSMul K E]
    (I J : Finset ℕ) (X H : ℝ) (w : Tag → ℕ → K) (f : Tag → ℕ → ℕ → ℕ → E) :
    PoolFold11.weightedFold (tags I J) (box X H) w (fun k d ↦ pairSum I J k d (f k d)) =
      ∑ p ∈ I, ∑ q ∈ J, ∑ d ∈ products X H (tag p q) with ¬ q ∣ d,
        w (tag p q) d • f (tag p q) d p q := by
  simpa only [PoolFold11.weightedFold, PoolFold11.pool, box, pairSum, Finset.smul_sum] using
    ungroup_clean I J (products X H) (fun k d p q ↦ w k d • f k d p q)

/-- The retained modes may be pooled first or expanded inside each explicit pair term. -/
theorem weightedFold_eq_pairs {K E : Type*} [AddCommMonoid E] [DistribSMul K E]
    (I J : Finset ℕ) (X H : ℝ) (w : Tag → ℕ → K) (freq : Tag → ℕ → Finset ℤ)
    (A : Tag → ℕ → ℤ → ℕ → ℕ → E) (e : Tag → ℕ → ℕ → ℕ → E) :
    PoolFold11.weightedFold (tags I J) (box X H) w (fun k d ↦
      (∑ h ∈ freq k d, pairSum I J k d (A k d h)) + pairSum I J k d (e k d)) =
      ∑ p ∈ I, ∑ q ∈ J, ∑ d ∈ products X H (tag p q) with ¬ q ∣ d,
        w (tag p q) d • ((∑ h ∈ freq (tag p q) d, A (tag p q) d h p q) + e (tag p q) d p q) := by
  rw [← weightedFold_pairSum I J X H w (fun k d p q ↦
    (∑ h ∈ freq k d, A k d h p q) + e k d p q)]
  apply congrArg (PoolFold11.weightedFold (tags I J) (box X H) w)
  funext k d
  simp only [pairSum, sum_add_distrib]
  apply congrArg (· + _)
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

section Error
variable {K E : Type*} [NormedField K] [SeminormedAddCommGroup E] [NormedSpace K E]
variable (I J : Finset ℕ) {X H Cw CW : ℝ} {j : ℕ}
    (w : Tag → ℕ → K) (freq : Tag → ℕ → Finset ℤ)
    (hj : 6 ≤ j) (hX : 0 < X) (hL : 1000 ≤ log X) (hH : 1 ≤ H)
    (hcap : H ≤ X ^ (1 / 1000 : ℝ)) (hI : ∀ p ∈ I, TopBand X p) (hJ : ∀ q ∈ J, LowBand X q)
    (hw₀ : 0 ≤ Cw) (hW : 0 ≤ CW)
    (hw : ∀ k ∈ tags I J, ∀ d ∈ products X H k, ‖w k d‖ ≤ 1)
    (hfreq : ∀ k ∈ tags I J, ∀ d ∈ products X H k, ∀ h ∈ freq k d,
      h ≠ 0 ∧ |(h : ℝ)| ≤ H ^ (1 / 50 : ℝ) * log X)
include hj hX hL hH hcap hI hJ hw₀ hW hw hfreq

/-- Direct finite folding with `Cb = 9`, `Cp = Cq = 1`. `a k d h` denotes one
already marker-pooled amplitude; no sum over `d`, `k` or `h` occurs in `ha`. -/
theorem pooled_error_le (a : Tag → ℕ → ℤ → E) (e : Tag → ℕ → ℕ → ℕ → E)
    (ha : ∀ k ∈ tags I J, ∀ d ∈ products X H k, ∀ h ∈ freq k d, ‖a k d h‖ ≤
      Cw * edge k.1 * edge k.2 * (1 / |(h : ℝ)|) * H ^ (-(1 / 100) : ℝ) * (log X) ^ (-8 : ℝ))
    (he : ∀ k ∈ tags I J, ∀ d ∈ products X H k, ∀ p ∈ fiber I k.1, ∀ q ∈ clean J k.2 d,
      ‖e k d p q‖ ≤ CW / (1 + H ^ (1 / 100 : ℝ) * log X) ^ j) :
    ‖PoolFold11.weightedFold (tags I J) (box X H) w (fun k d ↦
      (∑ h ∈ freq k d, a k d h) + pairSum I J k d (e k d))‖ ≤
      9 * (3 * Cw + CW) * X / (log X) ^ 4 := by
  have hX2 : 2 ≤ X := by linarith only [log_le_sub_one_of_pos hX, hL]
  have hX1 := one_le_two.trans hX2
  have hI0 (p) (hp : p ∈ I) : p ≠ 0 :=
    Nat.cast_ne_zero.mp ((rpow_pos_of_pos hX _).trans_le (hI p hp).1).ne'
  have hJ0 (q) (hq : q ∈ J) : q ≠ 0 :=
    Nat.cast_ne_zero.mp ((rpow_pos_of_pos hX _).trans_le (hJ q hq).1).ne'
  have hT := tags_card_log_sq (by linarith only [hL]) hX1
    (fun p hp ↦ (hI p hp).2.le.trans (rpow_le_self_of_one_le hX1 (by norm_num)))
    (fun q hq ↦ (hJ q hq).2.le.trans (rpow_le_self_of_one_le hX1 (by norm_num)))
  simpa only [one_mul, pairSum] using PoolFold11.pooled_error_le (tags I J) (box X H) w freq a
    (fun k _ ↦ fiber I k.1) (fun k d _ ↦ clean J k.2 d) e (Cb := 9) (Cp := 1) (Cq := 1)
    hj hX2 rfl (by linarith only [hL]) hH hcap hw₀ zero_le_one zero_le_one hW hT
    (fun k hk ↦ box_atLevel hX.le (zero_le_one.trans hH) k (one_le_level hX hL hH hI hJ hk))
    hw hfreq ha (fun k _ d _ ↦ by simpa only [one_mul, box] using pair_count_le hI0 hJ0 k d) he

/-- Pair-indexed caller: the only error estimates are on the actual pooled kernel at
one `(k,d,h)` and the discarded allowance at one `(k,d,p,q)`. -/
theorem pair_error_le (A : Tag → ℕ → ℤ → ℕ → ℕ → E) (e : Tag → ℕ → ℕ → ℕ → E)
    (ha : ∀ k ∈ tags I J, ∀ d ∈ products X H k, ∀ h ∈ freq k d, ‖pairSum I J k d (A k d h)‖ ≤
      Cw * edge k.1 * edge k.2 * (1 / |(h : ℝ)|) * H ^ (-(1 / 100) : ℝ) * (log X) ^ (-8 : ℝ))
    (he : ∀ k ∈ tags I J, ∀ d ∈ products X H k, ∀ p ∈ fiber I k.1, ∀ q ∈ clean J k.2 d,
      ‖e k d p q‖ ≤ CW / (1 + H ^ (1 / 100 : ℝ) * log X) ^ j) :
    ‖∑ p ∈ I, ∑ q ∈ J, ∑ d ∈ products X H (tag p q) with ¬ q ∣ d,
      w (tag p q) d • ((∑ h ∈ freq (tag p q) d, A (tag p q) d h p q) + e (tag p q) d p q)‖ ≤
      9 * (3 * Cw + CW) * X / (log X) ^ 4 := by
  rw [← weightedFold_eq_pairs I J X H w freq A e]
  exact pooled_error_le I J w freq hj hX hL hH hcap hI hJ hw₀ hW hw hfreq
    (fun k d h ↦ pairSum I J k d (A k d h)) e ha he

end Error
end MarkerFold32
