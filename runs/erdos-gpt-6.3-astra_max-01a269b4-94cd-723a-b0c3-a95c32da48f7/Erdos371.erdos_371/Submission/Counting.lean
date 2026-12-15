import Submission.Joint

/-!
# Counting the increasing pairs

`W X t` counts increasing pairs with the larger value at most `t`, with
normalization `1/X`. On a strip where `F` increases by `d`, the inner and
outer rectangle bounds approximate the increment of `W` by the increment
of `F²/2`, with error at most `d²/2` plus twice the rectangular discrepancy.

There are no ties, so the discrepancy also bounds the jumps of `F`. This
lets us take steps in `F` comparable to the square root of the discrepancy.
-/

noncomputable section
namespace ET.Pairs
open Finset Filter
open scoped Topology

def rise (n : ℕ) : ℝ := if n.maxPrimeFac < (n+1).maxPrimeFac then 1 else 0

def W (X t : ℕ) := avg X fun n ↦ rise n * smooth t (n+1)

lemma no_tie {n : ℕ} (hn : 0 < n) : n.maxPrimeFac ≠ (n+1).maxPrimeFac := by
  intro he
  have hd : (n+1).maxPrimeFac ∣ n := he ▸ Nat.maxPrimeFac_dvd (n := n)
  have hd₁ : (n+1).maxPrimeFac ∣ 1 := (Nat.dvd_add_iff_right hd).mpr Nat.maxPrimeFac_dvd
  exact ((Nat.one_lt_maxPrimeFac_iff (n+1)).mpr (by omega)).ne' (Nat.dvd_one.mp hd₁)

lemma smooth_zero {n : ℕ} (hn : 0 < n) : smooth 0 n = 0 :=
  if_neg (Nat.pos_of_dvd_of_pos Nat.maxPrimeFac_dvd hn).not_ge

/-- The joint mass of the singleton `(s+1,s+1)` is zero. -/
lemma diagonal (X s : ℕ) :
    J X (s+1) (s+1) - J X s (s+1) = J X (s+1) s - J X s s := by
  unfold J corr
  rw [← avg_sub, ← avg_sub]
  apply avg_congr
  intro n hn
  have hne := no_tie (mem_Ioc.mp hn).1
  unfold smooth
  split_ifs <;> first | ring1 | omega

lemma strip (X : ℕ) {s t : ℕ} (hst : s ≤ t) :
    J X s t - J X s s ≤ W X t - W X s ∧ W X t - W X s ≤ J X t t - J X t s := by
  have point (n : ℕ) :
      smooth s n * (smooth t (n+1) - smooth s (n+1)) ≤
        rise n * (smooth t (n+1) - smooth s (n+1)) ∧
      rise n * (smooth t (n+1) - smooth s (n+1)) ≤
        smooth t n * (smooth t (n+1) - smooth s (n+1)) := by
    by_cases hs : (n+1).maxPrimeFac ≤ s
    · simp [smooth, hs, hs.trans hst]
    by_cases ht : (n+1).maxPrimeFac ≤ t
    · simp only [smooth, if_pos ht, if_neg hs, sub_zero, mul_one, rise]
      constructor <;> split_ifs <;> first | norm_num; done | omega
    · simp [smooth, hs, ht]
  unfold W J corr
  simp only [← avg_sub, ← mul_sub]
  exact ⟨avg_mono fun n _ ↦ (point n).1, avg_mono fun n _ ↦ (point n).2⟩

variable {X : ℕ} {η : ℝ}

/-- Uniform two-dimensional error `η²` implies a one-dimensional jump bound `2η`. -/
lemma jump (hη : 0 < η) (h : ∀ y z, |J X y z - F X y * F X z| ≤ η^2) (s : ℕ) :
    F X (s+1) - F X s ≤ 2*η := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [diagonal X s, (abs_le.mp (h (s+1) (s+1))).1, (abs_le.mp (h s s)).1,
    (abs_le.mp (h s (s+1))).2, (abs_le.mp (h (s+1) s)).2]

lemma increment (h : ∀ y z, |J X y z - F X y * F X z| ≤ η^2) {s t : ℕ} (hst : s ≤ t) :
    |(W X t - (F X t)^2/2) - (W X s - (F X s)^2/2)| ≤ (F X t - F X s)^2/2 + 2*η^2 := by
  obtain ⟨hl, hu⟩ := strip X hst
  rw [abs_le]
  constructor
  · linarith only [hl, (abs_le.mp (h s t)).1, (abs_le.mp (h s s)).2]
  · linarith only [hu, (abs_le.mp (h t t)).2, (abs_le.mp (h t s)).1]

/-- Sum the errors, working backwards in steps of CDF mass between `η` and `3η`,
with at most one smaller step at the beginning. -/
lemma triangle (hX : 0 < X) (hη : 0 < η) (h : ∀ y z, |J X y z - F X y * F X z| ≤ η^2)
    (t : ℕ) : |W X t - (F X t)^2/2| ≤ 4*η * F X t + 2*η^2 := by
  have hf : F X 0 = 0 := (avg_congr (X := X) (f := smooth 0) (g := fun _ ↦ 0)
    (fun _ hn ↦ smooth_zero (mem_Ioc.mp hn).1)).trans (avg_const hX 0)
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases lt_or_ge (F X t) η with ht | ht
    · have hw : W X 0 = 0 := by
        refine Eq.trans (avg_congr ?_) (avg_const hX 0)
        intro n _
        rw [smooth_zero (Nat.succ_pos n), mul_zero]
      have hi := increment h (Nat.zero_le t)
      rw [hf, hw, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, sub_zero, sub_zero] at hi
      linarith only [hi, mul_le_mul_of_nonneg_right ht.le (F_nn X t), sq_nonneg (F X t)]
    let P := fun k : ℕ ↦ F X k ≤ F X t - η
    let s := Nat.findGreatest P t
    have hs : F X s ≤ F X t - η :=
      Nat.findGreatest_spec (P := P) (Nat.zero_le t) (by dsimp [P]; rw [hf]; exact sub_nonneg.mpr ht)
    have hst : s < t := lt_of_le_of_ne (Nat.findGreatest_le t) (by
      intro he; rw [he] at hs; linarith only [hs, hη])
    have hs' : F X t - η < F X (s+1) :=
      lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self s) hst)
    have hlo : η ≤ F X t - F X s := by linarith only [hs]
    have hhi : F X t - F X s ≤ 3*η := by linarith only [hs', jump hη h s]
    have hstep : (F X t - F X s)^2/2 + 2*η^2 ≤ 4*η * (F X t - F X s) := by
      linarith only [mul_le_mul_of_nonneg_left hhi (hη.le.trans hlo),
        mul_le_mul_of_nonneg_left hlo hη.le, sq_nonneg η]
    have hi := (increment h hst.le).trans hstep
    have hu := abs_sub_le (W X t - (F X t)^2/2) (W X s - (F X s)^2/2) 0
    rw [sub_zero, sub_zero] at hu
    linarith only [hu, hi, ih s hst]

/-- Count all the increasing pairs, in the averaging convention `(0,X]`. -/
theorem rise_limit : Tendsto (fun X ↦ avg X rise) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := min 1 (ε/7)
  have hη : 0 < η := by dsimp [η]; positivity
  have he' : 4*η + 2*η^2 < ε := by
    have hle : η ≤ 1 := min_le_left _ _
    have hle' : η ≤ ε/7 := min_le_right _ _
    linarith only [hle', hη, mul_le_mul_of_nonneg_left hle hη.le]
  filter_upwards [eventually_gt_atTop (0:ℕ), joint_all (sq_pos_of_pos hη)] with X hx h
  have hf : F X (X+1) = 1 := by
    refine Eq.trans (avg_congr ?_) (avg_const hx 1)
    intro n hn
    exact if_pos (Nat.maxPrimeFac_le.trans ((mem_Ioc.mp hn).2.trans (Nat.le_succ X)))
  have hw : W X (X+1) = avg X rise := by
    apply avg_congr
    intro n hn
    rw [smooth, if_pos (Nat.maxPrimeFac_le.trans (Nat.succ_le_succ (mem_Ioc.mp hn).2)), mul_one]
  have ht := triangle hx hη h (X+1)
  rw [hw, hf, one_pow, mul_one] at ht
  rw [Real.dist_eq]
  exact ht.trans_lt he'

/-- Changing from `(0,X]` to the interval `[0,X)` used for natural density. -/
lemma endpoint (X : ℕ) :
    dist (avg X rise)
      ({n | Nat.maxPrimeFac (n+1) > Nat.maxPrimeFac n}.partialDensity Set.univ X) ≤ 2 / X := by
  let f := fun n : ℕ ↦ rise (n-1)
  have he : {n | Nat.maxPrimeFac (n+1) > Nat.maxPrimeFac n}.partialDensity Set.univ X = avg X f := by
    have hset : {n | Nat.maxPrimeFac (n+1) > Nat.maxPrimeFac n} ∩ Set.Iio X =
        ↑((range X).filter fun n ↦ n.maxPrimeFac < (n+1).maxPrimeFac) := by
      ext n
      simp [and_comm, gt_iff_lt]
    rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, hset, Set.ncard_coe_finset,
      Set.ncard_Iio_nat, PD.avg_range]
    simp only [f, Nat.add_sub_cancel, rise, sum_boole]
  have hf : OneBounded f := by intro n; unfold f rise; split <;> simp
  rw [he, Real.dist_eq]
  simpa [f] using SW.shift_bound hf X 1

end ET.Pairs
