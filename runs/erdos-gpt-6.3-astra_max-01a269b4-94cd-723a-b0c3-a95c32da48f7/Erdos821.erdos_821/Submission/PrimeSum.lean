import Submission.RangeI
import Submission.Rough
import Submission.Vaughan

/-! Combining the Type I and Type II bounds by Vaughan's identity and partial summation. -/
namespace E821.Frame
open Finset Real
open scoped ArithmeticFunction Classical
variable {a : Frame} {D : Finset ℕ}

private lemma mainCoeff_bound (d e : ℕ) : |mainCoeff d e| ≤ 1 := by
  unfold mainCoeff
  split
  · exact mu_le d
  · simp

private lemma mainCoeff_light (a : Frame) : a.Light mainCoeff :=
  fun d _ e _ => (mainCoeff_bound d e).trans (one_le_pow₀ a.moments.pos)

private lemma mangoldt_bound {n : ℕ} (hn : n ≤ a.X) : |Λ n| ≤ a.K := by
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact ArithmeticFunction.vonMangoldt_le_log.trans (a.log_le (hn.trans a.x8))

private lemma subCoeff_light (a : Frame) : a.Light subCoeff := by
  intro d hd e he
  obtain ⟨hd₀, hd⟩ := mem_Icc.mp hd
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (Nat.one_le_cast.mpr hd₀)
  rw [subCoeff]
  calc
    _ ≤ |mainCoeff d e * Real.log d| + |mu d * Λ e| := abs_add_le ..
    _ ≤ (a.K:ℝ) + a.K := by
      rw [abs_mul, abs_mul, abs_of_nonneg hlog]
      exact add_le_add ((mul_le_of_le_one_left hlog (mainCoeff_bound d e)).trans
        (a.log_le (hd.trans (a.ux'.trans a.x8))))
        ((mul_le_of_le_one_left (abs_nonneg _) (mu_le d)).trans
          (mangoldt_bound ((mem_Icc.mp he).2.trans a.ux')))
    _ ≤ _ := by
      rw [← two_mul, sq]
      exact mul_le_mul_of_nonneg_right a.k2 a.kr.le

private lemma fit_mangoldt (a : Frame) : a.fit (fun n => Λ n) := by
  intro n hn
  obtain ⟨hu, hx⟩ := mem_Ioc.mp hn
  exact (mangoldt_bound hx).trans (le_mul_of_one_le_right a.kr.le (tau_one_le (a.upos.trans hu)))

private lemma fit_muLow (a : Frame) : a.fit a.muLow := by
  intro n hn
  exact (a.muLow_bound n (a.upos.trans (mem_Ioc.mp hn).1)).trans
    (le_mul_of_one_le_left (tau_nonneg _) a.moments.pos)

/-- On the patch Vaughan's identity has two light terms and a bilinear remainder. -/
private lemma primeSum_eq :
    a.primeSum D =
      (∑ n ∈ a.zone, Real.log n * (a.mask n * a.light mainCoeff n * a.delta D n)) -
      a.lightSum D subCoeff (a.X/16) a.X - a.wide D (fun n => Λ n) a.muLow := by
  rw [primeSum, ← rest_wide, patch, sum_filter, sum_filter, zone, lightSum,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  by_cases h : rough a.Y n
  · simp only [mask, if_pos h, one_mul, a.vaughan n (a.zone_u hn)]
    ring
  · simp [mask, h]

/-- Write each weight as its initial value plus its increments, then sum by tails. -/
private lemma sum_Ico_tails (u v : ℕ) (g f : ℕ → ℝ) :
    (∑ n ∈ Ico u v, g n * f n) =
      g u * (∑ n ∈ Ico u v, f n) +
      ∑ s ∈ Ico u v, (g (s+1) - g s) * ∑ n ∈ Ico (s+1) v, f n := by
  have hg {n : ℕ} (hn : n ∈ Ico u v) :
      g n = g u + ∑ s ∈ Ico u v, if s < n then g (s+1) - g s else 0 := by
    rw [← sum_filter, Ico_filter_lt_of_le_right (mem_Ico.mp hn).2.le,
      sum_Ico_sub g (mem_Ico.mp hn).1, add_sub_cancel]
  calc
    _ = ∑ n ∈ Ico u v, (g u * f n +
        ∑ s ∈ Ico u v, if s < n then (g (s+1) - g s) * f n else 0) := by
      refine sum_congr rfl fun n hn => ?_
      rw [hg hn, add_mul, sum_mul]
      simp only [ite_mul, zero_mul]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      simp_rw [Nat.lt_iff_add_one_le]
      rw [← sum_filter, Ico_filter_le_of_left_le (Nat.le_succ_of_le (mem_Ico.mp hs).1), mul_sum]

/-- Abel summation costs at most `log v` for a uniform bound on the tails. -/
private lemma log_Ico_bound {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) (f : ℕ → ℝ) {B : ℝ}
    (h : ∀ w, u ≤ w → w ≤ v → |∑ n ∈ Ico w v, f n| ≤ B) :
    |∑ n ∈ Ico u v, Real.log n * f n| ≤ Real.log v * B := by
  let L (n : ℕ) := Real.log n
  change |∑ n ∈ Ico u v, L n * f n| ≤ L v * B
  rw [sum_Ico_tails]
  calc
    _ ≤ L u * B + ∑ s ∈ Ico u v, (L (s+1) - L s) * B := by
      refine (abs_add_le ..).trans (add_le_add ?_ ((abs_sum_le_sum_abs ..).trans ?_))
      · have h₀ : 0 ≤ L u := Real.log_natCast_nonneg u
        rw [abs_mul, abs_of_nonneg h₀]
        exact mul_le_mul_of_nonneg_left (h u le_rfl huv) h₀
      refine sum_le_sum fun s hs => ?_
      obtain ⟨h₁, h₂⟩ := mem_Ico.mp hs
      have hd : 0 ≤ L (s+1) - L s := sub_nonneg.mpr
        (Real.log_le_log (Nat.cast_pos.mpr (hu.trans_le h₁)) (Nat.cast_le.mpr (Nat.le_succ s)))
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (h (s+1) (Nat.le_succ_of_le h₁) h₂) hd
    _ = _ := by rw [← sum_mul, ← add_mul, sum_Ico_sub L huv, add_sub_cancel]

/-- Type I on subintervals and the global Type II estimate control the prime sum. -/
theorem prime_sum (a : Frame) (D : Finset ℕ)
    (hI : ∀ F : ℕ → ℕ → ℝ, a.Light F → ∀ u v : ℕ, a.X/16 ≤ u → u ≤ v → v ≤ a.X →
      |a.lightSum D F u v| ≤ (a.X:ℝ)/a.K^1000)
    (hII : ∀ α β : ℕ → ℝ, a.fit α → a.fit β → |a.wide D α β| ≤ (a.X:ℝ)/a.K^200) :
    |a.primeSum D| ≤ (a.X:ℝ)/a.K^100 := by
  have hk := a.kr
  have hx := a.xpos
  have hu := Nat.div_le_self a.X 16
  have hlog := log_Ico_bound (Nat.zero_lt_of_lt a.u_small) hu
    (fun n => a.mask n * a.light mainCoeff n * a.delta D n)
    (fun w hw hw' => hI _ (mainCoeff_light a) w a.X hw hw' le_rfl)
  have hsub := hI _ (subCoeff_light a) (a.X/16) a.X le_rfl hu le_rfl
  have hwide := hII _ _ (fit_mangoldt a) (fit_muLow a)
  have hb : 0 ≤ (a.X:ℝ)/a.K^1000 := by positivity
  have hm := hlog.trans (mul_le_mul_of_nonneg_right a.logX hb)
  have hs := hsub.trans (le_mul_of_one_le_left hb a.moments.pos)
  rw [primeSum_eq]
  refine le_trans (b := 2 * ((a.X:ℝ)/a.K^200)) ?_ (by grow [a.k2])
  rw [two_mul]
  refine (abs_sub ..).trans (add_le_add ?_ hwide)
  refine (abs_sub ..).trans ((add_le_add hm hs).trans ?_)
  rw [← two_mul]
  grow [a.k2]

end E821.Frame
