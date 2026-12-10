import Submission.E713.LatinInput
import Submission.E713.FrameEstimate

/-! # Extracting an asymptotically full, intercalate-rich square

`E713.extract_frames` works on the full sequence. Its index size can be chosen
as `⌈√|V|⌉`; no subsequence, degree regularity, or freeness assumption on the
double cover is required.
-/
namespace E713
open SimpleGraph Filter Finset
open scoped Classical Topology
open E713.Frame

private theorem deficit_tendsto {V : ℕ → Type*} [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hr : Tendsto (fun i => rate (G i)) atTop (𝓝 1))
    (hq : Tendsto (fun i => scale (V i)) atTop atTop) :
    Tendsto (fun i => deficit (G i)) atTop (𝓝 0) := by
  simpa only [deficit,mul_one,sub_self,add_zero] using
    ((tendsto_const_nhds (x := (2:ℝ))).sub (hr.const_mul 2)).add (hr.div_atTop hq)

/-- Near equality for ordinary linear simple graphs omitting `D` produces
padded row and column permutations at the square-root scale. -/
theorem extract_frames (V : ℕ → Type*) [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (lin : ∀ i, Linear (G i)) (free : ∀ i, D.Free (G i))
    (hr : Tendsto (fun i => rate (G i)) atTop (𝓝 1)) :
    ∃ (h : ℕ → ℕ) (L : ∀ i, LatinInput (h i)),
      Tendsto (fun i => (h i : ℝ) / Real.sqrt (Fintype.card (V i))) atTop (𝓝 1) ∧
      Tendsto (fun i => (L i).cellErr) atTop (𝓝 0) ∧
      Tendsto (fun i => (L i).swapErr) atTop (𝓝 0) := by
  let q (i : ℕ) := scale (V i)
  let h (i : ℕ) := ⌈q i⌉₊
  have mq : Tendsto (fun i => mass (V i)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have qq : Tendsto q atTop atTop := Real.tendsto_sqrt_atTop.comp mq
  have cap_ge (i) : q i ≤ (h i : ℝ) := Nat.le_ceil _
  have hh : Tendsto (fun i => (h i : ℝ)) atTop atTop := tendsto_atTop_mono cap_ge qq
  have ratio : Tendsto (fun i => (h i : ℝ)/q i) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun i => 1+1/q i) atTop (𝓝 1) by simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add (qq.const_div_atTop 1))
    · filter_upwards [qq.eventually_gt_atTop 0] with i hi
      exact (one_le_div hi).mpr (cap_ge i)
    · filter_upwards [qq.eventually_gt_atTop 0] with i hi
      have he : (h i : ℝ) ≤ q i + 1 := (Nat.ceil_lt_add_one (scale_nonneg (V := V i))).le
      simpa only [add_div,div_self hi.ne'] using div_le_div_of_nonneg_right he hi.le
  let B (i) := trim (G i) (h i)
  have retained : Tendsto (fun i => rate (B i)) atTop (𝓝 1) := by
    have lo := hr.sub ((deficit_tendsto hr qq).sqrt.const_mul 2)
    simp only [Real.sqrt_zero,mul_zero,sub_zero] at lo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hr
    · filter_upwards [mq.eventually_gt_atTop 0] with i hm
      exact trim_rate_lower (G i) (lin i) hm (cap_ge i)
    · exact Eventually.of_forall fun i => trim_rate_upper (G i) (h i)
  choose L hL using fun i => finite_square (B i) (trim_linear (G i) (lin i) _) (trim_free (G i) (free i) _)
    (trim_cap (G i) _) (cap_ge i)
  have invRatio : Tendsto (fun i => q i/(h i : ℝ)) atTop (𝓝 1) := by simpa only [inv_div,inv_one] using ratio.inv₀ one_ne_zero
  have upper : Tendsto (fun i => errorBound (B i) (h i)) atTop (𝓝 0) := by
    simpa only [errorBound,one_pow,sub_self,add_zero,mul_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (invRatio.pow 6)).add (((deficit_tendsto retained qq).add (hh.const_div_atTop 1)).const_mul 142)
  refine ⟨h,L,ratio,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · exact Eventually.of_forall fun i => by dsimp only [LatinInput.cellErr]; positivity
    · filter_upwards [mq.eventually_gt_atTop 0] with i hi using (hL i hi).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · exact Eventually.of_forall fun i => by dsimp only [LatinInput.swapErr]; positivity
    · filter_upwards [mq.eventually_gt_atTop 0] with i hi using (hL i hi).2

end E713
