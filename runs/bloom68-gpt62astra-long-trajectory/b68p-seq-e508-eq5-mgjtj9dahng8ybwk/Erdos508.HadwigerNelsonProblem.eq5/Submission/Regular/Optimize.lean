import Submission.Regular.Extract
import Submission.Regular.Pass
import Submission.Regular.Pixels
import Submission.Regular.Selector

/-! # Existence of spatial minimizers

Extract a feasible weak limit along a minimizing sequence. The score of its
mask is the infimum by the `L¹` test `w`; rounding the masks gives a spatial
coloring with no larger score. The same extraction and rounding, starting from
measurable pixels, give the first spatial partition without any bans.
-/

namespace Erdos508.Regular
open MeasureTheory Set Filter Topology

private theorem feasible_subsequence (R : Rim) (V : Bans) (hV : ∀ i, MeasurableSet (V i))
    (c : ℕ → Coloring) (hc : ∀ n, Measurable (c n)) (hall : ∀ n, ∀ᵐ x : ℂ, x ∉ V (c n x))
    (herr : ∀ N, Tendsto (fun n => R.err (c n) N) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ F : Masks, Feasible R V F ∧ Weak (fun n => bit (c (s n))) F := by
  obtain ⟨s, hs, F, hF, hW⟩ := extract_masks c hc
  exact ⟨s, hs, F, feasible_of_weak R V hV (fun n => c (s n)) (fun n => hc (s n))
    (fun n => hall (s n)) F hF hW (fun N => (herr N).comp hs.tendsto_atTop), hW⟩

private theorem spatial_err_zero {R : Rim} {V : Bans} {c : Coloring} (hc : Spatial R V c) (N : ℕ) :
    R.err c N = 0 := by
  unfold Rim.err
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hc.proper] with x hx
  exact integral_eq_zero_of_ae (hx.mono fun d hd => if_neg hd)

private theorem weighted_bit_nonneg {w : ℂ → ℝ} (hp : ∀ᵐ x : ℂ, 0 < w x) (c : Coloring) (a : Name) :
    0 ≤ᵐ[volume] fun x => w x * bit c a x :=
  hp.mono fun x hx => mul_nonneg hx.le (by unfold bit; split <;> norm_num)

/-- Whenever there is a spatial coloring respecting the open bans, there is
one minimizing the weighted cost of the distinguished name. -/
theorem exists_minimizes (R : Rim) (V : Bans) (hV : ∀ i, IsOpen (V i)) (w : ℂ → ℝ)
    (hw : Integrable w) (hp : ∀ᵐ x : ℂ, 0 < w x) (a : Name) (hc : ∃ c, Spatial R V c) :
    ∃ c, Minimizes R V w a c := by
  let S : Set ℝ := {y | ∃ b : Coloring, Spatial R V b ∧ cost w b a = y}
  obtain ⟨b₀, hb₀⟩ := hc
  have hS : S.Nonempty := ⟨_, b₀, hb₀, rfl⟩
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, _, rfl⟩
    exact integral_nonneg_of_ae (weighted_bit_nonneg hp b a)
  obtain ⟨v, -, hv, hm⟩ := exists_seq_tendsto_sInf hS hB
  choose b hb heq using hm
  have herr (n N : ℕ) := spatial_err_zero (hb n) N
  obtain ⟨s, hs, F, hF, hW⟩ := feasible_subsequence R V (fun i => (hV i).measurableSet) b
    (fun n => (hb n).meas) (fun n => (hb n).allowed) (fun N => by
      simp only [herr]; exact tendsto_const_nhds)
  have hlim : (∫ x : ℂ, w x * F a x) = sInf S := by
    have hweak : Tendsto (fun n => cost w (b (s n)) a) atTop (𝓝 (∫ x : ℂ, w x * F a x)) := hW a w hw
    exact tendsto_nhds_unique hweak (by simpa only [heq, Function.comp_def] using hv.comp hs.tendsto_atTop)
  obtain ⟨c, hc, hbit⟩ := hF.exists_spatial_bit_le a
  have hi : Integrable (fun x => w x * F a x) := hw.mul_bdd (hF.meas a).aestronglyMeasurable <|
    .of_forall fun x => (Real.norm_of_nonneg (hF.bounds a x).1).trans_le (hF.bounds a x).2
  refine ⟨c, hc, fun b' hb' => ?_⟩
  calc
    cost w c a ≤ ∫ x : ℂ, w x * F a x := integral_mono_of_nonneg (weighted_bit_nonneg hp c a) hi <|
      (hp.and hbit).mono fun _ h => mul_le_mul_of_nonneg_left h.2 h.1.le
    _ = sInf S := hlim
    _ ≤ cost w b' a := csInf_le hB ⟨b', hb', rfl⟩

/-- A pointwise proper coloring, not assumed measurable, yields a spatial
coloring with empty bans. -/
theorem exists_initial (R : Rim) (c : Coloring) (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) :
    ∃ f, Spatial R (fun _ => ∅) f := by
  obtain ⟨f, mf, herr⟩ := exists_measurable_pixels c hc R
  obtain ⟨_, _, F, hF, _⟩ := feasible_subsequence R (fun _ => ∅) (fun _ => MeasurableSet.empty)
    f mf (fun _ => .of_forall fun _ => by simp) herr
  obtain ⟨g, hg, -⟩ := hF.exists_spatial_bit_le 0
  exact ⟨g, hg⟩

end Erdos508.Regular
