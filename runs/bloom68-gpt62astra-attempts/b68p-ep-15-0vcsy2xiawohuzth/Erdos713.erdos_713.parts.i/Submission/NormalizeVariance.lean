import Submission.NormalizeSharp

/-! # The variance at the sharp coefficient -/
namespace E713.Normalize
open Finset SimpleGraph Filter Topology
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

lemma variance_nonneg (G : SimpleGraph V) : 0 ≤ variance G :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma variance_eq (G : SimpleGraph V) : variance G = (∑ u, (G.degree u : ℝ)^2) -
    8 * Real.sqrt (Fintype.card V) * ec G + 4 * (Fintype.card V : ℝ)^2 := by
  let s := Real.sqrt (Fintype.card V)
  have ss : s^2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  have term (u : V) : ((G.degree u : ℝ) - 2*s)^2 =
      (G.degree u : ℝ)^2 - (4*s)*(G.degree u : ℝ) + 4 * (Fintype.card V : ℝ) := by
    nlinarith only [ss]
  change (∑ u, ((G.degree u : ℝ) - 2*s)^2) = _ - 8*s*ec G + _
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_deg, sum_const, card_univ,
    nsmul_eq_mul]
  ring

/-- The normalized upper bound tends to zero when the edge ratio tends to
one and the normalized layout error tends to zero. -/
theorem variance_ratio_le {G : SimpleGraph V} (L : Layout G) (hn : 0 < Fintype.card V) :
    let n := Fintype.card V
    let z := ec G / size32 n
    variance G / (n : ℝ)^2 ≤ 8 * (1 + (layoutErr L : ℝ) / (n : ℝ)^2) - 4*z^2 - 8*z + 4 := by
  let n : ℝ := Fintype.card V
  let s := Real.sqrt n
  let z := ec G / (n*s)
  let t := (layoutErr L : ℝ) / n^2
  have np : 0 < n := Nat.cast_pos.mpr hn
  have sp : 0 < s := Real.sqrt_pos.mpr np
  have ss : s^2 = n := Real.sq_sqrt np.le
  have ez : ec G = z*(n*s) := (div_mul_cancel₀ _ (mul_pos np sp).ne').symm
  have et : (layoutErr L : ℝ) = t*n^2 := (div_mul_cancel₀ _ (sq_pos_of_pos np).ne').symm
  have edgeTerm : (2 * ec G)^2 / n = 4*z^2*n^2 := calc
    _ = 4*z^2*n*s^2 := by rw [ez]; field_simp; ring
    _ = _ := by rw [ss]; ring
  have cross : 8*s*ec G = 8*z*n^2 := calc
    _ = 8*z*n*s^2 := by rw [ez]; ring
    _ = _ := by rw [ss]; ring
  have hm : (∑ u, (G.degree u : ℝ)^2) + (2 * ec G)^2/n ≤ 8*(n^2+layoutErr L) := moment_bound L
  rw [edgeTerm,et] at hm
  change variance G / n^2 ≤ 8*(1+t)-4*z^2-8*z+4
  apply (div_le_iff₀ (sq_pos_of_pos np)).mpr
  have hv : variance G = (∑ u, (G.degree u : ℝ)^2) - 8*s*ec G + 4*n^2 := variance_eq G
  rw [hv,cross]
  linarith only [hm]

/-- A near-extremal layout sequence is almost regular in mean square,
without a uniform maximum-degree assumption. -/
theorem variance_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {G : ∀ i, SimpleGraph (Fin (n i))} (L : ∀ i, Layout (G i)) (e : EdgeLimit n G)
    (err : Tendsto (fun i => (layoutErr (L i) : ℝ)/(n i : ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun i => variance (G i)/(n i : ℝ)^2) atTop (𝓝 0) := by
  let z (i : ℕ) := ec (G i) / size32 (n i)
  let t (i : ℕ) := (layoutErr (L i) : ℝ) / (n i : ℝ)^2
  have hz : Tendsto z atTop (𝓝 1) := e
  have ht : Tendsto t atTop (𝓝 0) := err
  have lim : Tendsto (fun i => 8*(1+t i)-4*(z i)^2-8*z i+4) atTop
      (𝓝 (8*(1+(0:ℝ))-4*(1:ℝ)^2-8*1+4)) :=
    (((tendsto_const_nhds.mul (tendsto_const_nhds.add ht)).sub (tendsto_const_nhds.mul (hz.pow 2))).sub
      (tendsto_const_nhds.mul hz)).add tendsto_const_nhds
  norm_num at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun i => div_nonneg (variance_nonneg _) (sq_nonneg _)
  · filter_upwards [hn.eventually_gt_atTop 0] with i hi
    simpa only [Fintype.card_fin] using variance_ratio_le (L i) (by simpa only [Fintype.card_fin] using hi)

end
end E713.Normalize
