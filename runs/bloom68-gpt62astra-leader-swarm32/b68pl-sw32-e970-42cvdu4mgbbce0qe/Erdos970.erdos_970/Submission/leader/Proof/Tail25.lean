import Submission.Proof.Abel25

/-! Secondary saving on the critical Jacobsthal prime tail. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Real Finset Filter Set
open scoped Classical Topology BigOperators
namespace Tail25
open Abel25

def I (β y:ℝ) := integralBand (1/2+y) (1+β*y)

private lemma i0 (β:ℝ) : I β 0 = log 2 := by
  norm_num [I,integralBand]
  rw [←log_div (x:=2/3) (y:=1/3) (by norm_num) (by norm_num)]; norm_num

private lemma i_deriv (β:ℝ) : HasDerivAt (I β) (4-β*(log 2+1/2)) 0 := by
  let b (y:ℝ) := 1/2+y
  let D (y:ℝ) := 1+β*y
  let n (y:ℝ) := log (b y)-log (D y-b y)-(log (1/3)-log (D y-1/3))
  have hb : HasDerivAt b 1 0 := (hasDerivAt_id (0:ℝ)).const_add _
  have hD : HasDerivAt D β 0 := by simpa [D] using (((hasDerivAt_id (0:ℝ)).const_mul β).const_add 1)
  have hn := (((hb.log (by norm_num [b])).sub ((hD.sub hb).log (by norm_num [D,b]))).sub
    (((hD.sub_const (1/3)).log (by norm_num [D])).const_sub (log (1/3))))
  have hnn : HasDerivAt n (4-β/2) 0 := by
    convert! hn using 1
    · dsimp [b,D]; ring_nf
  have hn0 : n 0 = log 2 := by simpa [I,integralBand,n,b,D] using i0 β
  convert! hnn.div hD (by norm_num [D]) using 1
  · rw [hn0];dsimp [D];ring

/-- If the boosted reciprocal-log denominator beats the one-split threshold,
the sum of the prices of *any* selected macroscopic prime band has a genuine
saving of order `log L/L` relative to `log 2`. -/
theorem price_saving (β:ℝ) (hβ:4 < β*(log 2+1/2)) :
    ∃ η > (0:ℝ), ∀ᶠ L:ℝ in atTop, ∀P:Finset ℕ,
      (∀p∈P,p.Prime ∧ 1/3 ≤ log p/L ∧ log p/L ≤ 1/2+log L/L) →
      ∑p∈P,(p:ℝ)⁻¹/(1+β*(log L/L)-log p/L) ≤ log 2-η*(log L/L) := by
  obtain ⟨K,hK,h⟩ := weighted_band
  let η := (β*(log 2+1/2)-4)/4
  have hη : 0<η := by dsimp [η];linarith
  have hb : 0<β := by by_contra! hb;nlinarith [mul_nonpos_of_nonpos_of_nonneg hb (by linarith [log_two_gt_d9]: 0 ≤ log 2+1/2)]
  let y (L:ℝ) := log L/L
  have hy : Tendsto y atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hy' : Tendsto y atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hy, by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
    exact show y L≠0 from (div_pos (log_pos hL) (by linarith)).ne'⟩
  have hs := ((i_deriv β).tendsto_slope.comp hy').eventually_lt_const (show 4-β*(log 2+1/2)< -(2*η) by dsimp [η];linarith)
  refine ⟨η,hη,?_⟩
  filter_upwards [hs,hy.eventually_lt_const (by norm_num : (0:ℝ)<1/4),eventually_ge_atTop (12:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (K/η)] with L hs hys hL hLK
  intro P hP
  have hYpos : 0<y L := div_pos (log_pos (by linarith)) (by linarith)
  have hs' : (I β (y L)-log 2)/(y L)< -(2*η) := by simpa only [Function.comp_apply,slope_def_field,i0,sub_zero] using hs
  have hi := (div_lt_iff₀ hYpos).mp hs'
  have hKerr : K/L ≤ η*y L := by
    dsimp [y];rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ (by linarith)
    linarith only [(div_le_iff₀ hη).mp hLK]
  have hp := h L (1/2+y L) (1+β*y L) P hL (by linarith) (by linarith) (by nlinarith) hP
  change ∑ p∈P,(p:ℝ)⁻¹/(1+β*y L-log p/L) ≤ I β (y L)+K/L at hp
  linarith only [hp,hi,hKerr]

#print axioms price_saving
end Tail25
