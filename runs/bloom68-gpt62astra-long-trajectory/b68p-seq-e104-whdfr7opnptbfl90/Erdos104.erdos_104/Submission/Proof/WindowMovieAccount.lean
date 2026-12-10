import Mathlib

/-! Uniform choice of the short-window width and sampling tail. All constants
precede the scale `t`. The estimates below do not assume positive density. -/
namespace Research104.WindowMovie
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 800000

theorem buy {η : ℝ} (ep : 0<η) {U : ℕ} (up : 1≤U) : ∃ B : ℕ,1<B ∧ 8*(U:ℝ)≤η*B ∧ 2*Real.exp (-(B:ℝ))≤η/2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8*(U:ℝ)/η)
  let B := k+2
  have bp : 0<(B:ℝ) := by dsimp [B]; positivity
  have ub : 8*(U:ℝ)≤η*B := by have H := (div_lt_iff₀ ep).mp hk; dsimp [B]; push_cast; nlinarith only [H,ep]
  have h := Real.add_one_le_exp (B:ℝ); have be : (B:ℝ)≤Real.exp (B:ℝ) := by linarith
  refine ⟨B,by dsimp [B]; omega,ub,?_⟩; rw [Real.exp_neg]
  have small : (Real.exp (B:ℝ))⁻¹≤(B:ℝ)⁻¹ := inv_anti₀ bp be
  apply (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤2)).trans
  rw [←div_eq_mul_inv,div_le_iff₀ bp]; have u : (1:ℝ)≤U := by exact_mod_cast up
  nlinarith only [u,ub]

def pay (B U : ℕ) := 1000*(B+1)*U

/-- Consolidation of the physical ledger, stated homogeneously in the
complex base and at the actual pin scale. -/
theorem account {η t r B W U n N S E P I m bins vis tail : ℝ}
    (tp : 0<t) (rp : 1≤r) (bp : 0<B) (up : 1≤U) (np : 1≤n) (nt : n=t*r) 
    (ηB : 8*U≤η*B) (et : 2*tail≤η/2) (tailp : 0≤tail)
    (_wp : 0≤W) (width : W≤t/B+1) (N0 : 0≤N) (names : N≤2*n) (starts : S≤B*U*r)
    (E0 : 0≤E) (cuts : E≤U*r) (pairs : P≤U*n^2) (seams : I≤U*r^2) (marks : m≤n^2)
    (mass : m≤bins+2*W*N*E+4*P/t+2*m*tail+4*S) (visits : vis≤4*(S*(N+1)+3*P/t+36*I*t)) :
    m≤bins+η*n^2+(1000*(B+1)*U)*n*r ∧ vis≤(1000*(B+1)*U)*n*r := by
  have r0 := (by linarith only [rp] : 0≤r); have u0 := (by linarith only [up] : 0≤U); have n0 := (by linarith only [np] : 0≤n)
  have pb : P/t≤U*n*r := (div_le_iff₀ tp).mpr (pairs.trans_eq (by rw [nt]; ring))
  have ib : I*t≤U*n*r := (mul_le_mul_of_nonneg_right seams tp.le).trans_eq (by rw [nt]; ring)
  have sb : S≤B*U*n*r := starts.trans (by nlinarith only [mul_nonneg (mul_nonneg bp.le u0) (mul_nonneg (sub_nonneg.mpr np) r0)])
  have sv : S*(N+1)≤3*B*U*n*r := (mul_le_mul starts (show N+1≤3*n by linarith only [np,names]) (by linarith only [N0]) (by positivity)).trans_eq (by ring)
  have tailb : 2*m*tail≤η/2*n^2 := by nlinarith only [mul_le_mul_of_nonneg_right marks tailp,mul_le_mul_of_nonneg_right et (sq_nonneg n)]
  have buy' : 4*U/B≤η/2 := (div_le_iff₀ bp).mpr (by linarith only [ηB])
  have bill : 2*W*N*E ≤ η/2*n^2+4*U*n*r := calc
    _ ≤ 2*(t/B+1)*(2*n)*(U*r) := by gcongr
    _ = (4*U/B)*n^2+4*U*n*r := by rw [nt]; ring
    _ ≤ _ := by gcongr
  have un := mul_nonneg u0 (mul_nonneg n0 r0); have bun := mul_nonneg bp.le un
  rw [mul_div_assoc] at mass visits
  constructor
  · nlinarith only [mass,bill,pb,tailb,sb,un,bun]
  · nlinarith only [visits,sv,pb,ib,un,bun]
end
end Research104.WindowMovie
