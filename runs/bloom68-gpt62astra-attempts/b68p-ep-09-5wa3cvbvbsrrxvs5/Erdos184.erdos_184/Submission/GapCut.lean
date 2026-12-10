import Submission.Interfaces

/-! Ordered edge counts and the numerical budget at a power-gap cut. -/
namespace EG.Gap
open Finset

/-- On the full vertex set, `links` counts both orientations of each edge. -/
theorem links_univ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    PacketCut.links G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  unfold PacketCut.links
  rw [SimpleGraph.interedges_def, univ_product_univ]
  exact_mod_cast G.two_mul_card_edgeFinset.symm

/-- All the `Contract` budget tests from a single pair of cut scales. Here
`R` is the reciprocal of the cut density; the boundary uses its 16th power. -/
theorem cut_budget {n b M R : ℝ} (hR : 10^9 ≤ R) (hn : 0 ≤ n) (hM : 0 ≤ M)
    (hbn : n ≤ b*R) (hbig : (4*R)^100 ≤ b) (hbill : 2*M ≤ (1/R)^16*n^2) :
    let s := b*(1/R)/2
    10^6 ≤ s ∧ s ≤ b ∧ 10^6 * (10*b/s+10) * (M+s) ≤ s^2 ∧ b^(0.99 : ℝ) ≤ 3*s/4 := by
  have r1 : 1 ≤ R := by linarith only [hR]
  have rp : 0 < R := zero_lt_one.trans_le r1
  have bp : 0 < b := (pow_pos (by positivity : 0 < 4*R) 100).trans_le hbig
  dsimp only
  rw [show b*(1/R)/2 = b/(2*R) by field_simp]
  have r3 : R^3 ≤ b := calc
    R^3 ≤ (4*R)^3 := by gcongr; linarith only [rp]
    _ ≤ (4*R)^100 := pow_le_pow_right₀ (by linarith only [r1]) (by decide)
    _ ≤ b := hbig
  have pay : 120000000 * R^2 ≤ b := calc
    _ ≤ R * R^2 := by gcongr; linarith only [hR]
    _ = R^3 := by ring
    _ ≤ b := r3
  have bdry : M*R^4 ≤ b^2 := by
    apply le_of_mul_le_mul_right (a := R^2) _ (by positivity)
    calc
      M*R^4*R^2 = M*R^6 := by ring
      _ ≤ (2*M)*R^16 := mul_le_mul (by linarith only [hM]) (pow_le_pow_right₀ r1 (by decide))
        (by positivity) (by positivity)
      _ ≤ ((1/R)^16*n^2)*R^16 := mul_le_mul_of_nonneg_right hbill (by positivity)
      _ = n^2 := by field_simp
      _ ≤ (b*R)^2 := pow_le_pow_left₀ hn hbn _
      _ = b^2*R^2 := mul_pow ..
  have payM : 240000000*(M*R^3) ≤ b^2 := calc
    _ ≤ R*(M*R^3) := by gcongr; linarith only [hR]
    _ = M*R^4 := by ring
    _ ≤ b^2 := bdry
  refine ⟨(le_div_iff₀ (by positivity)).2 ?_, (div_le_iff₀ (by positivity)).2 ?_, ?_, ?_⟩
  · have h : R ≤ R^2 := by simpa using pow_le_pow_right₀ r1 (show 1 ≤ 2 by decide)
    linarith only [h, pay, rp]
  · nlinarith only [mul_le_mul_of_nonneg_left r1 bp.le, bp]
  · have len : 10*b/(b/(2*R))+10 = 20*R+10 := by field_simp; ring
    rw [len]
    calc
      _ ≤ 10^6*(30*R)*(M+b/(2*R)) := by gcongr; linarith only [r1]
      _ ≤ (b/(2*R))^2 := by
        rw [div_pow, le_div_iff₀ (by positivity),
          show 10^6*(30*R)*(M+b/(2*R))*(2*R)^2 =
            120000000*(M*R^3)+60000000*b*R^2 by field_simp; ring]
        nlinarith only [payM, mul_le_mul_of_nonneg_left pay bp.le]
  · have hroot : 4*R ≤ b^(0.01 : ℝ) := calc
      _ = ((4*R)^100)^(0.01 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
      _ ≤ b^(0.01 : ℝ) := Real.rpow_le_rpow (by positivity) hbig (by norm_num)
    have h := mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg bp.le (0.99 : ℝ))
    rw [← Real.rpow_add bp, show (0.99:ℝ)+0.01=1 by norm_num, Real.rpow_one] at h
    calc
      _ ≤ b/(4*R) := (le_div_iff₀ (by positivity)).2 h
      _ ≤ 3*(b/(2*R))/4 := by field_simp; linarith only [bp]

end EG.Gap
