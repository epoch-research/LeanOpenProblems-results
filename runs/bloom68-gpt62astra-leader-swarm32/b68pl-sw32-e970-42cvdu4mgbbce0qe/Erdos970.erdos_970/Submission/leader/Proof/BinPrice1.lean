import FormalConjecturesUtil
import Submission.Proof.RadLower10

/-! Exact lattice convolution for two rough Selberg coefficient arms and the gcd.
The grid has `m` subdivisions per unit; the first rough nonunit lies above `2m`.
The same quartic envelope holds for every `m` after a shift of four mesh widths. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace BinPrice1
open Finset PowerSeries
noncomputable section

/-- Envelope for the gcd measure. The atom is a genuine unit, hence has mass one. -/
def gcdCell (L b : ℕ) : ℝ := (if b = 0 then 1 else 0) + if L ≤ b then (L:ℝ)⁻¹ else 0

/-- Cumulative small-factor mass in the coefficient at an endpoint in bin `i`. -/
def coefCell (L i : ℕ) : ℝ := 1 + if L ≤ i then (i+1-L : ℕ) / (L:ℝ) else 0

/-- The quartic rough boundary envelope. -/
def rho (t : ℝ) : ℝ := t + 3/4 * (max (t-2) 0)^2 + 1/8 * (max (t-4) 0)^3
  + 1/192 * (max (t-6) 0)^4

private def geom : PowerSeries ℝ := mk (1 : ℕ → ℝ)
private def J (L : ℕ) : PowerSeries ℝ := 1 + C (L:ℝ)⁻¹ * (geom * X^L)
private def F (L : ℕ) : PowerSeries ℝ := geom * J L
private def term (L j : ℕ) : PowerSeries ℝ := C ((L:ℝ)⁻¹^j) * (geom^(j+2)*X^(L*j))

private lemma coeff_geom (s : ℕ) : coeff s geom = 1 := by simp [geom]
private lemma coeff_geom_pow (s j : ℕ) : coeff s (geom^(j+1)) = ((j+s).choose j:ℝ) := by
  rw [geom,mk_one_pow_eq_mk_choose_add,coeff_mk]

private lemma coeff_J (L b : ℕ) : coeff b (J L) = gcdCell L b := by
  simp only [J,map_add,coeff_one,coeff_C_mul,coeff_mul_X_pow',coeff_geom,gcdCell]
  split_ifs <;> simp

private lemma coeff_F (L i : ℕ) : coeff i (F L) = coefCell L i := by
  have h : F L = geom + C (L:ℝ)⁻¹*(geom^2 * X^L) := by unfold F J; ring
  rw [h,map_add,coeff_geom,coeff_C_mul,coeff_mul_X_pow',coefCell]
  by_cases h' : L ≤ i
  · rw [if_pos h',if_pos h',coeff_geom_pow (j:=1)]
    rw [Nat.choose_one_right,div_eq_inv_mul]
    congr 3; omega
  · simp [h']

private lemma expand (L : ℕ) :
    F L^2 * J L = term L 0 + C 3*term L 1 + C 3*term L 2 + term L 3 := by
  simp only [F,J,term,map_pow,Nat.mul_zero,Nat.zero_add,Nat.one_add,Nat.reduceAdd,
    pow_zero,map_one,one_mul,mul_one,map_ofNat]
  norm_num; ring

private lemma coeff_term (L j s : ℕ) : coeff s (term L j) =
    (L:ℝ)⁻¹^j * if L*j ≤ s then ((j+1+(s-L*j)).choose (j+1):ℝ) else 0 := by
  simp only [term,coeff_C_mul,coeff_mul_X_pow',coeff_geom_pow]

/-- Finite convolution over the ordered gcd depth `b` and arm depths `i,s-b-i`. -/
def conv (L s : ℕ) : ℝ := ∑ b ∈ range (s+1), gcdCell L b *
    ∑ i ∈ range (s-b+1), coefCell L i * coefCell L (s-b-i)

private lemma coeff_eq (L s : ℕ) : conv L s = coeff s (F L^2 * J L) := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_J,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_F,conv]

/-- Exact shell price: there are `j+1` freely split units of depth after the `j`
nonunits from the two residual arms and the common gcd. -/
theorem conv_eq (L s : ℕ) : conv L s = ∑ j ∈ range 4, (Nat.choose 3 j:ℝ) * (L:ℝ)⁻¹^j *
    (if L*j ≤ s then ((j+1+(s-L*j)).choose (j+1):ℝ) else 0) := by
  rw [coeff_eq,expand]
  simp only [map_add,coeff_C_mul,coeff_term]
  norm_num [sum_range_succ,Nat.choose]; ring

private lemma bound_term (m j s : ℕ) (hm : 0 < m) (hj : j ≤ 3) :
    coeff s (term (2*m) j) ≤
      (m:ℝ) * (1/2)^j / (j+1).factorial * (max (((s:ℝ)+4)/m-2*j) 0)^(j+1) := by
  rw [coeff_term]
  by_cases h : 2*m*j ≤ s
  · rw [if_pos h]
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    let u : ℝ := max (((s:ℝ)+4)/m-2*j) 0
    have hu : 0 ≤ u := le_max_right ..
    have hdiv : (s:ℝ)+4-2*j*m ≤ m*u := by
      have := mul_le_mul_of_nonneg_right (le_max_left (((s:ℝ)+4)/m-2*j) 0) hm'.le
      dsimp only [u]; calc
        _ = (((s:ℝ)+4)/m-2*j) * m := by field_simp
        _ ≤ _ := this.trans_eq (mul_comm ..)
    have hi : ((j+1+(s-2*m*j):ℕ):ℝ) ≤ m * u := by
      push_cast [Nat.cast_sub h]; have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
      linarith [mul_comm (2*(j:ℝ)) (m:ℝ),show 2*(m:ℝ)*j = 2*j*m by ring]
    calc
      _ ≤ ((2*m:ℕ):ℝ)⁻¹^j * ((j+1+(s-2*m*j):ℕ):ℝ)^(j+1)/(j+1).factorial := by
        rw [mul_div_assoc]; gcongr; exact Nat.choose_le_pow_div ..
      _ ≤ ((2*m:ℕ):ℝ)⁻¹^j * (m*u)^(j+1)/(j+1).factorial := by gcongr
      _ = _ := by
        change _ = (m:ℝ) * (1/2)^j / (j+1).factorial * u^(j+1)
        push_cast; rw [mul_pow (m:ℝ),pow_succ (m:ℝ)]
        rw [mul_inv_rev,mul_pow,inv_pow,inv_pow,div_pow,one_pow]; field_simp
  · rw [if_neg h,mul_zero]; apply mul_nonneg (by positivity)
    exact pow_nonneg (le_max_right ..) _

theorem conv_le (m s : ℕ) (hm : 0 < m) : conv (2*m) s ≤ (m:ℝ)*rho (((s:ℝ)+4)/m) := by
  rw [coeff_eq,expand]
  simp only [map_add,coeff_C_mul]
  have h0 := bound_term m 0 s hm (by decide)
  have h1 := bound_term m 1 s hm (by decide)
  have h2 := bound_term m 2 s hm (by decide)
  have h3 := bound_term m 3 s hm (by decide)
  generalize hT : ((s:ℝ)+4)/m = t at h0 h1 h2 h3 ⊢
  have ht : 0 ≤ t := by rw [←hT]; positivity
  norm_num [max_eq_left ht] at h0 h1 h2 h3
  unfold rho; linarith

end
end BinPrice1
