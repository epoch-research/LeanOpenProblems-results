import Submission.GData4

/-! Transfer enclosures and identities of integer coefficient rows to planar geometry. -/
namespace G4
open E97Cert
noncomputable def lin (a : I → ℤ) (z : I → ℝ) : ℝ := ∑ j, (a j : ℝ) * z j

theorem nearLin {z : I → ℝ} (h : ∀ i, |z i - (C i : ℝ) / 2^96| ≤ (1:ℝ)/2^48)
    (a : I → ℤ) (v : ℤ) (hn : (∑ j, |a j|) ≤ 4) (hc : (∑ j, a j * C j) = v) :
    |(2:ℝ)^96 * lin a z - (v:ℝ)| ≤ 4 * 2^48 := by
  have hw (i : I) : |(2:ℝ)^96*z i - C i| ≤ (2:ℝ)^48 := by
    calc
      _ = |(2:ℝ)^96| * |z i - C i / 2^96| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |(2:ℝ)^96| * ((1:ℝ)/2^48) := by gcongr; exact h i
      _ = _ := by norm_num
  have hsum : (2:ℝ)^96 * lin a z - (v:ℝ) = ∑ j, (a j : ℝ)*((2:ℝ)^96*z j - C j) := by
    rw [← hc]; unfold lin; push_cast; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hsum]
  calc
    _ ≤ ∑ j, |(a j : ℝ)*((2:ℝ)^96*z j - C j)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j, |(a j : ℝ)| *(2:ℝ)^48 := by
      apply Finset.sum_le_sum; intro j _; rw [abs_mul]; gcongr; exact hw j
    _ = (∑ j, |(a j : ℝ)|)*(2:ℝ)^48 := (Finset.sum_mul ..).symm
    _ ≤ _ := by gcongr; exact_mod_cast hn

theorem linCombo (p q h l : I → ℤ) (a b : ℤ) (z : I → ℝ)
    (ht : ∀ j, 2*(p j-q j) = a*h j+b*l j) :
    2*(lin p z - lin q z) = (a:ℝ) * lin h z + (b:ℝ) * lin l z := by
  unfold lin
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  have eq : 2*((p j:ℝ)-q j) = (a:ℝ)*h j + (b:ℝ)*l j := by exact_mod_cast ht j
  linear_combination z j * eq

theorem rotateForm (x y s t : ℝ) (a b c d : ℤ)
    (hx : 2*x = a*s+b*t) (hy : 2*y = c*s+d*t)
    (h1 : a^2+3*c^2=4) (h2:b^2+3*d^2=12) (h3:a*b+3*c*d=0)
    (hr : s^2+3*t^2=4) : x^2+3*y^2=4 := by
  have e1 : (a:ℝ)^2+3*(c:ℝ)^2=4 := by exact_mod_cast h1
  have e2 : (b:ℝ)^2+3*(d:ℝ)^2=12 := by exact_mod_cast h2
  have e3 : (a:ℝ)*b+3*(c:ℝ)*d=0 := by exact_mod_cast h3
  calc
    _ = ((2*x)^2+3*(2*y)^2)/4 := by ring
    _ = (((a:ℝ)^2+3*(c:ℝ)^2)*s^2 + ((b:ℝ)^2+3*(d:ℝ)^2)*t^2 + 2*((a:ℝ)*b+3*(c:ℝ)*d)*s*t)/4 := by rw [hx,hy];ring
    _ = _ := by rw [e1,e2,e3]; linarith

/-- Strict support follows even when each unscaled coordinate varies by its full box width. -/
theorem strictSupport {x y : Site → ℝ}
    (hx : ∀ j, |(2:ℝ)^96*x j-CX j| ≤ 4*2^48) (hy : ∀ j, |(2:ℝ)^96*y j-CY j| ≤ 4*2^48)
    (i j : Site) (hg : (|NX i| +|NY i|)*8*2^48 < NX i*(CX i-CX j)+ NY i*(CY i-CY j)) :
    (NX i:ℝ)*x j + (NY i:ℝ)*y j < (NX i:ℝ)*x i + (NY i:ℝ)*y i := by
  let D := (2:ℝ)^96
  let B := 4*(2:ℝ)^48
  let u : ℝ := NX i
  let v : ℝ := NY i
  have er (k : Site) : |u*(D*x k-CX k)+v*(D*y k-CY k)| ≤ (|u| +|v|)*B := by
    calc
      _ ≤ |u| *|D*x k-CX k| + |v| *|D*y k-CY k| := by simpa only [abs_mul] using abs_add_le (u*(D*x k-CX k)) (v*(D*y k-CY k))
      _ ≤ |u| *B+|v| *B := by gcongr <;> first | exact hx k | exact hy k
      _ = _ := by ring
  have g : 2*(|u| +|v|)*B < u*(CX i-CX j)+v*(CY i-CY j) := by
    have h : (|(NX i:ℝ)| +|(NY i:ℝ)|)*8*2^48 < (NX i:ℝ)*((CX i:ℝ)-CX j)+(NY i:ℝ)*((CY i:ℝ)-CY j) := by exact_mod_cast hg
    dsimp [B,u,v]; linarith only [h]
  change u*x j+v*y j < u*x i+v*y i
  apply (mul_lt_mul_iff_right₀ (by dsimp [D]; positivity : 0 < D)).mp
  linarith only [(abs_le.mp (er i)).1, (abs_le.mp (er j)).2, g]
end G4
