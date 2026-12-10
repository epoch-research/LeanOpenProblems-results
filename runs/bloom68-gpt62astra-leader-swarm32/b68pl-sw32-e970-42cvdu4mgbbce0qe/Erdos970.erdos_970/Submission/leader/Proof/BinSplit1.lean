import Submission.Proof.BinKernel1
import Submission.Proof.GridPrice1

/-! A single finite inequality for the 500-bin one-third split. Explicit inputs:
actual short-row discrepancy away from excluded pairs, natural long-arm density,
rough small-factor prices, and the coarse model's first and exponential moments. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace BinSplit1
open Finset KernelCoeff1 BinKernel1 Frontier1 MaskedBins1 BinPrice1 GridPrice1 SelMass1
open scoped Classical
noncomputable section

/-- For an actual congruence row inside an interval of length `H`, including
square-root and last-slot rounding, the fine grid uses only four slack cells. -/
theorem row_grid (b R H : ℕ) (hb : 4 ≤ b) (hR : 0 < R)
    (hH : R^2 ≤ H ∧ H < (R+1)^2) (v : ℕ × ℕ)
    (hd : 0 < v.1) (hdR : v.1 ≤ R) (he : 0 < v.2) (heR : v.2 ≤ R) (n : ℕ)
    (hn : H/lcmOf v ≤ n ∧ n ≤ H/lcmOf v+1) :
    b^(level b R v) ≤ n ∧ n ≤ b^(level b R v+4) := by
  have h := scale b R (by omega) v hd hdR he heR
  have hl : 0 < lcmOf v := Nat.lcm_pos hd he
  refine ⟨((Nat.le_div_iff_mul_le hl).mpr (h.1.trans hH.1)).trans hn.1,?_⟩
  have hh : H < b^(level b R v+4)*lcmOf v := by
    calc
      _ < (R+1)^2 := hH.2
      _ ≤ (2*R)^2 := by gcongr; omega
      _ = 4*R^2 := by ring
      _ ≤ b*(b^(level b R v+3)*lcmOf v) := Nat.mul_le_mul hb h.2.le
      _ = _ := by rw [show level b R v+4 = (level b R v+3)+1 by omega,pow_succ]; ring
  exact hn.2.trans (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hl).mpr hh))

/-- Leaving the last coarse cell of `[0,1)` unmodified allows for all four
logarithmic endpoint slacks of `row_grid`. -/
theorem clipped_safe {s N : ℕ} (hN : 100 ≤ N) (h : s/N < 499) :
    s+4 < 500*N := by
  have h' := (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mp h
  omega

/-- The total contribution of *actual* selected lcm rows to the square, with
explicit finite normalized coefficient .539. No independent-arm or Möbius sign
assumption; all missing pairs remain as an actual signed remainder. -/
theorem actual (Z : Finset ℤ) (P Gcds : Finset ℕ) (b R W N K : ℕ) (S : Finset (ℕ×ℕ))
    (A Q U M E : ℝ) (D : ℕ → ℝ) (hb : 1 < b) (hN : 100 ≤ N) (hK : 499 ≤ K) (hW : 0 < W)
    (hP : ∀ p ∈ P,Nat.Prime p) (hrough : ∀ p ∈ P, W < p)
    (hA0 : 0 ≤ A) (hQ0 : 0 ≤ Q) (hU0 : 0 ≤ U) (hE : 0 ≤ E)
    (hS : ∀ v ∈ S, v ∈ moduli P R ×ˢ moduli P R ∧ level b R v < K*N ∧ gcdOf v ∈ Gcds)
    (hA : ∀ g ∈ Gcds, ∀ i < K*N, arm (moduli P R) b R g i ≤ A)
    (hQ : ∀ l < K*N, (∑ g ∈ Gcds with Nat.log b g = l,(g:ℝ)⁻¹) ≤ Q*gcdCell (2*(500*N)) l)
    (hU : ∀ i < K*N, (∑ n ∈ moduli P (b^(i+1)),(n.totient:ℝ)⁻¹) ≤ U*coefCell (2*(500*N)) i)
    (hn : ∀ k < K, 0 ≤ D k) (hsmall : ∀ k < 499,D k = 1)
    (hM : (∑ k ∈ range K,(D k * (((k:ℝ)+1)/500))/500) ≤ 758/1000)
    (hMom : (∑ k ∈ range K,(D k * Real.exp (2*(k:ℝ)/500))/500) ≤ 15)
    (he : ∀ v ∈ S, |discrepancy Z M (lcmOf v)| ≤ E*clipped D (level b R v/N)/(lcmOf v:ℝ)) :
    ((Z.filter (fun x => ∀ p ∈ P, ¬ (p:ℤ) ∣ x)).card:ℝ) * (G P R)^2 ≤ M*G P R +
      ∑ v ∈ (moduli P R ×ˢ moduli P R) \ S,err Z P R M v +
      (539/1000)*(inflation R W*U)^2*E*Q*(500*N*A)^2 := by
  let m := 500*N
  have hm : 0 < m := by dsimp [m]; omega
  have hN' : 0 < N := by omega
  have hK' : 0 < K := by omega
  have hKN : 0 < K*N := by positivity
  have hcomp (s : ℕ) : s ≤ K*N-1 ↔ s < K*N := by omega
  have hf s (hs : s ≤ K*N-1) : 0 ≤ clipped D (s/N) := by
    unfold clipped; split_ifs <;> try positivity
    exact hn _ ((Nat.div_lt_iff_lt_mul hN').mpr ((hcomp _).mp hs))
  have H := masked_price Z P Gcds b R W m (K*N-1) S A Q U M E _ hb hm hW hP hrough hA0 hQ0 hU0 hE
    (fun v hv => ⟨(hS v hv).1,(hcomp _).mpr (hS v hv).2.1,(hS v hv).2.2⟩)
    (fun g hg i hi => hA g hg i ((hcomp _).mp hi))
    (fun l hl => hQ l ((hcomp _).mp hl)) (fun i hi => hU i ((hcomp _).mp hi)) hf he
  rw [Nat.sub_add_cancel hKN] at H
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  have hs (s : ℕ) : clipped D (s/N) * ((m:ℝ)*rho (((s:ℝ)+4)/m)) =
      ((m:ℝ)^2) * (clipped D (s/N)*rho (((s:ℝ)+4)/m)/m) := by field_simp
  have hbound : (∑ s ∈ range (K*N), clipped D (s/N)*rho (((s:ℝ)+4)/m)/m) ≤ 539/1000 := by
    simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using normalized D N K hN hK hn hsmall hM hMom
  simp_rw [hs] at H; rw [←mul_sum] at H
  refine H.trans (add_le_add_right ?_ _)
  calc
    _ ≤ (inflation R W*U)^2*E*A^2*Q*((m:ℝ)^2*(539/1000)) := by gcongr
    _ = _ := by dsimp only [m]; push_cast; ring

end
end BinSplit1
