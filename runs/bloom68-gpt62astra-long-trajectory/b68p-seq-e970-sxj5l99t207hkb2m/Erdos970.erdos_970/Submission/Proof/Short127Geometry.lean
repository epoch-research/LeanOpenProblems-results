import Submission.Proof.Short127Cut
import Submission.Proof.Short127Corr

/-! # Scalar frequency prices on a product box -/
namespace Erdos970.Research.Short127
open Finset ClassSmooth126
noncomputable section

/-- Normalized physical oscillation parameter, before differencing in `k`. -/
def rate (P m K : ℕ) (h : ℤ) (F : ℝ) := |(h:ℝ)| *|F|/((P:ℝ)*m*K)

/-- Uniform maximum and distance-sensitive minimum for `B=|freq|/P`. -/
theorem freq_prices {P m K k j : ℕ} (pp : 0<P) (mp : 0 < m) (kp : 0<K) (lo : K≤k) (lo' : K≤j)
    {C : ℝ} (cn : 0 < C) (ub : (k:ℝ)≤C*K) (ub' : (j:ℝ)≤C*K) (h : ℤ) (F : ℝ) :
    let B := |freq h F m k j|/(P:ℝ); let Y := rate P m K h F
    B ≤ Y ∧ Y*(k.dist j:ℝ) ≤ B*(C^2*K) := by
  have hk := kp.trans_le lo; have hj := kp.trans_le lo'
  dsimp only [rate]; rw [freq_abs h F mp hk hj]; constructor
  · have d : ((k.dist j:ℝ)*K) ≤ (k:ℝ)*j := by
      rcases le_total k j with le|le
      · rw [Nat.dist_eq_sub_of_le le,Nat.cast_sub le]; calc _ ≤ (j:ℝ)*k := mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (Nat.cast_le.mpr lo) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                                                            _ = _ := mul_comm ..
      · rw [Nat.dist_eq_sub_of_le_right le,Nat.cast_sub le]; gcongr; linarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination (|(h:ℝ)| *|F| *m*P)*d
  · have d := mul_le_mul ub ub' (Nat.cast_nonneg _) (by positivity : 0≤C*K)
    field_simp; linear_combination (|(h:ℝ)| *|F| *(k.dist j:ℝ))*d

/-- At the true `radius`, the signal supplies the missing upper bound on
`|h| N/(PmK)` even when the fixed core is very small. -/
theorem rate_cut {N P m K : ℕ} {L δ C M F : ℝ} {h : ℤ} (np : 0<N) (pp : 0<P) (mp : 0 < m) (kp : 0<K)
    (hl : 1≤L) (dt : 0<δ) (cut : δ*(|(h:ℝ)| *((radius N L:ℝ)+1)) ≤ M*(C*((P:ℝ)*m*K))) :
    rate P m K h F ≤ (|F|/N)*(M*C*L^3/δ) := by
  have x := (window_scale 0 np hl).2.2
  have d : (N:ℝ) ≤ ((radius N L:ℝ)+1)*L^3 := by linarith only [x]
  have s : δ*|(h:ℝ)| *N ≤ M*C*((P:ℝ)*m*K)*L^3 := calc
    _ ≤ δ*|(h:ℝ)| *(((radius N L:ℝ)+1)*L^3) := by gcongr
    _ ≤ _ := by linear_combination L^3*cut
  unfold rate; field_simp; linear_combination |F| *s

/-- Opposite price from the extraction volume `P*m*K≤N*V`; `|h|≥1`.
Paired with `freq_prices` this implies a uniform height bound off a short diagonal. -/
theorem rate_lower {N P m K : ℕ} {F V : ℝ} {h : ℤ} (np : 0<N) (pp : 0<P) (mp : 0 < m) (kp : 0<K)
    (hn : h≠0) (vol : (P:ℝ)*m*K≤N*V) : |F|/N ≤ rate P m K h F*V := by
  have d : 1≤|(h:ℝ)| := by simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hn) : (1:ℝ)≤h.natAbs)
  have vn : 0≤V := nonneg_of_mul_nonneg_right ((by positivity : 0≤(P:ℝ)*m*K).trans vol) (Nat.cast_pos.mpr np)
  unfold rate; field_simp; calc _ ≤ |F| *((N:ℝ)*V) := by linear_combination |F| *vol
                                _ ≤ _ := by linear_combination (|F| *(N:ℝ)*V)*d

end
end Erdos970.Research.Short127
