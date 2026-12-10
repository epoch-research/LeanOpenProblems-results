import Submission.Proof.ClassSmooth126

/-! # Transparent power comparisons used in both finite vetoes

`X` is a common envelope, not a parameter growing with a private word. A single
fixed power of `log N` will dominate the fixed costs and reciprocal signal.
-/
namespace Erdos970.Research.Short127
open Real Filter ClassSmooth126
noncomputable section

/-- Simple finite envelope: if `D > X^20`, `K ≥ X^20`, `S=ceil X^6`,
the RHS of the modular energy inequality is strictly less than `1/X²`.
`r, M, Z*K, C` cost at most `X`, while the count uses `U=C*K+1`. -/
theorem modular_margin {X r M Z K C D E S : ℝ} (x : 100≤X) (_rn : 0≤r) (mn : 0≤M) (zn : 0≤Z) (en : 0≤E)
    (rmax : r≤X) (mmax : M≤X) (sup : Z*K≤X) (cube : C≤X) (cn : 0≤C) (low : X^20≤K) (big : X^20≤D)
    (sl : X^6≤S) (sh : S≤2*X^6) (error : E≤1/X^6) :
    r*M*(M*(E+1/S)+Z*(S+(C*K+1)*S^2/D)) < (1/X)^2 := by
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have kp := (pow_pos xp 20).trans_le low; have dp := (pow_pos xp 20).trans_le big; have sp := (pow_pos xp 6).trans_le sl
  have small : Z≤X/X^20 := (le_div_iff₀ (pow_pos xp _)).2 ((mul_le_mul_of_nonneg_left low zn).trans sup)
  have u : Z*(C*K+1) ≤ 2*X^2 := by
    have zz : Z≤X := (le_mul_of_one_le_right zn ((one_le_pow₀ x1).trans low)).trans sup
    have p := mul_le_mul cube sup (mul_nonneg zn kp.le) xp.le
    have px : X≤X^2 := le_self_pow₀ x1 (by decide)
    linarith only [p,zz,px]
  have se : Z*S ≤ (X/X^20)*(2*X^6) := mul_le_mul small sh sp.le (by positivity)
  have de : Z*(C*K+1)*S^2/D ≤ 2*X^2*(2*X^6)^2/X^20 := div_le_div₀ (by positivity) (mul_le_mul u (pow_le_pow_left₀ sp.le sh _) (sq_nonneg _) (by positivity)) (pow_pos xp _) big
  have main : M*(E+1/S) ≤ X*(2/X^6) := mul_le_mul mmax (by linear_combination error + one_div_le_one_div_of_le (pow_pos xp 6) sl) (by positivity) xp.le
  calc _ ≤ (X*X)*(X*(2/X^6) + ((X/X^20)*(2*X^6)+2*X^2*(2*X^6)^2/X^20)) := by
            apply mul_le_mul (mul_le_mul rmax mmax mn xp.le) _ (by positivity) (by positivity)
            linear_combination main + se + de
       _ = 2/X^3+2/X^11+8/X^4 := by field_simp; ring
       _ ≤ 12/X^3 := by
         have p1 := pow_le_pow_right₀ x1 (show 3≤11 by decide)
         have p2 := pow_le_pow_right₀ x1 (show 3≤4 by decide)
         linear_combination div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (pow_pos xp _) p1 + div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤8) (pow_pos xp _) p2
       _ < _ := by rw [div_pow,one_pow,div_lt_div_iff₀ (pow_pos xp _) (pow_pos xp _)]; nlinarith only [mul_pos (sq_pos_of_pos xp) (show 0<X-12 by linarith)]

/-- Independent close/far-pair margin with real half-width `K/X^8`. -/
theorem real_margin {X r M Z K V E : ℝ} (x : 100≤X) (_rn : 0≤r) (mn : 0≤M) (zn : 0≤Z) (vp : 0≤V) (ep : 0≤E)
    (rmax : r≤X) (mmax : M≤X) (sup : Z*K≤X) (low : X^20≤K) (vmax : 24*(1+V)≤X) (emax : E≤1/X^6) :
    r*M*(M*(E+24*(1+V)/X^8)+Z*(2*(K/X^8)+1)) < (1/X)^2 := by
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have kp := (pow_pos xp 20).trans_le low
  have zmax : Z≤X/X^20 := (le_div_iff₀ (pow_pos xp _)).mpr ((mul_le_mul_of_nonneg_left low zn).trans sup)
  have near : Z*(2*(K/X^8)+1) ≤ 2*(X/X^8)+X/X^20 := by
    have hh := div_le_div_of_nonneg_right sup (pow_nonneg xp.le 8); linear_combination 2*hh + zmax
  have main : M*(E+24*(1+V)/X^8) ≤ X*(1/X^6+X/X^8) := by gcongr
  calc _ ≤ (X*X)*(X*(1/X^6+X/X^8)+(2*(X/X^8)+X/X^20)) :=
           mul_le_mul (mul_le_mul rmax mmax mn xp.le) (add_le_add main near) (by positivity) (by positivity)
       _ = 1/X^3+1/X^4+2/X^5+1/X^17 := by field_simp; ring
       _ ≤ 5/X^3 := by
         have h (n : ℕ) (hn : 3≤n) : 1/X^n ≤ 1/X^3 := one_div_le_one_div_of_le (pow_pos xp _) (pow_le_pow_right₀ x1 hn)
         linear_combination h 4 (by decide) + 2*h 5 (by decide) + h 17 (by decide)
       _ < _ := by rw [div_pow,one_pow,div_lt_div_iff₀ (pow_pos xp _) (pow_pos xp _)]; nlinarith only [mul_pos (sq_pos_of_pos xp) (show 0<X-5 by linarith)]

end
end Erdos970.Research.Short127
