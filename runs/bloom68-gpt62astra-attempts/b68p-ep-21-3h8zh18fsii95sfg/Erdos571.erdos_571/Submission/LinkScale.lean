import Submission.Words
/-! The scale at which the link edge lower bound beats the extremal bound. -/
namespace TurEx.Link

/-- `h+3 = (h+2-x) + (1+x)`: clear the vertex and loss factors, and
compare the two factors of the degree power separately. -/
theorem threshold (h K L : ℕ) (hK : 0 < K) (hL : 0 < L) (x U : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (hU : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d v e : ℕ), 0 < n → v ≤ 2*K*d → d^(h+3) ≤ n*L*e →
      C*(n : ℝ)^(1/((h:ℝ)+2-x)) < (d:ℝ) → U*(v : ℝ)^(1+x) < (e:ℝ) := by
  let a := (h:ℝ)+2-x
  let b := 1+x
  have ha : 0 < a := by
    dsimp [a]
    have : 0 ≤ (h:ℝ) := by positivity
    linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  let M := U * (2*(K:ℝ))^b * L
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M^(1/a), Real.rpow_pos_of_pos hM _, ?_⟩
  intro n d v e hn hv he hd
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have ha' : (1/a)*a = 1 := by field_simp
  have hm : M*n < (d:ℝ)^a := calc
    M*n = (M^(1/a)*(n:ℝ)^(1/a))^a := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le, ← Real.rpow_mul hn'.le,
        ha', Real.rpow_one, Real.rpow_one]
    _ < _ := Real.rpow_lt_rpow (by positivity) hd ha
  have hcast : (v:ℝ) ≤ (2*(K:ℝ))*d := by exact_mod_cast hv
  have hv' : (v:ℝ)^b ≤ (2*(K:ℝ))^b * (d:ℝ)^b := by
    rw [←Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hcast hb
  have hdeg : (d:ℝ)^a * (d:ℝ)^b = (d:ℝ)^(h+3) := by
    rw [← Real.rpow_add hd', show a+b = ((h+3:ℕ):ℝ) by dsimp [a,b]; push_cast; ring,
      Real.rpow_natCast]
  have hcnt : (d:ℝ)^(h+3) ≤ (n:ℝ)*L*e := by exact_mod_cast he
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (n:ℝ)*L)).mp
  calc (n:ℝ)*L*(U*(v:ℝ)^b) ≤ n*L*(U*((2*(K:ℝ))^b*(d:ℝ)^b)) := by gcongr
       _ = (M*n)*(d:ℝ)^b := by dsimp only [M]; ring
       _ < (d:ℝ)^a*(d:ℝ)^b := mul_lt_mul_of_pos_right hm (Real.rpow_pos_of_pos hd' _)
       _ ≤ _ := hdeg.le.trans hcnt

end TurEx.Link
