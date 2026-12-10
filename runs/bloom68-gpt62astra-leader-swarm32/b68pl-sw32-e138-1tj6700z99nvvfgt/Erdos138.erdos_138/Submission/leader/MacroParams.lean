import FormalConjecturesUtil

/-! # Choosing constant mesh dimensions and bounding template counts -/

open Filter

namespace E138

private lemma macro_poly {A D : ℕ} (hd : 0 < D) :
    D*(A*D)*(2*D*D*(A*D)+1) ≤ (A*(2*A+1))*D^5 := by
  have hp : 1 ≤ D^3 := Nat.one_le_pow _ _ hd
  calc
    D*(A*D)*(2*D*D*(A*D)+1) ≤ D*(A*D)*(2*D*D*(A*D)+D^3) := by gcongr
    _ = _ := by ring

/-- Fixed local sample length and grid resolution: the exponential tail beats all
product-torus word templates. Both constants are selected before the AP length. -/
theorem macro_params (b m : ℕ) (hm : 0 < m) : ∃ D Q : ℕ, 0 < D ∧ 2*D+5 ≤ Q ∧ 40*D*m ≤ Q ∧
    2*((((D*Q*(2*D*D*Q+1))^b)^2 : ℕ) : ℝ) < Real.exp ((D:ℝ)/32) := by
  let A := 100*(m+1)
  let c := A*(2*A+1)
  let p := 10*b
  let F := 2*c^(2*b) * 32^(p+1) * (p+1).factorial
  let D := F+1
  have hd : 0 < D := Nat.succ_pos _
  refine ⟨D, A*D, hd, ?_, ?_, ?_⟩
  · dsimp [A]; nlinarith
  · dsimp [A]; nlinarith
  have hp := macro_poly (A:=A) hd
  have hbound : 2*((D*(A*D)*(2*D*D*(A*D)+1))^b)^2 ≤ 2*c^(2*b)*D^p := by
    calc
      _ ≤ 2*((c*D^5)^b)^2 := by gcongr
      _ = _ := by
        simp only [mul_pow, ← pow_mul, p]
        have hb : 5 * b * 2 = 10 * b := by ring
        rw [hb, mul_comm b 2]; ac_rfl
  calc
    _ ≤ ((2*c^(2*b)*D^p : ℕ) : ℝ) := by exact_mod_cast hbound
    _ < ((D:ℝ)/32)^(p+1) / ((p+1).factorial:ℝ) := by
      rw [lt_div_iff₀ (by positivity), div_pow, lt_div_iff₀ (by positivity)]
      have hlt : F*D^p < D*D^p := Nat.mul_lt_mul_of_pos_right (Nat.lt_add_one F) (pow_pos hd p)
      norm_cast
      simpa [F, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hlt
    _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) _

/-- For fixed grid and dimension the total macro word count is polynomial. -/
theorem macro_card_eventually (Q b : ℕ) : ∃ C : ℕ, ∀ᶠ k : ℕ in atTop,
    ((k*Q*(2*k*k*Q+1))^b)^2 ≤ (k+1)^C := by
  refine ⟨12*b, ?_⟩
  filter_upwards [eventually_ge_atTop (max Q 3)] with k hk
  have hq : Q ≤ k+1 := by omega
  have h2 : 2 ≤ k+1 := by omega
  have hbase : k*Q*(2*k*k*Q+1) ≤ (k+1)^6 := by
    calc
      _ ≤ (k+1)*(k+1)*((k+1)*(k+1)*(k+1)*(k+1)) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul (by omega) hq
        · calc
            2*k*k*Q+1 ≤ 2*(k+1)*(k+1)*(k+1)+1 := by gcongr <;> omega
            _ ≤ (k+1)*(k+1)*(k+1)*(k+1) := by
              have ht : 1 ≤ (k+1)*(k+1)*(k+1) := by nlinarith [Nat.zero_le (k^3)]
              have h3 : 3 ≤ k+1 := by omega
              nlinarith [Nat.mul_le_mul_left ((k+1)*(k+1)*(k+1)) h3]
      _ = _ := by ring
  calc
    _ ≤ (((k+1)^6)^b)^2 := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring

end E138
