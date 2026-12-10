import Submission.Defs

/-! # Choice of Fermat moduli for the sum-distinct-set construction -/

namespace DSS

/-- Every prime factor of a sufficiently late Fermat number exceeds its index. -/
private lemma coprime_fermat_of_le_index {N a : ℕ} (hN : 1 < N) (ha : 0 < a) (h : a ≤ N) :
    (Nat.fermatNumber N).Coprime a := by
  apply Nat.coprime_of_dvd
  intro p hp hpF hpa
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt N p hN hp hpF
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => hp.ne_one (by simpa [hk0] using hk)
  have := Nat.le_mul_of_pos_left (2 ^ (N + 2)) hkpos
  have := Nat.lt_two_pow_self (n := N + 2)
  have := Nat.le_of_dvd ha hpa
  omega

/-- On `[0,1]`, bound `(1+x)^m` by the chord between its endpoint values. -/
private lemma one_add_pow_chord {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (m : ℕ) :
    (1 + x) ^ m ≤ 1 + (2 ^ m - 1) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)).trans ?_
    have hm : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) hx) (sub_nonneg.mpr hx')]

private lemma prod_overhead {n : ℕ} (h : Fin n → ℕ) (hh : ∀ i, n + 3 ≤ h i) :
    (∏ i, ((2 : ℝ) ^ h i + 1)) ≤ (9 / 8 : ℝ) * ∏ i, (2 : ℝ) ^ h i := by
  let d : ℝ := 2 ^ (n + 3)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow : (1 + 1 / d) ^ n ≤ (9 / 8 : ℝ) := calc
    (1 + 1 / d) ^ n ≤ 1 + (2 ^ n - 1) * (1 / d) :=
      one_add_pow_chord (by positivity) ((div_le_iff₀ hd).mpr (by simpa using hd1)) n
    _ ≤ 1 + 2 ^ n * (1 / d) := by gcongr; linarith
    _ = 9 / 8 := by dsimp [d]; rw [pow_add]; field_simp; ring
  calc
    (∏ i, ((2 : ℝ) ^ h i + 1)) ≤ ∏ i, ((1 + 1 / d) * (2 : ℝ) ^ h i) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro i _
      have hi : d ≤ (2 : ℝ) ^ h i := pow_le_pow_right₀ (by norm_num) (hh i)
      have := (one_le_div hd).mpr hi
      rw [add_mul, one_mul, one_div, mul_comm d⁻¹, ← div_eq_mul_inv]
      linarith
    _ = (1 + 1 / d) ^ n * ∏ i, (2 : ℝ) ^ h i := by simp [Finset.prod_mul_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun _ _ => by positivity)

/-- Choose large, distinct Fermat moduli, prime to the old weights and with small product overhead. -/
theorem choose_heights {n : ℕ} (w : Fin n → ℤ) (hw : ∀ i, w i ≠ 0) :
    ∃ h : Fin n → ℕ, (∀ i, Even (h i) ∧ 0 < h i) ∧
      Pairwise (fun i j : Fin n => (2 ^ h i + 1 : ℕ).Coprime (2 ^ h j + 1)) ∧
      (∀ i, (2 ^ h i + 1 : ℕ).Coprime (w i).natAbs) ∧
      (∏ i, ((2 : ℝ) ^ h i + 1)) ≤ (9 / 8 : ℝ) * ∏ i, (2 : ℝ) ^ h i := by
  let T := n + 4 + ∑ j, (w j).natAbs
  let N (i : Fin n) := T + i.val
  have hN (i : Fin n) : n + 3 ≤ N i := by dsimp [N, T]; omega
  refine ⟨fun i => 2 ^ N i, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := hN i
    exact ⟨even_two.pow_of_ne_zero (by omega), Nat.two_pow_pos _⟩
  · intro i j hij
    apply Nat.coprime_fermatNumber_fermatNumber (m := N i) (n := N j)
    exact fun he => hij (Fin.ext (Nat.add_left_cancel he))
  · intro i
    have hi := hN i
    apply coprime_fermat_of_le_index (N := N i) (by omega) (Int.natAbs_pos.mpr (hw i))
    have : (w i).natAbs ≤ ∑ j, (w j).natAbs :=
      Finset.single_le_sum (f := fun j => (w j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp [N, T]
    omega
  · exact prod_overhead _ fun i => (hN i).trans Nat.lt_two_pow_self.le

end DSS
