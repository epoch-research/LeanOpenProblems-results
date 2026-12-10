import FormalConjecturesUtil
/-! Comparison estimates for the harmonic beta-density on nearby sites. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Weight

/-- Sufficient monotonicity inequalities for beta-density weights. -/
structure Control (b h : ℕ → ℝ) : Prop where
  b_nonneg : ∀ k, 0 ≤ b k
  b_antitone : Antitone b
  mul_b_mono : Monotone (fun k : ℕ ↦ (k : ℝ) * b k)
  h_nonneg : ∀ k, 0 ≤ h k
  h_mono : Monotone h
  h_scale : ∀ {n m : ℕ}, 0 < n → n ≤ m → (n : ℝ) * h m ≤ (m : ℝ) * h n

noncomputable def wt (b h : ℕ → ℝ) (n : ℕ) : ℝ := b n * Real.sqrt (h n)

variable {b h : ℕ → ℝ}

theorem wt_nonneg (H : Control b h) (n : ℕ) : 0 ≤ wt b h n :=
  mul_nonneg (H.b_nonneg n) (Real.sqrt_nonneg _)

/-- One-site comparison, with no constants depending on the sequences. -/
theorem compare (H : Control b h) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    ((n : ℝ) / m) * wt b h n ≤ wt b h m ∧
    wt b h m ≤ Real.sqrt ((m : ℝ) / n) * wt b h n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hn.trans_le hnm
  have hbn : ((n : ℝ) / m) * b n ≤ b m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm']
    simpa [mul_comm] using H.mul_b_mono hnm
  have hhm : h m ≤ ((m : ℝ) / n) * h n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn']
    simpa [mul_comm] using H.h_scale hn hnm
  constructor
  · simpa [wt, mul_assoc] using mul_le_mul hbn (Real.sqrt_le_sqrt (H.h_mono hnm))
      (Real.sqrt_nonneg _) (H.b_nonneg _)
  · have hs := Real.sqrt_le_sqrt hhm
    rw [Real.sqrt_mul (by positivity)] at hs
    simpa [wt, mul_assoc, mul_left_comm] using
      mul_le_mul (H.b_antitone hnm) hs (Real.sqrt_nonneg _) (H.b_nonneg _)

/-- Recurrence criterion. The final inequality follows e.g. if increments are `1/(k+c)`,
`c≥0`, and the harmonic factor is at least one. The direct inequality also handles `H_0=0`. -/
theorem control_of_step
    (hb₀ : 0 ≤ b 0)
    (hb : ∀ k : ℕ, ((k : ℝ)+1) * b (k+1) = ((k:ℝ)+1/2) * b k)
    (hh₀ : 0 ≤ h 0) (hh : ∀ k, h k ≤ h (k+1))
    (hstep : ∀ k : ℕ, (k : ℝ) * (h (k+1) - h k) ≤ h k) : Control b h := by
  have hb' (k : ℕ) : 0 ≤ b k := by
    induction k with
    | zero => exact hb₀
    | succ k ih =>
      have H : 0 ≤ ((k:ℝ)+1) * b (k+1) := by rw [hb]; positivity
      exact nonneg_of_mul_nonneg_right H (by positivity)
  have hanti : Antitone b := by
    apply antitone_nat_of_succ_le
    intro k
    have hs := hb k
    exact le_of_mul_le_mul_left (a := (k:ℝ)+1) (by rw [hs]; nlinarith [hb' k]) (by positivity)
  have hmono : Monotone h := monotone_nat_of_le_succ hh
  have ha : Antitone (fun k : ℕ ↦ h (k+1) / ((k:ℝ)+1)) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [Nat.cast_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    have H := hstep (k+1)
    push_cast at H
    nlinarith
  refine ⟨hb',hanti,?_,fun k ↦ hh₀.trans (hmono (Nat.zero_le k)),hmono,?_⟩
  · apply monotone_nat_of_le_succ
    intro k
    change (k:ℝ)*b k ≤ ((k+1 : ℕ):ℝ)*b (k+1)
    rw [Nat.cast_succ,hb]
    nlinarith [hb' k]
  · intro n m hn hnm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn.trans_le hnm).ne'
    have hr := ha (Nat.succ_le_succ_iff.mp hnm)
    dsimp only at hr
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hr
    simpa only [Nat.cast_succ,mul_comm] using hr

/-- Normalized central binomial coefficient and harmonic beta-density. -/
noncomputable def beta (k : ℕ) : ℝ := Nat.centralBinom k / (4:ℝ)^k

theorem beta_step (k : ℕ) :
    ((k:ℝ)+1)*beta (k+1) = ((k:ℝ)+1/2)*beta k := by
  have hb : ((k:ℝ)+1)*(Nat.centralBinom (k+1):ℝ) =
      2*(2*(k:ℝ)+1)*(Nat.centralBinom k:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold beta
  rw [pow_succ]
  field_simp
  nlinarith [hb]

/-- Symmetric one-site multiplicative comparison. -/
theorem mul_ratio_bounds (H : Control b h) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    wt b h i ≤ ((j : ℝ)/i) * wt b h j ∧ wt b h j ≤ ((j : ℝ)/i) * wt b h i := by
  obtain ⟨h₁,h₂⟩ := compare H hi hij
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hi.trans_le hij
  constructor
  · have hh := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (j:ℝ)/i by positivity)
    calc wt b h i = ((j:ℝ)/i) * (((i:ℝ)/j) * wt b h i) := by field_simp
      _ ≤ _ := hh
  · refine h₂.trans <| mul_le_mul_of_nonneg_right ?_ (wt_nonneg H i)
    exact Real.sqrt_le_self_iff.2 (Or.inr <| (one_le_div hi').2 (by exact_mod_cast hij))

private theorem ratio_le {x y M A : ℝ} (hA : 0 < A) (hy : A ≤ y) (hM : 0 ≤ M)
    (hd : x - y ≤ M) : x/y ≤ 1+M/A := by
  have hy' := hA.trans_le hy
  calc x / y ≤ (y+M)/y := div_le_div_of_nonneg_right (by linarith) hy'.le
    _ = 1+M/y := by rw [add_div, div_self hy'.ne']
    _ ≤ 1+M/A := by gcongr

/-- Lipschitz-type comparison of weights a distance `M` apart at height at least `A`. -/
theorem nearby (H : Control b h) {i j : ℕ} {M A : ℝ} (hA : 0 < A) (hi : A ≤ i) (hj : A ≤ j)
    (hd : |(i:ℝ)-j| ≤ M) : wt b h i ≤ (1+M/A) * wt b h j := by
  have hM := (abs_nonneg _).trans hd
  obtain ⟨hij,hji⟩ := abs_sub_le_iff.mp hd
  rcases le_total i j with hle | hle
  · exact (mul_ratio_bounds H (by exact_mod_cast hA.trans_le hi) hle).1.trans <|
      mul_le_mul_of_nonneg_right (ratio_le hA hi hM hji) (wt_nonneg H _)
  · exact (mul_ratio_bounds H (by exact_mod_cast hA.trans_le hj) hle).2.trans <|
      mul_le_mul_of_nonneg_right (ratio_le hA hj hM hij) (wt_nonneg H _)

/-- Kernel for the convolution. -/
noncomputable def kern (b h : ℕ → ℝ) (N i : ℕ) : ℝ := wt b h i * wt b h (N-i)

theorem kernel_nonneg (H : Control b h) (N i : ℕ) : 0 ≤ kern b h N i :=
  mul_nonneg (wt_nonneg H _) (wt_nonneg H _)

/-- An entire period of length at most `M` in the good region has relative kernel oscillation
at most `(1+M/A)^2-1`, where `A = νN` is the floor on all four distances to the endpoints. -/
theorem kernel_nearby (H : Control b h) {N i j : ℕ} {M A : ℝ} (hA : 0 < A)
    (hi : A ≤ i) (hj : A ≤ j) (hNi : A ≤ (N-i : ℕ)) (hNj : A ≤ (N-j : ℕ))
    (hd : |(i:ℝ)-j| ≤ M) :
    kern b h N i ≤ (1+M/A)^2 * kern b h N j := by
  have hib : i ≤ N := by by_contra! hn; simp [Nat.sub_eq_zero_of_le hn.le] at hNi; linarith
  have hjb : j ≤ N := by by_contra! hn; simp [Nat.sub_eq_zero_of_le hn.le] at hNj; linarith
  have hd' : |((N-i:ℕ):ℝ) - (N-j:ℕ)| ≤ M := by
    rw [Nat.cast_sub hib, Nat.cast_sub hjb, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hd
  have hM := (abs_nonneg _).trans hd
  have hh := mul_le_mul (nearby H hA hi hj hd) (nearby H hA hNi hNj hd')
    (wt_nonneg H _) (mul_nonneg (by positivity) (wt_nonneg H _))
  simpa only [kern, sq, mul_left_comm, mul_assoc] using hh

end E66.Weight
