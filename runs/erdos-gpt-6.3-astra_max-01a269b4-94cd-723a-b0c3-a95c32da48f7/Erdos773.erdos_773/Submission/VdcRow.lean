import Submission.VdcGrid

/-! A high angular Fourier mode on a single row, restricted to any interval
and residue class. See `high_row_real` for signed real frequencies, `high_row`
for the natural-number version. Both use radians. -/

noncomputable section
namespace E773.Vdc
open Finset Filter

private lemma residue_step {m r a b : ℤ} (hm : 0 < m) (ha : (a-r)%m = 0)
    (hb : (b-r)%m = 0) (hab : a ≤ b) : ∃ n : ℕ, b = a + m*n := by
  have hd : m ∣ b-a := by
    rw [show b-a = (b-r)-(a-r) by ring]
    exact dvd_sub (Int.dvd_of_emod_eq_zero hb) (Int.dvd_of_emod_eq_zero ha)
  obtain ⟨n, hn⟩ := hd
  have hn' : 0 ≤ n := nonneg_of_mul_nonneg_right (hn ▸ sub_nonneg.mpr hab) hm
  exact ⟨n.toNat, by rw [Int.toNat_of_nonneg hn', ← hn]; omega⟩

/-- A nonempty arithmetic progression in an integer interval as a `range` sum. -/
lemma sum_progression {m r L H : ℤ} (hm : 0 < m)
    (hs : ((Icc L H).filter fun d => (d-r)%m = 0).Nonempty) :
    ∃ (a : ℤ) (n : ℕ), L ≤ a ∧ a + m*n ≤ H ∧
      ∀ f : ℤ → ℂ, ∑ d ∈ (Icc L H).filter (fun d => (d-r)%m = 0), f d =
        ∑ i ∈ range (n+1), f (a + m*i) := by
  let s := (Icc L H).filter fun d => (d-r)%m = 0
  let a := s.min' hs
  let b := s.max' hs
  have ha : a ∈ s := s.min'_mem hs
  have hb : b ∈ s := s.max'_mem hs
  obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
  have ha' := (mem_Icc.mp ha1).1
  have hb' := (mem_Icc.mp hb1).2
  obtain ⟨n, hn⟩ := residue_step hm ha2 hb2 (show a ≤ b from s.min'_le _ hb)
  refine ⟨a, n, ha', hn ▸ hb', ?_⟩
  intro f
  symm
  refine sum_bij (fun i _ => a + m*i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have h : (i:ℤ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    apply mem_filter.mpr
    constructor
    · apply mem_Icc.mpr
      rw [hn] at hb'
      exact ⟨ha'.trans (le_add_of_nonneg_right (by positivity)),
        (add_le_add_right (mul_le_mul_of_nonneg_left h hm.le) a).trans hb'⟩
    · rw [show a+m*i-r = a-r + m*i by ring]
      exact Int.emod_eq_zero_of_dvd (dvd_add (Int.dvd_of_emod_eq_zero ha2) (dvd_mul_right _ _))
  · intro i _ j _ hij
    exact Int.natCast_inj.mp (mul_left_cancel₀ hm.ne' (add_left_cancel hij))
  · intro d hd
    have h : a ≤ d := s.min'_le _ hd
    have h' : d ≤ b := s.le_max' _ hd
    obtain ⟨i, hi⟩ := residue_step hm ha2 (mem_filter.mp hd).2 h
    rw [hi, hn, add_le_add_iff_left, mul_le_mul_iff_right₀ hm] at h'
    exact ⟨i, mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h')), hi.symm⟩

/-- **High-mode one-row estimate**. The first coordinate may be as small as
`R/2`, and the modulus is unrestricted. The sign of the frequency is arbitrary. -/
theorem high_row_real (A : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R : ℕ in atTop,
      ∀ c : ℝ, (R:ℝ)/2 ≤ c → c ≤ 2*R →
      ∀ j : ℝ, (R:ℝ)^(1/4:ℝ) ≤ |j| → |j| ≤ (R:ℝ)^A →
      ∀ m : ℕ, 0 < m → ∀ r L H : ℤ, -2*(R:ℤ) ≤ L → H ≤ 2*(R:ℤ) →
        ‖∑ d ∈ (Icc L H).filter (fun d => (d-r) % (m:ℤ) = 0),
          Complex.exp (Complex.I * (j:ℂ) * (Real.arctan ((d:ℝ)/c) : ℂ))‖ ≤ (R:ℝ)^(1-ε) := by
  obtain ⟨ε, he, hgrid⟩ := high_grid A
  refine ⟨ε, he, ?_⟩
  filter_upwards [hgrid, eventually_ge_atTop (1:ℕ)] with R hg hR
  intro c hc hc' j hj hJ m hm r L H hL hH
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hc0 : 0 < c := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by positivity
  by_cases hs : ((Icc L H).filter fun d => (d-r) % (m:ℤ) = 0).Nonempty
  · obtain ⟨a, n, ha, hn, hsum⟩ := sum_progression (by exact_mod_cast hm : (0:ℤ) < m) hs
    rw [hsum]
    have hX : 0 < c/m := by positivity
    have hX' : c/m ≤ 2*R := (div_le_self hc0.le hm').trans hc'
    have ha' : -2*(R:ℝ) ≤ a := by exact_mod_cast hL.trans ha
    have hn' : (a:ℝ) + (m:ℝ)*n ≤ 2*R := by exact_mod_cast hn.trans hH
    have hl : -4 ≤ a/c := (le_div_iff₀ hc0).mpr (by linarith)
    have haff (i : ℕ) : (a:ℝ)/c + i/(c/m) = ((a:ℝ) + (m:ℝ)*i)/c := by
      rw [div_div_eq_mul_div, mul_comm (i:ℝ), add_div]
    have hr : (a:ℝ)/c + n/(c/m) ≤ 4 := by
      rw [haff, div_le_iff₀ hc0]
      linarith
    refine le_trans (le_of_eq ?_) (hg j hj hJ _ hX hX' _ hl _ hr)
    congr 1
    apply sum_congr rfl
    intro i _
    rw [haff]
    unfold E
    push_cast
    rw [mul_assoc]
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty, norm_zero]
    positivity

/-- The natural-frequency specialization, with the same saving exponent in
the modulus cutoff and in the conclusion. -/
theorem high_row (A : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R : ℕ in atTop,
      ∀ c : ℝ, (R:ℝ) ≤ c → c ≤ 2*R →
      ∀ j : ℕ, (R:ℝ)^(1/4:ℝ) ≤ (j:ℝ) → (j:ℝ) ≤ (R:ℝ)^A →
      ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (R:ℝ)^ε →
      ∀ r L H : ℤ, -2*(R:ℤ) ≤ L → L ≤ H → H ≤ 2*(R:ℤ) →
        ‖∑ d ∈ (Icc L H).filter (fun d => (d-r) % (m:ℤ) = 0),
          Complex.exp (Complex.I * (j:ℂ) * (Real.arctan ((d:ℝ)/c) : ℂ))‖ ≤ (R:ℝ)^(1-ε) := by
  obtain ⟨ε, he, hr⟩ := high_row_real A
  refine ⟨ε, he, ?_⟩
  filter_upwards [hr] with R h
  intro c hc hc' j hj hJ m hm _ r L H hL _ hH
  have h' := h c ((half_le_self (Nat.cast_nonneg R)).trans hc) hc' j
    (by simpa using hj) (by simpa using hJ) m hm r L H hL hH
  simpa only [Complex.ofReal_natCast] using h'

end E773.Vdc
