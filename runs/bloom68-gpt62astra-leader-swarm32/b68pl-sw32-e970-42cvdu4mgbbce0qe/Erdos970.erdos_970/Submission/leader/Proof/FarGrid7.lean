import Submission.Proof.Far7

/-! Finite-grid form of the rough Selberg far-tail estimate. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Real KernelCoeff1

namespace Erdos970.Deep7

/-- The three integer bins in `MaskedBins1.level`. -/
def grid (b R : ℕ) (v : ℕ × ℕ) : ℕ :=
  Nat.log b (R / v.1) + Nat.log b (R / v.2) + Nat.log b (v.1.gcd v.2)

/-- Dividing the level by the exponent of `w` is *real* division. -/
theorem grid_div_le_depth {b m w R Y d e : ℕ} (hb : 2 ≤ b) (hm : 0 < m)
    (hw : w = b ^ m) (hRY : R ^ 2 ≤ Y) (hd : 0 < d) (hdR : d ≤ R)
    (he : 0 < e) (heR : e ≤ R) :
    (grid b R (d, e) : ℝ) / m ≤ depth (log w) ((Y : ℝ) / d.lcm e) := by
  have hpow : b ^ grid b R (d, e) * d.lcm e ≤ Y := calc
    _ ≤ R / d * (R / e) * d.gcd e * d.lcm e := by
      simp only [grid, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_log_le_self b (Nat.div_pos hdR hd).ne')
        (Nat.pow_log_le_self b (Nat.div_pos heR he).ne'))
        (Nat.pow_log_le_self b (Nat.gcd_pos_of_pos_left _ hd).ne'))
    _ = (R / d * d) * (R / e * e) := by
      rw [Nat.mul_assoc _ (d.gcd e), Nat.gcd_mul_lcm]; ac_rfl
    _ ≤ R * R := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    _ ≤ Y := by simpa [pow_two] using hRY
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hl : (0 : ℝ) < d.lcm e := Nat.cast_pos.mpr (Nat.lcm_pos hd he)
  have hr : (b : ℝ) ^ grid b R (d, e) ≤ (Y : ℝ) / d.lcm e :=
    (le_div_iff₀ hl).2 (by exact_mod_cast hpow)
  have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans hb') _) hr
  rw [Real.log_pow] at hlog
  rw [hw, depth, Nat.cast_pow, Real.log_pow, mul_comm (m : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (Real.log_pos hb')).2 hlog)
    (Nat.cast_pos.mpr hm).le

/-- One integer cutoff works for every base, mesh size, and subcollection of rough pairs. -/
theorem far_tail_grid (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ b ≥ 2, ∀ N ≥ 1, ∀ {w R Y : ℕ}, w = b ^ (500 * N) → 2 ^ 128 ≤ w →
      1 ≤ R → R ^ 2 ≤ Y → log R ≤ (w ^ 2 : ℕ) →
      ∀ (a : ℤ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ w ^ 2 < p) → ∀ S : Finset (ℕ × ℕ),
      S ⊆ moduli P R ×ˢ moduli P R → (∀ v ∈ S, N * K < grid b R v) →
      ∑ v ∈ S, |weight P R v.1.primeFactors * weight P R v.2.primeFactors *
        rowError w Y a (v.1.lcm v.2)| ≤ ε * Y * log w * (SV w) ^ 2 := by
  obtain ⟨T, hT⟩ := (far_tail ε hε).exists
  refine ⟨500 * ⌈T⌉₊, ?_⟩
  intro b hb N hN w R Y hw hlarge hR hRY hlog a P hP S hS hhigh
  apply hT hlarge hR hRY hlog a P hP S hS
  intro v hv
  obtain ⟨hd, he⟩ := mem_product.mp (hS hv)
  have spec {n : ℕ} (hn : n ∈ moduli P R) := moduli_spec P R (fun p hp => (hP p hp).1) hn
  have hm : 0 < 500 * N := Nat.mul_pos (by decide) hN
  have hk : ⌈T⌉₊ * (500 * N) ≤ grid b R v := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using (hhigh v hv).le
  calc T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil _
       _ ≤ (grid b R v : ℝ) / ((500 * N : ℕ) : ℝ) :=
         (le_div_iff₀ (Nat.cast_pos.mpr hm)).2 (by exact_mod_cast hk)
       _ ≤ _ := grid_div_le_depth hb hm hw hRY (spec hd).1 (spec hd).2.1
         (spec he).1 (spec he).2.1

end Erdos970.Deep7
