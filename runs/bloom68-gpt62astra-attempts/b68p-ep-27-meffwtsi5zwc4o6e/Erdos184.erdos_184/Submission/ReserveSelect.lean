import Submission.ReserveGrid

/-! The grid counting test and the retained degrees at the specified real scale. -/

namespace EG.Reserve

set_option exponentiation.threshold 512 in
private lemma budget512 {n k : ℕ} (hk : 4 ≤ k) (hn : n ≤ k^103) :
    (n*k)^(2*512) * 2^(512*512) < k^(512*512) := by
  have h₁ : n*k ≤ k^104 := (Nat.mul_le_mul_right _ hn).trans_eq (pow_succ k 103).symm
  have h₂ : 2^512 ≤ k^256 := calc
    (2:ℕ)^512 = (2^2)^256 := (pow_mul (2:ℕ) 2 256)
    _ ≤ _ := Nat.pow_le_pow_left hk _
  have h₃ : (n*k)^2 * 2^512 < k^512 := calc
    _ ≤ (k^104)^2 * k^256 := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) h₂
    _ = k^(104*2+256) := by rw [pow_add, pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by omega) (by decide)
  rw [pow_mul, pow_mul (2:ℕ), ← mul_pow, pow_mul k]
  exact Nat.pow_lt_pow_left h₃ (by decide)

/-- In a bag at this scale choose a grid-free subgraph meeting every promised degree.
The small scales are included, even `d = 0`. -/
theorem select512 {S : VS} {E : ES} {d : ℝ} (hd : 0 ≤ d) (hv : Valid S E)
    (hs : (S.card : ℝ) ≤ 2*d^(1.02 : ℝ)) :
    ∃ R ⊆ E, GridFree 512 R ∧ ∀ x, d/2 ≤ deg E x → d^(0.99 : ℝ)/10 ≤ deg R x := by
  let q := d^(0.01 : ℝ)
  let k := max 4 ⌈q⌉₊
  have hk : 4 ≤ k := le_max_left ..
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hq : q ≤ (k : ℝ) := (Nat.le_ceil q).trans (by exact_mod_cast (le_max_right 4 ⌈q⌉₊))
  have he : q^102 = d^(1.02 : ℝ) := by dsimp only [q]; rw [← Real.rpow_mul_natCast hd]; norm_num
  have hn : S.card ≤ k^103 := by
    have hh : (S.card : ℝ) ≤ (k:ℝ)^103 := calc
      _ ≤ 2*q^102 := he ▸ hs
      _ ≤ k*(k:ℝ)^102 := by gcongr; linarith
      _ = _ := (pow_succ' (k:ℝ) 102).symm
    exact_mod_cast hh
  obtain ⟨R, hRE, hg, hdeg⟩ := select hv (by decide : 0 < 512) (by omega) (budget512 hk hn)
  refine ⟨R, hRE, hg, ?_⟩
  intro x hx
  by_cases h₁ : 1 ≤ d
  · have hp : 1 ≤ q := Real.one_le_rpow h₁ (by norm_num)
    have hkq : (k:ℝ) ≤ 4*q := by
      dsimp only [k]; rw [Nat.cast_max]; apply max_le <;> push_cast
      · linarith
      · linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ q)]
    have hx' : (deg E x : ℝ) ≤ (k:ℝ) * deg R x := by exact_mod_cast hdeg x
    have hh : d/2 ≤ 4*q*(deg R x) := hx.trans (hx'.trans (mul_le_mul_of_nonneg_right hkq (Nat.cast_nonneg _)))
    have heq : q*d^(0.99:ℝ) = d := by
      dsimp only [q]; rw [← Real.rpow_add (by linarith : 0 < d)]; norm_num
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < q)).mp
    nlinarith only [hh, heq, mul_nonneg (show 0 ≤ q by linarith) (Nat.cast_nonneg (deg R x) : 0 ≤ (deg R x : ℝ))]
  · by_cases hz : d = 0
    · simp [hz, Real.zero_rpow (by norm_num : (0.99:ℝ) ≠ 0)]
    have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
    have hh : 0 < deg E x := by exact_mod_cast (show (0:ℝ) < deg E x by linarith)
    have hp : 0 < deg R x := Nat.pos_of_mul_pos_left (hh.trans_le (hdeg x))
    have hp' : (1:ℝ) ≤ deg R x := by exact_mod_cast hp
    have hu := Real.rpow_le_one hd (by linarith : d ≤ 1) (by norm_num : (0:ℝ) ≤ 0.99)
    linarith

end EG.Reserve
