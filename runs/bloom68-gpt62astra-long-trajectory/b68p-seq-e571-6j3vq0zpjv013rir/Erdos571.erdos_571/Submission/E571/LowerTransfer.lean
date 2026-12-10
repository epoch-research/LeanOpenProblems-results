import Submission.E571.Interfaces

/-! # From geometrically spaced graph orders to all large orders

We restrict from the next larger field rather than padding a smaller field. The
extremal edge density is antitone, as follows by averaging over induced subgraphs.
Thus this transfer works even without a connectivity assumption.
-/

namespace E571.Lower
open SimpleGraph Filter

private theorem compare_orders {W : Type} (H : SimpleGraph W) {n m M : ℕ} (hn : 2 ≤ n)
    (hnm : n ≤ m) (hmM : m ≤ M * n) :
    (extremalNumber m H : ℝ) ≤ (2 * (M : ℝ)^2) * extremalNumber n H := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hm₀ : (0 : ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hnm)
  have hrat := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnm) hnm
  have hm' : (m : ℝ) ≤ M * (n:ℝ) := by exact_mod_cast hmM
  have hchoose : (m.choose 2 : ℝ) ≤ (2 * (M : ℝ)^2) * n.choose 2 := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    calc
      (m:ℝ) * (m - 1) / 2 ≤ m * m / 2 := by gcongr; linarith
      _ ≤ (M * (n:ℝ)) * (M * (n:ℝ)) / 2 := by gcongr
      _ = (M:ℝ)^2 * ((n:ℝ) * n / 2) := by ring
      _ ≤ (M:ℝ)^2 * ((n:ℝ) * (n - 1)) := by
        gcongr; nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (Nat.cast_nonneg (α := ℝ) n)]
      _ = _ := by ring
  apply (le_of_mul_le_mul_right (a := (n.choose 2 : ℝ)) ?_ hn₀)
  calc
    (extremalNumber m H : ℝ) * n.choose 2 ≤ extremalNumber n H * (m.choose 2 : ℝ) :=
      (div_le_div_iff₀ hm₀ hn₀).mp hrat
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (M : ℝ)^2) * n.choose 2) := by gcongr
    _ = _ := by ring

private theorem field_exponent {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) (q : ℕ) :
    ((q ^ b : ℕ) : ℝ) ^ (2 - (a : ℝ) / b) = (q ^ (b + (b-a)) : ℕ) := by
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast _ b, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast _ (b + (b-a))]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub hab]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [hb']; ring

/-- Pass an edge bound at the field orders to the claimed real power at all large `n`. -/
theorem all_orders {W : Type} (H : SimpleGraph W) {p a b : ℕ} (hp : 1 < p)
    (hb : 0 < b) (hab : a ≤ b) (hfield : ∀ᶠ l : ℕ in atTop,
      (p ^ l) ^ (b + (b - a)) ≤ extremalNumber (2 * (p ^ l) ^ b) H) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ extremalNumber n H := by
  let B := p ^ b
  have hB : 1 < B := Nat.one_lt_pow hb.ne' hp
  let M := 2 * B
  have hM : 0 < M := by dsimp [M]; omega
  have hC : 0 < 2 * (M : ℝ)^2 := by positivity
  refine ⟨(2 * (M : ℝ)^2)⁻¹, inv_pos.mpr hC, ?_⟩
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp hfield
  filter_upwards [eventually_ge_atTop (B ^ l₀), eventually_ge_atTop 2] with n hn₀ hn
  let l := Nat.log B n + 1
  let q := p ^ l
  have hq : q ^ b = B ^ l := by dsimp only [q,B]; rw [← pow_mul, ← pow_mul, Nat.mul_comm l b]
  have hnq : n ≤ q ^ b := by rw [hq]; exact (Nat.lt_pow_succ_log_self hB n).le
  have hscale : 2 * q ^ b ≤ M * n := by
    rw [hq]; dsimp only [l,M]; rw [pow_succ]
    calc 2 * (B ^ Nat.log B n * B) = (2 * B) * B ^ Nat.log B n := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self B (by omega))
  have hl : l₀ ≤ l := (Nat.le_log_of_pow_le hB hn₀).trans (Nat.le_succ _)
  have hnat := hl₀ l hl
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hdiv : (a : ℝ) / b ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hab)
  apply (inv_mul_le_iff₀ hC).mpr
  calc
    (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ ((q ^ b : ℕ) : ℝ) ^ (2 - (a : ℝ) / b) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnq) (by linarith)
    _ = (q ^ (b + (b - a)) : ℕ) := field_exponent hb hab q
    _ ≤ (extremalNumber (2 * q ^ b) H : ℝ) := by exact_mod_cast hnat
    _ ≤ _ := compare_orders H hn (by omega) hscale

end E571.Lower
