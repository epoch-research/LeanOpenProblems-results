import Submission.E773.PinBasic

/-!
# Unwrapping two row approximations without changing the pinned multiplier

For `b = q*α - p*γ`, the two rows single out the integer `t = p*m - q*n` near `x*b`.
Writing `b = a/k + β`, the coarse error budget forces `x*a/k = t` exactly. This lets
us add `β/p` to the original slope and use the fine error from the `p`-row alone.
-/

namespace E773.Pin

/-- A rational with denominator `k` at distance less than `1/k` from an integer equals it. -/
private lemma rational_eq_int {u t : ℤ} {k : ℕ} (hk : 0 < (k : ℝ))
    (h : |(u : ℝ) / k - t| * k < 1) : (u : ℝ) / k = t := by
  have h' : |(u : ℝ) - t * (k : ℝ)| < 1 := calc
    _ = |((u : ℝ) / k - t) * k| := by rw [sub_mul, div_mul_cancel₀ _ hk.ne']
    _ = |(u : ℝ) / k - t| * k := by rw [abs_mul, abs_of_pos hk]
    _ < 1 := h
  have hint : |u - t * (k : ℤ)| < (1 : ℤ) := by exact_mod_cast h'
  have hu : u = t * (k : ℤ) := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hint)
  apply (div_eq_iff hk.ne').2
  exact_mod_cast hu

/-- Given a coarse pin with multiplier `q` and another row approximation with positive
multiplier `p`, unwrap their difference on `S`. Only the slope changes: the new pin has
the same multiplier `q` and radius exactly `q * v / p`. -/
theorem rowNear_unwrap {θ : ℤ → ℝ} {q p X D : ℕ} {S : Finset ℤ} {γ er α v : ℝ}
    (hp : 0 < p) (hbox : ∀ x ∈ S, |(x : ℝ)| ≤ X)
    (h1 : RowNear θ q γ er S) (h2 : RowNear θ p α v S) (hrec : ReturnAt S X D)
    (her : 0 ≤ er) (hv : 0 ≤ v) (hD : 1 ≤ D)
    (hsmall : ((p : ℝ) * er + (q : ℝ) * v) * (D : ℝ) ^ 2 ≤ 1 / 64) :
    ∃ γ' : ℝ, RowNear θ q γ' ((q : ℝ) * v / p) S := by
  let z : ℝ := p * er + q * v
  let b : ℝ := q * α - p * γ
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzD : z * D ≤ z * (D : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg D) hD') hz

  -- Retain the actual integer `p*m - q*n`, not just nearness modulo one.
  have cross (x : ℤ) (hx : x ∈ S) : ∃ m n : ℤ,
      |(p : ℝ) * θ x - x * α - n| ≤ v ∧
      |(x : ℝ) * b - ((p : ℤ) * m - (q : ℤ) * n : ℤ)| ≤ z := by
    obtain ⟨m, hm⟩ := h1 x hx
    obtain ⟨n, hn⟩ := h2 x hx
    refine ⟨m, n, hn, ?_⟩
    calc
      _ = |(p : ℝ) * (q * θ x - x * γ - m) - (q : ℝ) * (p * θ x - x * α - n)| := by
        congr 1
        dsimp only [b]
        push_cast
        ring
      _ ≤ |(p : ℝ) * (q * θ x - x * γ - m)| + |(q : ℝ) * (p * θ x - x * α - n)| :=
        abs_sub ..
      _ ≤ z := by
        simp only [abs_mul, Nat.abs_cast]
        exact add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg p))
          (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg q))
  obtain ⟨k, a, hk, hkD, ha⟩ := hrec b z hz ((hzD.trans hsmall).trans (by norm_num)) (by
    intro x hx
    obtain ⟨m, n, _, ht⟩ := cross x hx
    exact ⟨(p : ℤ) * m - (q : ℤ) * n, ht⟩)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkD' : (k : ℝ) ≤ D := by exact_mod_cast hkD
  have hgap : (z + D * z) * (k : ℝ) < 1 / 2 := calc
    _ ≤ (z + D * z) * D := mul_le_mul_of_nonneg_left hkD' (by positivity)
    _ = z * D + z * (D : ℝ) ^ 2 := by ring
    _ ≤ 1 / 64 + 1 / 64 := add_le_add (hzD.trans hsmall) hsmall
    _ < _ := by norm_num

  let r : ℝ := (a : ℝ) / k
  let β : ℝ := b - r
  refine ⟨γ + β / p, ?_⟩
  intro x hx
  obtain ⟨m, n, hn, ht⟩ := cross x hx
  let t : ℤ := (p : ℤ) * m - (q : ℤ) * n
  have hβx : |(x : ℝ) * β| ≤ D * z := calc
    _ = |β| * |(x : ℝ)| := by rw [abs_mul, mul_comm]
    _ ≤ |β| * (X : ℝ) := mul_le_mul_of_nonneg_left (hbox x hx) (abs_nonneg _)
    _ ≤ _ := ha
  have hrat : |((x * a : ℤ) : ℝ) / k - t| ≤ z + D * z := calc
    _ = |((x : ℝ) * b - t) - x * β| := by
      rw [Int.cast_mul]
      dsimp only [β, r]
      congr 1
      ring
    _ ≤ |(x : ℝ) * b - t| + |(x : ℝ) * β| := abs_sub ..
    _ ≤ _ := add_le_add ht hβx
  have hlt := (mul_le_mul_of_nonneg_right hrat hk'.le).trans_lt hgap
  have hsnap : (x : ℝ) * r = (p : ℝ) * m - (q : ℝ) * n := by
    simpa only [r, t, Int.cast_mul, Int.cast_sub, Int.cast_natCast, mul_div_assoc]
      using rational_eq_int hk' (hlt.trans (by norm_num : (1 : ℝ) / 2 < 1))

  -- Now `p` times the corrected residual equals `q` times the second residual in ℝ.
  have he : (p : ℝ) * (q * θ x - x * γ - m) - x * β = (q : ℝ) * (p * θ x - x * α - n) := by
    dsimp only [β, b]
    linear_combination hsnap
  refine ⟨m, ?_⟩
  calc
    _ = |(q : ℝ) * (p * θ x - x * α - n) / p| := by
      congr 1
      apply (eq_div_iff hp'.ne').2
      rw [← he]
      field_simp [hp'.ne']
      ring
    _ = (q : ℝ) * |(p : ℝ) * θ x - x * α - n| / p := by
      simp only [abs_div, abs_mul, Nat.abs_cast]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg q)) hp'.le

end E773.Pin
