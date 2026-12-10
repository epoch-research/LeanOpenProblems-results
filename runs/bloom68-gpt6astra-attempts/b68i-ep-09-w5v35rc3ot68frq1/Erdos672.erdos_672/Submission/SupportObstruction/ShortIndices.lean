import Submission.SupportObstruction.SixIndices
import Submission.SupportObstruction.SignedQuartic

/-!
# Short divisor-support obstructions

The five distances `1,2,3,5,10` obstruct an endpoint anchor. For an internal
anchor, the distances `-1,1,2,3,4` suffice. The coefficients are arbitrary
natural divisors of the respective absolute distances, not necessarily
squarefree. Both obstructions allow either sign of the difference.
-/

namespace Erdos672.SupportObstruction

private lemma short_square_mod_sixteen (x : ℤ) :
    x ^ 2 % 16 = 0 ∨ x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 4 ∨ x ^ 2 % 16 = 9 := by
  have hlo := Int.emod_nonneg x (by decide : (16 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 16)
  rw [sq, Int.mul_emod]
  interval_cases x % 16 <;> norm_num

private lemma short_coprime_parity {N D : ℤ} (hcop : Int.gcd N D = 1) :
    N % 2 = 1 ∨ D % 2 = 1 := by
  by_contra hh
  have hNe : (2 : ℤ) ∣ N := by omega
  have hDe : (2 : ℤ) ∣ D := by omega
  have hg : (2 : ℕ) ∣ Int.gcd N D := Int.dvd_gcd hNe hDe
  norm_num [hcop] at hg

/-- The same first-three calculation as in `SixIndices`, repeated here because
that implementation helper is private. -/
private lemma short_first_three {N D : ℤ} {a₂ a₃ : ℕ} {x₁ x₂ x₃ : ℤ}
    (hpar : N % 2 = 1 ∨ D % 2 = 1)
    (ha₂ : a₂ ∣ 2) (ha₃ : a₃ ∣ 3)
    (h₁ : N + D = x₁ ^ 2) (h₂ : N + 2 * D = a₂ * x₂ ^ 2)
    (h₃ : N + 3 * D = a₃ * x₃ ^ 2) :
    (a₂ = 1 ∧ a₃ = 1 ∧ N % 8 = 1 ∧ D % 8 = 0) ∨
    (a₂ = 2 ∧ a₃ = 3 ∧ N % 16 = 0 ∧ D % 8 = 1) := by
  have hs₁ := short_square_mod_sixteen x₁
  have hs₂ := short_square_mod_sixteen x₂
  have hs₃ := short_square_mod_sixteen x₃
  rcases (Nat.dvd_prime Nat.prime_two).mp ha₂ with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha₃ with rfl | rfl <;>
    norm_num at h₂ h₃ ⊢ <;> omega

private lemma short_dvd_ten_cases {a : ℕ} (ha : a ∣ 10) :
    a = 1 ∨ a = 2 ∨ a = 5 ∨ a = 10 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 10) ha
  interval_cases a <;> norm_num at ha <;> norm_num

private lemma short_dvd_four_cases {a : ℕ} (ha : a ∣ 4) :
    a = 1 ∨ a = 2 ∨ a = 4 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 4) ha
  interval_cases a <;> norm_num at ha <;> norm_num

/-- The five distances required at an endpoint anchor. -/
def shortSupportIndices : Finset ℕ := {1, 2, 3, 5, 10}

lemma shortSupportIndices_le_ten {r : ℕ} (hr : r ∈ shortSupportIndices) : r ≤ 10 := by
  simp only [shortSupportIndices, Finset.mem_insert, Finset.mem_singleton] at hr
  omega

/-- Five-index support obstruction for a positive primitive integer progression.
The difference may be negative, and coefficients need only divide the indices. -/
theorem five_index_obstruction {N D : ℤ} (hN : 0 < N) (hD : D ≠ 0)
    (hcop : Int.gcd N D = 1)
    (hpos : ∀ r ∈ shortSupportIndices, 0 < N + (r : ℤ) * D)
    (hsq : ∀ r ∈ shortSupportIndices, ∃ a x : ℕ,
      a ∣ r ∧ N + (r : ℤ) * D = (a : ℤ) * (x : ℤ) ^ 2) : False := by
  obtain ⟨a₁, x₁, ha₁, h₁⟩ := hsq 1 (by decide)
  obtain ⟨a₂, x₂, ha₂, h₂⟩ := hsq 2 (by decide)
  obtain ⟨a₃, x₃, ha₃, h₃⟩ := hsq 3 (by decide)
  obtain ⟨a₅, x₅, ha₅, h₅⟩ := hsq 5 (by decide)
  obtain ⟨a₁₀, x₁₀, ha₁₀, h₁₀⟩ := hsq 10 (by decide)
  have ha₁' := Nat.dvd_one.mp ha₁
  subst a₁
  norm_num only [Nat.cast_one, one_mul] at h₁
  have hs₅ := short_square_mod_sixteen (x₅ : ℤ)
  have hs₁₀ := short_square_mod_sixteen (x₁₀ : ℤ)
  have hLast : 0 < N + 10 * D := by simpa using hpos 10 (by decide)
  rcases short_first_three (short_coprime_parity hcop) ha₂ ha₃ h₁ h₂ h₃ with
    ⟨rfl, rfl, hN8, hD8⟩ | ⟨rfl, rfl, hN16, hD8⟩
  · have ha₅' : a₅ = 1 := by
      clear * - ha₅ h₅ hN8 hD8 hs₅
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ha₅ with rfl | rfl <;>
        norm_num at h₅ ⊢
      omega
    have ha₁₀' : a₁₀ = 1 := by
      clear * - ha₁₀ h₁₀ hN8 hD8 hs₁₀
      rcases short_dvd_ten_cases ha₁₀ with rfl | rfl | rfl | rfl <;>
        norm_num at h₁₀ ⊢ <;> omega
    subst a₅
    subst a₁₀
    norm_num only [Nat.cast_one, one_mul] at h₂ h₅ h₁₀
    apply RankQuartic.integer_quartic_ne_square hN hD hLast
      (q := (x₁ : ℤ) * x₂ * x₅ * x₁₀)
    rw [h₁, h₂, h₅, h₁₀]
    ring
  · have ha₅' : a₅ = 5 := by
      clear * - ha₅ h₅ hN16 hD8 hs₅
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ha₅ with rfl | rfl <;>
        norm_num at h₅ ⊢
      omega
    -- Here the tenth term is 10 mod 16, so the divisor 2 is already excluded.
    have ha₁₀' : a₁₀ = 10 := by
      clear * - ha₁₀ h₁₀ hN16 hD8 hs₁₀
      rcases short_dvd_ten_cases ha₁₀ with rfl | rfl | rfl | rfl <;>
        norm_num at h₁₀ ⊢ <;> omega
    subst a₅
    subst a₁₀
    norm_num only [Nat.cast_ofNat] at h₂ h₅ h₁₀
    apply RankQuartic.integer_quartic_ne_square hN hD hLast
      (q := 10 * (x₁ : ℤ) * x₂ * x₅ * x₁₀)
    rw [h₁, h₂, h₅, h₁₀]
    ring

/-- Besides the squares at offsets `-1` and `1`, an internal anchor needs
only these three further coefficient conditions on one side. -/
def internalSupportIndices : Finset ℕ := {2, 3, 4}

lemma internalSupportIndices_le_four {r : ℕ} (hr : r ∈ internalSupportIndices) :
    r ≤ 4 := by
  simp only [internalSupportIndices, Finset.mem_insert, Finset.mem_singleton] at hr
  omega

/-- Internal-anchor obstruction, with either sign of the difference.
The neighboring terms are squares; at offsets `2,3,4` the coefficients
are arbitrary natural divisors of those offsets. -/
theorem internal_anchor_obstruction {N D w x₁ : ℤ}
    (hN : 0 < N) (hD : D ≠ 0) (hcop : Int.gcd N D = 1)
    (_hPrev : 0 < N - D) (hLast : 0 < N + 4 * D)
    (hminus : N - D = w ^ 2) (h₁ : N + D = x₁ ^ 2)
    (hsq : ∀ r ∈ internalSupportIndices, ∃ a x : ℕ,
      a ∣ r ∧ N + (r : ℤ) * D = (a : ℤ) * (x : ℤ) ^ 2) : False := by
  obtain ⟨a₂, x₂, ha₂, h₂⟩ := hsq 2 (by decide)
  obtain ⟨a₃, x₃, ha₃, h₃⟩ := hsq 3 (by decide)
  obtain ⟨a₄, x₄, ha₄, h₄⟩ := hsq 4 (by decide)
  have hsminus := short_square_mod_sixteen w
  have hs₁ := short_square_mod_sixteen x₁
  -- The difference of the neighboring squares is 2*D, forcing D even.
  have hDe : D % 2 = 0 := by omega
  rcases short_first_three (short_coprime_parity hcop) ha₂ ha₃ h₁ h₂ h₃ with
    ⟨rfl, rfl, hN8, hD8⟩ | ⟨rfl, rfl, hN16, hD8⟩
  · have ha₄' : a₄ = 1 := by
      clear * - ha₄ h₄ hN8 hD8
      rcases short_dvd_four_cases ha₄ with rfl | rfl | rfl <;>
        norm_num at h₄ ⊢ <;> omega
    subst a₄
    norm_num only [Nat.cast_one, one_mul] at h₂ h₃ h₄
    exact no_four_squares_AP (A := N + D) (B := D)
      (w := x₁) (x := x₂) (y := x₃) (z := x₄)
      (by linarith only [hN, hLast])
      (by linarith only [hLast]) hD h₁
      (by nlinarith only [h₂]) (by nlinarith only [h₃]) (by nlinarith only [h₄])
  · omega

end Erdos672.SupportObstruction
