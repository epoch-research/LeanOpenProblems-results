import Submission.EulerFour

/-!
# Six-index support obstruction

The coefficient of the square at each of the indices `1, 2, 3, 4, 6, 12`
is only required to divide that index; it need not be squarefree.
-/

namespace Erdos672.SupportObstruction

/-- Euler's theorem transported to positive integer progressions. -/
lemma no_four_squares_pos {A B w x y z : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hw : A = w ^ 2) (hx : A + B = x ^ 2)
    (hy : A + 2 * B = y ^ 2) (hz : A + 3 * B = z ^ 2) : False := by
  have hAn : (A.toNat : ℤ) = A := Int.toNat_of_nonneg (le_of_lt hA)
  have hBn : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (le_of_lt hB)
  apply EulerFour.four_term_product_ne_square (n := A.toNat) (d := B.toNat)
    (q := (w * x * y * z).natAbs) (by omega) (by omega)
  have heq : (A.toNat : ℤ) * ((A.toNat : ℤ) + B.toNat) *
      ((A.toNat : ℤ) + 2 * B.toNat) * ((A.toNat : ℤ) + 3 * B.toNat) =
      ((w * x * y * z).natAbs : ℤ) ^ 2 := by
    rw [hAn, hBn, Int.natAbs_sq, hx, hy, hz, hw]
    ring
  exact_mod_cast heq

/-- Nonzero differences of either sign are allowed, by reversing if necessary. -/
lemma no_four_squares_AP {A B w x y z : ℤ} (hA : 0 < A)
    (hLast : 0 < A + 3 * B) (hB : B ≠ 0)
    (hw : A = w ^ 2) (hx : A + B = x ^ 2)
    (hy : A + 2 * B = y ^ 2) (hz : A + 3 * B = z ^ 2) : False := by
  rcases lt_or_gt_of_ne hB with hneg | hpos
  · exact no_four_squares_pos (A := A + 3 * B) (B := -B)
      (w := z) (x := y) (y := x) (z := w) hLast (by omega)
      hz (by nlinarith only [hy]) (by nlinarith only [hx]) (by nlinarith only [hw])
  · exact no_four_squares_pos hA hpos hw hx hy hz

private lemma square_mod_sixteen (x : ℤ) :
    x ^ 2 % 16 = 0 ∨ x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 4 ∨ x ^ 2 % 16 = 9 := by
  have hlo := Int.emod_nonneg x (by decide : (16 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 16)
  rw [sq, Int.mul_emod]
  interval_cases x % 16 <;> norm_num

/-- The first three terms force one of just two 2-adic coefficient patterns. -/
private lemma first_three {N D : ℤ} {a₂ a₃ : ℕ} {x₁ x₂ x₃ : ℤ}
    (hpar : N % 2 = 1 ∨ D % 2 = 1)
    (ha₂ : a₂ ∣ 2) (ha₃ : a₃ ∣ 3)
    (h₁ : N + D = x₁ ^ 2) (h₂ : N + 2 * D = a₂ * x₂ ^ 2)
    (h₃ : N + 3 * D = a₃ * x₃ ^ 2) :
    (a₂ = 1 ∧ a₃ = 1 ∧ N % 8 = 1 ∧ D % 8 = 0) ∨
    (a₂ = 2 ∧ a₃ = 3 ∧ N % 16 = 0 ∧ D % 8 = 1) := by
  have hs₁ := square_mod_sixteen x₁
  have hs₂ := square_mod_sixteen x₂
  have hs₃ := square_mod_sixteen x₃
  rcases (Nat.dvd_prime Nat.prime_two).mp ha₂ with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha₃ with rfl | rfl <;>
    norm_num at h₂ h₃ ⊢ <;> omega

private lemma dvd_four_cases {a : ℕ} (ha : a ∣ 4) : a = 1 ∨ a = 2 ∨ a = 4 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 4) ha
  interval_cases a <;> norm_num at ha <;> norm_num

private lemma dvd_six_cases {a : ℕ} (ha : a ∣ 6) :
    a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 6) ha
  interval_cases a <;> norm_num at ha <;> norm_num

private lemma dvd_twelve_cases {a : ℕ} (ha : a ∣ 12) :
    a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6 ∨ a = 12 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 12) ha
  interval_cases a <;> norm_num at ha <;> norm_num

/-- Only these six distances from the anchor are needed. -/
def supportIndices : Finset ℕ := {1, 2, 3, 4, 6, 12}

lemma supportIndices_le_twelve {r : ℕ} (hr : r ∈ supportIndices) : r ≤ 12 := by
  simp only [supportIndices, Finset.mem_insert, Finset.mem_singleton] at hr
  omega

/-- The six-index support obstruction for positive primitive integer APs.

The coefficients need not be squarefree. Positivity is required at the anchor
and at the six listed terms; the difference may have either sign.
-/
theorem six_index_obstruction {N D : ℤ} (hN : 0 < N) (hD : D ≠ 0)
    (hcop : Int.gcd N D = 1)
    (hpos : ∀ r ∈ supportIndices, 0 < N + (r : ℤ) * D)
    (hsq : ∀ r ∈ supportIndices, ∃ a x : ℕ,
      a ∣ r ∧ N + (r : ℤ) * D = (a : ℤ) * (x : ℤ) ^ 2) : False := by
  obtain ⟨a₁, x₁, ha₁, h₁⟩ := hsq 1 (by decide)
  obtain ⟨a₂, x₂, ha₂, h₂⟩ := hsq 2 (by decide)
  obtain ⟨a₃, x₃, ha₃, h₃⟩ := hsq 3 (by decide)
  obtain ⟨a₄, x₄, ha₄, h₄⟩ := hsq 4 (by decide)
  obtain ⟨a₆, x₆, ha₆, h₆⟩ := hsq 6 (by decide)
  obtain ⟨a₁₂, x₁₂, ha₁₂, h₁₂⟩ := hsq 12 (by decide)
  have ha₁' := Nat.dvd_one.mp ha₁
  subst a₁
  norm_num only [Nat.cast_one, one_mul] at h₁
  have hpar : N % 2 = 1 ∨ D % 2 = 1 := by
    by_contra hh
    have hNe : (2 : ℤ) ∣ N := by omega
    have hDe : (2 : ℤ) ∣ D := by omega
    have hg : (2 : ℕ) ∣ Int.gcd N D := Int.dvd_gcd hNe hDe
    norm_num [hcop] at hg
  have hs₄ := square_mod_sixteen (x₄ : ℤ)
  have hs₆ := square_mod_sixteen (x₆ : ℤ)
  have hs₁₂ := square_mod_sixteen (x₁₂ : ℤ)
  rcases first_three hpar ha₂ ha₃ h₁ h₂ h₃ with
    ⟨rfl, rfl, hN8, hD8⟩ | ⟨rfl, rfl, hN16, hD8⟩
  · have ha₄' : a₄ = 1 := by
      clear * - ha₄ h₄ hN8 hD8
      rcases dvd_four_cases ha₄ with rfl | rfl | rfl <;>
        norm_num at h₄ ⊢ <;> omega
    subst a₄
    norm_num only [Nat.cast_one, one_mul] at h₂ h₃ h₄
    exact no_four_squares_AP (A := N + D) (B := D)
      (w := x₁) (x := x₂) (y := x₃) (z := x₄)
      (by simpa using hpos 1 (by decide))
      (by have hp := hpos 4 (by decide); norm_num at hp; linarith only [hp])
      hD h₁ (by nlinarith only [h₂]) (by nlinarith only [h₃]) (by nlinarith only [h₄])
  · have ha₄' : a₄ = 1 ∨ a₄ = 4 := by
      clear * - ha₄ h₄ hN16 hD8 hs₄
      rcases dvd_four_cases ha₄ with rfl | rfl | rfl <;>
        norm_num at h₄ ⊢
      omega
    have ha₆' : a₆ = 6 := by
      clear * - ha₆ h₆ hN16 hD8 hs₆
      rcases dvd_six_cases ha₆ with rfl | rfl | rfl | rfl <;>
        norm_num at h₆ ⊢ <;> omega
    have ha₁₂' : a₁₂ = 3 ∨ a₁₂ = 12 := by
      clear * - ha₁₂ h₁₂ hN16 hD8 hs₁₂
      rcases dvd_twelve_cases ha₁₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at h₁₂ ⊢ <;> omega
    obtain ⟨z₄, hz₄⟩ : ∃ z : ℤ, N + 4 * D = z ^ 2 := by
      rcases ha₄' with rfl | rfl
      · exact ⟨x₄, by simpa using h₄⟩
      · exact ⟨2 * x₄, by norm_num at h₄; nlinarith only [h₄]⟩
    obtain ⟨z₁₂, hz₁₂⟩ : ∃ z : ℤ, N + 12 * D = 3 * z ^ 2 := by
      rcases ha₁₂' with rfl | rfl
      · exact ⟨x₁₂, by simpa using h₁₂⟩
      · exact ⟨2 * x₁₂, by norm_num at h₁₂; nlinarith only [h₁₂]⟩
    subst a₆
    norm_num only [Nat.cast_ofNat] at h₃ h₆
    apply no_four_squares_pos (A := 12 * N + 144 * D) (B := 12 * N)
      (w := 6 * z₁₂) (x := 12 * x₆) (y := 6 * z₄) (z := 12 * x₃)
    · have := hpos 12 (by decide)
      norm_num only [Nat.cast_ofNat] at this
      omega
    · omega
    · nlinarith only [hz₁₂]
    · nlinarith only [h₆]
    · nlinarith only [hz₄]
    · nlinarith only [h₃]

end Erdos672.SupportObstruction
