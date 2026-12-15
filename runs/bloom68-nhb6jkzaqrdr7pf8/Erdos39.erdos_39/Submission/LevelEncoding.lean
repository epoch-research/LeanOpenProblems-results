import FormalConjecturesUtil
import Submission.Asymptotics
import Submission.NoCarry
import Submission.Parabola

/-!
# Interleaved Mixed-Radix Level Encoding and Signed Digit Uniqueness (Step C of Theorem 41)
-/

namespace Erdos39

open Finset

/-- Signed mixed-radix evaluation `∑ s ∈ range n, d s * (placeWeight B s : ℤ)`. -/
def signedMixedRadix (B : ℕ → ℕ) (n : ℕ) (d : ℕ → ℤ) : ℤ :=
  ∑ s ∈ range n, d s * (placeWeight B s : ℤ)

@[simp]
lemma signedMixedRadix_zero (B : ℕ → ℕ) (d : ℕ → ℤ) : signedMixedRadix B 0 d = 0 := by
  simp [signedMixedRadix]

lemma signedMixedRadix_succ (B : ℕ → ℕ) (n : ℕ) (d : ℕ → ℤ) :
    signedMixedRadix B (n + 1) d = signedMixedRadix B n d + d n * (placeWeight B n : ℤ) := by
  simp [signedMixedRadix, sum_range_succ]

lemma signedMixedRadix_sub (B : ℕ → ℕ) (n : ℕ) (d₁ d₂ : ℕ → ℤ) :
    signedMixedRadix B n d₁ - signedMixedRadix B n d₂ =
      signedMixedRadix B n (fun s => d₁ s - d₂ s) := by
  simp only [signedMixedRadix, ← sum_sub_distrib, sub_mul]

/-- Upper bound on the magnitude of a signed mixed-radix integer:
if `2 * |d s| < B s` for all `s < n`, then `2 * |signedMixedRadix B n d| < placeWeight B n`. -/
lemma abs_signedMixedRadix_lt_half {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) (n : ℕ) (d : ℕ → ℤ)
    (hd : ∀ s < n, 2 * |d s| < (B s : ℤ)) :
    2 * |signedMixedRadix B n d| < (placeWeight B n : ℤ) := by
  induction n with
  | zero =>
    simp [placeWeight_zero]
  | succ n ih =>
    rw [signedMixedRadix_succ, placeWeight_succ, Nat.cast_mul]
    have hlt1 : 2 * |signedMixedRadix B n d| < (placeWeight B n : ℤ) :=
      ih (fun s hs => hd s (Nat.lt_succ_of_lt hs))
    have hlt2 : 2 * |d n| + 1 ≤ (B n : ℤ) := by
      have := hd n (Nat.lt_succ_self n)
      omega
    have hWn_pos : (0 : ℤ) < (placeWeight B n : ℤ) := by
      exact_mod_cast placeWeight_pos hB n
    have htri := abs_add_le (signedMixedRadix B n d) (d n * (placeWeight B n : ℤ))
    rw [abs_mul, abs_of_pos hWn_pos] at htri
    nlinarith

/-- Signed mixed-radix uniqueness (Step C of Theorem 41):
if `2 * |d₁ s - d₂ s| < B s` for all `s < n`, then
`signedMixedRadix B n d₁ = signedMixedRadix B n d₂` implies `d₁ s = d₂ s` for all `s < n`. -/
theorem signedMixedRadix_inj {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) (n : ℕ) {d₁ d₂ : ℕ → ℤ}
    (hdiff : ∀ s < n, 2 * |d₁ s - d₂ s| < (B s : ℤ))
    (heq : signedMixedRadix B n d₁ = signedMixedRadix B n d₂) :
    ∀ s < n, d₁ s = d₂ s := by
  induction n with
  | zero =>
    intro s hs
    exact False.elim (Nat.not_lt_zero s hs)
  | succ n ih =>
    rw [signedMixedRadix_succ, signedMixedRadix_succ] at heq
    have hsub : signedMixedRadix B n (fun s => d₁ s - d₂ s) +
        (d₁ n - d₂ n) * (placeWeight B n : ℤ) = 0 := by
      rw [← signedMixedRadix_sub]
      linarith
    have hlt_rem : 2 * |signedMixedRadix B n (fun s => d₁ s - d₂ s)| < (placeWeight B n : ℤ) :=
      abs_signedMixedRadix_lt_half hB n (fun s => d₁ s - d₂ s)
        (fun s hs => hdiff s (Nat.lt_succ_of_lt hs))
    have hWn_pos : (0 : ℤ) < (placeWeight B n : ℤ) := by
      exact_mod_cast placeWeight_pos hB n
    have hdn_eq : d₁ n = d₂ n := by
      by_contra hne
      have hpos : 0 < |d₁ n - d₂ n| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hge1 : 1 ≤ |d₁ n - d₂ n| := by omega
      have heq_abs : |(d₁ n - d₂ n) * (placeWeight B n : ℤ)| =
          |signedMixedRadix B n (fun s => d₁ s - d₂ s)| := by
        have hneg : (d₁ n - d₂ n) * (placeWeight B n : ℤ) =
            -signedMixedRadix B n (fun s => d₁ s - d₂ s) := by linarith
        rw [hneg, abs_neg]
      rw [abs_mul, abs_of_pos hWn_pos] at heq_abs
      nlinarith
    have heq_n : signedMixedRadix B n d₁ = signedMixedRadix B n d₂ := by
      have : d₁ n * (placeWeight B n : ℤ) = d₂ n * (placeWeight B n : ℤ) := by rw [hdn_eq]
      linarith
    have hrec := ih (fun s hs => hdiff s (Nat.lt_succ_of_lt hs)) heq_n
    intro s hs
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hslt
    · exact hdn_eq
    · exact hrec s hslt

/-- Joint Digit Recovery Theorem (Step C of Theorem 41):
Given `E = signedMixedRadix B n (fun s => a * x s - b * y s)` where `Nat.Coprime a b`
and `y s < a`, `2 * (a * x s + b * y s) < B s`, `E` uniquely determines both `x s` and `y s`
for all `s < n`. -/
theorem stepC_joint_digit_uniqueness {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) (n : ℕ)
    {a b : ℕ} (hcop : Nat.Coprime a b) (ha : 0 < a)
    {x₁ x₂ y₁ y₂ : ℕ → ℕ}
    (hy₁ : ∀ s < n, y₁ s < a) (hy₂ : ∀ s < n, y₂ s < a)
    (hB_bound : ∀ s < n, 2 * ((a : ℤ) * (x₁ s : ℤ) + (a : ℤ) * (x₂ s : ℤ) +
      (b : ℤ) * (y₁ s : ℤ) + (b : ℤ) * (y₂ s : ℤ)) < (B s : ℤ))
    (hE : signedMixedRadix B n (fun s => (a : ℤ) * (x₁ s : ℤ) - (b : ℤ) * (y₁ s : ℤ)) =
          signedMixedRadix B n (fun s => (a : ℤ) * (x₂ s : ℤ) - (b : ℤ) * (y₂ s : ℤ))) :
    ∀ s < n, x₁ s = x₂ s ∧ y₁ s = y₂ s := by
  have hdigits := signedMixedRadix_inj hB n (fun s hs => by
    have hb := hB_bound s hs
    have hx1 : (0 : ℤ) ≤ (a : ℤ) * (x₁ s : ℤ) := by positivity
    have hx2 : (0 : ℤ) ≤ (a : ℤ) * (x₂ s : ℤ) := by positivity
    have hy1 : (0 : ℤ) ≤ (b : ℤ) * (y₁ s : ℤ) := by positivity
    have hy2 : (0 : ℤ) ≤ (b : ℤ) * (y₂ s : ℤ) := by positivity
    rcases le_total (((a : ℤ) * (x₁ s : ℤ) - (b : ℤ) * (y₁ s : ℤ)) -
        ((a : ℤ) * (x₂ s : ℤ) - (b : ℤ) * (y₂ s : ℤ))) 0 with hle | hge
    · rw [abs_of_nonpos hle]
      linarith
    · rw [abs_of_nonneg hge]
      linarith) hE
  intro s hs
  exact coprime_linear_comb_inj hcop ha (hy₁ s hs) (hy₂ s hs) (hdigits s hs)


/-- Base-3 Level-Marker Uniqueness Lemma (Theorem 44):
If the Kronecker delta digit `if s = k then 1 else 0` satisfies
`(if s = k₁ then 1 else 0) + (if s = k₂ then 1 else 0) =
 (if s = j₁ then 1 else 0) + (if s = j₂ then 1 else 0)` for all `s`,
then `(k₁ = j₁ ∧ k₂ = j₂) ∨ (k₁ = j₂ ∧ k₂ = j₁)`. -/
theorem level_marker_eq {k₁ k₂ j₁ j₂ : ℕ}
    (h : ∀ s, (if s = k₁ then (1 : ℕ) else 0) + (if s = k₂ then 1 else 0) =
              (if s = j₁ then 1 else 0) + (if s = j₂ then 1 else 0)) :
    (k₁ = j₁ ∧ k₂ = j₂) ∨ (k₁ = j₂ ∧ k₂ = j₁) := by
  have hk₁ := h k₁
  have hk₂ := h k₂
  have hj₁ := h j₁
  have hj₂ := h j₂
  by_cases h1 : k₁ = j₁
  · left
    refine ⟨h1, ?_⟩
    by_cases h2 : k₂ = j₂
    · exact h2
    · exfalso
      simp [h1, h2] at hk₂
  · right
    have hk₁_j₂ : k₁ = j₂ := by
      by_contra hne
      simp [h1, hne] at hk₁
    refine ⟨hk₁_j₂, ?_⟩
    by_cases h2 : k₂ = j₁
    · exact h2
    · exfalso
      simp [hk₁_j₂, h2] at hk₂

/-- Combined Step A + Step B + Step C Uniqueness Theorem (Theorem 41 & Theorem 47):
For fixed `(d, qk)` with `d > 0`:
- Step A (`quotient_unique_of_close`) uniquely determines the top block `Y` from `qk * Pk = Y * Step + R`,
- Step B (`quotient_unique_of_coprime`) uniquely determines `qj` from `d ∣ R - qj * Pj`,
- Step C (`stepC_joint_digit_uniqueness`) uniquely determines all joint coordinate sums `x s` and `y s`. -/
theorem stepABC_collision_unique {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) (j : ℕ)
    {a b Pj d : ℕ} (hcop_ab : Nat.Coprime a b) (ha : 0 < a)
    (hcop_Pjd : Nat.Coprime Pj d)
    {Step T : ℤ} {Y₁ Y₂ : ℤ} {qj₁ qj₂ : ℕ}
    {x₁ x₂ y₁ y₂ : ℕ → ℕ}
    (hStep_close₁ : 2 * |Y₁ * Step - T| < Step)
    (hStep_close₂ : 2 * |Y₂ * Step - T| < Step)
    (hqj₁ : qj₁ < d) (hqj₂ : qj₂ < d)
    (hR₁ : T - Y₁ * Step =
      (d : ℤ) * signedMixedRadix B j (fun s => (a : ℤ) * (x₁ s : ℤ) - (b : ℤ) * (y₁ s : ℤ)) +
      (Pj : ℤ) * (qj₁ : ℤ))
    (hR₂ : T - Y₂ * Step =
      (d : ℤ) * signedMixedRadix B j (fun s => (a : ℤ) * (x₂ s : ℤ) - (b : ℤ) * (y₂ s : ℤ)) +
      (Pj : ℤ) * (qj₂ : ℤ))
    (hy₁ : ∀ s < j, y₁ s < a) (hy₂ : ∀ s < j, y₂ s < a)
    (hB_bound : ∀ s < j, 2 * ((a : ℤ) * (x₁ s : ℤ) + (a : ℤ) * (x₂ s : ℤ) +
      (b : ℤ) * (y₁ s : ℤ) + (b : ℤ) * (y₂ s : ℤ)) < (B s : ℤ)) :
    Y₁ = Y₂ ∧ qj₁ = qj₂ ∧ (∀ s < j, x₁ s = x₂ s ∧ y₁ s = y₂ s) := by
  have hY : Y₁ = Y₂ := quotient_unique_of_close hStep_close₁ hStep_close₂
  have hR_eq : T - Y₁ * Step = T - Y₂ * Step := by rw [hY]
  have hdvd : (d : ℤ) ∣ (Pj : ℤ) * (qj₁ : ℤ) - (Pj : ℤ) * (qj₂ : ℤ) := by
    refine ⟨signedMixedRadix B j (fun s => (a : ℤ) * (x₂ s : ℤ) - (b : ℤ) * (y₂ s : ℤ)) -
            signedMixedRadix B j (fun s => (a : ℤ) * (x₁ s : ℤ) - (b : ℤ) * (y₁ s : ℤ)), ?_⟩
    linarith
  have hqj : qj₁ = qj₂ := quotient_unique_of_coprime hcop_Pjd hqj₁ hqj₂ hdvd
  have hd_pos : (0 : ℤ) < (d : ℤ) := by
    have : 0 < d := Nat.pos_of_ne_zero (by omega)
    exact_mod_cast this
  have hE : signedMixedRadix B j (fun s => (a : ℤ) * (x₁ s : ℤ) - (b : ℤ) * (y₁ s : ℤ)) =
            signedMixedRadix B j (fun s => (a : ℤ) * (x₂ s : ℤ) - (b : ℤ) * (y₂ s : ℤ)) := by
    have hmul : (d : ℤ) * signedMixedRadix B j (fun s => (a : ℤ) * (x₁ s : ℤ) - (b : ℤ) * (y₁ s : ℤ)) =
                (d : ℤ) * signedMixedRadix B j (fun s => (a : ℤ) * (x₂ s : ℤ) - (b : ℤ) * (y₂ s : ℤ)) := by
      have hPj_eq : (Pj : ℤ) * (qj₁ : ℤ) = (Pj : ℤ) * (qj₂ : ℤ) := by rw [hqj]
      linarith
    exact mul_left_cancel₀ (ne_of_gt hd_pos) hmul
  exact ⟨hY, hqj, stepC_joint_digit_uniqueness hB j hcop_ab ha hy₁ hy₂ hB_bound hE⟩

/-- Outer mixed-radix base sequence interleaving quadratic digits (`3 * s`),
linear coordinate digits (`3 * s + 1`), and base-3 level markers (`3 * s + 2`). -/
def outerBase (p m : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 3 = 0 then 2 * p (n / 3)
  else if n % 3 = 1 then 2 * m (n / 3)
  else 3

/-- Interleaved digit sequence for a level-`k` element with coordinate tuple `u`
and quadratic residue `W`. -/
def levelDigits (p : ℕ → ℕ) (k : ℕ) (u : ℕ → ℕ) (W : ℕ) (n : ℕ) : ℕ :=
  if n % 3 = 0 then extractDigit p W (n / 3)
  else if n % 3 = 1 then u (n / 3)
  else if n / 3 = k then 1 else 0

/-- Mixed-radix integer encoding of a level-`k` element truncated at `3 * N` digits. -/
def encodeLevel (p m : ℕ → ℕ) (N k : ℕ) (u : ℕ → ℕ) (W : ℕ) : ℕ :=
  mixedRadix (outerBase p m) (3 * N) (levelDigits p k u W)

lemma levelDigits_add_lt_outerBase {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {N k₁ k₂ : ℕ} {u₁ u₂ : ℕ → ℕ} {W₁ W₂ : ℕ}
    (hu₁ : ∀ s < N, u₁ s < m s) (hu₂ : ∀ s < N, u₂ s < m s) :
    ∀ n < 3 * N,
      levelDigits p k₁ u₁ W₁ n + levelDigits p k₂ u₂ W₂ n < outerBase p m n := by
  intro n hn
  have hs : n / 3 < N := by omega
  unfold levelDigits outerBase
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · simp [h0]
    have hlt1 := extractDigit_lt hp W₁ (n / 3)
    have hlt2 := extractDigit_lt hp W₂ (n / 3)
    omega
  · simp [h1]
    have hlt1 := hu₁ (n / 3) hs
    have hlt2 := hu₂ (n / 3) hs
    omega
  · simp [h2]
    split_ifs <;> omega

/-- Master Unpacking Theorem for `encodeLevel`:
Any 4-tuple sum equality `encodeLevel ... + encodeLevel ... = encodeLevel ... + encodeLevel ...`
automatically unpacks into:
1. Level-index multiset equality `(k₁ = j₁ ∧ k₂ = j₂) ∨ (k₁ = j₂ ∧ k₂ = j₁)`,
2. Coordinatewise linear sum equality `u₁ s + u₂ s = u₃ s + u₄ s` for all `s < N`,
3. Exact quadratic integer sum equality `W₁ + W₂ = W₃ + W₄`. -/
theorem encodeLevel_add_unpacked {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {N k₁ k₂ j₁ j₂ : ℕ} (hk₁ : k₁ < N) (hk₂ : k₂ < N) (hj₁ : j₁ < N) (hj₂ : j₂ < N)
    {u₁ u₂ u₃ u₄ : ℕ → ℕ} {W₁ W₂ W₃ W₄ : ℕ}
    (hu₁ : ∀ s < N, u₁ s < m s) (hu₂ : ∀ s < N, u₂ s < m s)
    (hu₃ : ∀ s < N, u₃ s < m s) (hu₄ : ∀ s < N, u₄ s < m s)
    (hW₁ : W₁ < placeWeight p N) (hW₂ : W₂ < placeWeight p N)
    (hW₃ : W₃ < placeWeight p N) (hW₄ : W₄ < placeWeight p N)
    (heq : encodeLevel p m N k₁ u₁ W₁ + encodeLevel p m N k₂ u₂ W₂ =
           encodeLevel p m N j₁ u₃ W₃ + encodeLevel p m N j₂ u₄ W₄) :
    ((k₁ = j₁ ∧ k₂ = j₂) ∨ (k₁ = j₂ ∧ k₂ = j₁)) ∧
    (∀ s < N, u₁ s + u₂ s = u₃ s + u₄ s) ∧
    W₁ + W₂ = W₃ + W₄ := by
  have hdigits := (mixedRadix_add_eq_iff (3 * N)
    (levelDigits_add_lt_outerBase hp hu₁ hu₂)
    (levelDigits_add_lt_outerBase hp hu₃ hu₄)).mp heq
  refine ⟨?_, ?_, ?_⟩
  · apply level_marker_eq
    intro s
    by_cases hs : s < N
    · have h := hdigits (3 * s + 2) (by omega)
      have hmod0 : (3 * s + 2) % 3 ≠ 0 := by omega
      have hmod1 : (3 * s + 2) % 3 ≠ 1 := by omega
      have hdiv : (3 * s + 2) / 3 = s := by omega
      simpa [levelDigits, hmod0, hmod1, hdiv] using h
    · have h1 : s ≠ k₁ := by omega
      have h2 : s ≠ k₂ := by omega
      have h3 : s ≠ j₁ := by omega
      have h4 : s ≠ j₂ := by omega
      simp [h1, h2, h3, h4]
  · intro s hs
    have h := hdigits (3 * s + 1) (by omega)
    have hmod0 : (3 * s + 1) % 3 ≠ 0 := by omega
    have hmod1 : (3 * s + 1) % 3 = 1 := by omega
    have hdiv : (3 * s + 1) / 3 = s := by omega
    simpa [levelDigits, hmod0, hmod1, hdiv] using h
  · apply extractDigit_sum_eq hp hW₁ hW₂ hW₃ hW₄
    intro s hs
    have h := hdigits (3 * s) (by omega)
    have hmod0 : (3 * s) % 3 = 0 := by omega
    have hdiv : (3 * s) / 3 = s := by omega
    simpa [levelDigits, hmod0, hdiv] using h

/-- Same-Level Sidon Theorem for `encodeLevel`:
When `k₁ = k₂ = j₁ = j₂ = k` and `Wᵢ = (mixedRadix m N uᵢ)^2 % P` with `P > placeWeight m N` prime,
any 4-tuple sum equality implies `(∀ s < N, u₁ s = u₃ s) ∨ (∀ s < N, u₁ s = u₄ s)`. -/
theorem encodeLevel_same_level_sidon {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {N k P : ℕ} (hk : k < N) (hP : Nat.Prime P) (hP2 : 2 < P)
    (hP_gt : placeWeight m N ≤ P) (hP_lt : P ≤ placeWeight p N)
    {u₁ u₂ u₃ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s < N, u₁ s < m s) (hu₂ : ∀ s < N, u₂ s < m s)
    (hu₃ : ∀ s < N, u₃ s < m s) (hu₄ : ∀ s < N, u₄ s < m s)
    (heq : encodeLevel p m N k u₁ ((mixedRadix m N u₁) ^ 2 % P) +
           encodeLevel p m N k u₂ ((mixedRadix m N u₂) ^ 2 % P) =
           encodeLevel p m N k u₃ ((mixedRadix m N u₃) ^ 2 % P) +
           encodeLevel p m N k u₄ ((mixedRadix m N u₄) ^ 2 % P)) :
    (∀ s < N, u₁ s = u₃ s) ∨ (∀ s < N, u₁ s = u₄ s) := by
  have hP_pos : 0 < P := Nat.Prime.pos hP
  have hW_lt : ∀ x : ℕ, x ^ 2 % P < placeWeight p N :=
    fun x => lt_of_lt_of_le (Nat.mod_lt _ hP_pos) hP_lt
  obtain ⟨_, hu_sum, hW_sum⟩ := encodeLevel_add_unpacked hp hk hk hk hk
    hu₁ hu₂ hu₃ hu₄ (hW_lt _) (hW_lt _) (hW_lt _) (hW_lt _) heq
  have hX_sum : mixedRadix m N u₁ + mixedRadix m N u₂ =
                mixedRadix m N u₃ + mixedRadix m N u₄ := by
    rw [mixedRadix_add, mixedRadix_add]
    exact mixedRadix_eq_of_DigitsEq m N hu_sum
  have hx₁ : mixedRadix m N u₁ < P := lt_of_lt_of_le (mixedRadix_lt_placeWeight N u₁ hu₁) hP_gt
  have hx₃ : mixedRadix m N u₃ < P := lt_of_lt_of_le (mixedRadix_lt_placeWeight N u₃ hu₃) hP_gt
  have hx₄ : mixedRadix m N u₄ < P := lt_of_lt_of_le (mixedRadix_lt_placeWeight N u₄ hu₄) hP_gt
  have hor := parabola_mod_prime_sidon hP hP2 hx₁ hx₃ hx₄ hX_sum hW_sum
  rcases hor with h13 | h14
  · left
    exact (mixedRadix_inj N hu₁ hu₃).mp h13
  · right
    exact (mixedRadix_inj N hu₁ hu₄).mp h14

/-- Shared-Prime Cross-Level Sidon Theorem for `encodeLevel`:
When level `k` and level `j` share prime `P` and `mixedRadix m N u₂, mixedRadix m N u₄ < Mj ≤ mixedRadix m N u₁`,
any 4-tuple sum equality implies `(∀ s < N, u₁ s = u₃ s) ∧ (∀ s < N, u₂ s = u₄ s)`. -/
theorem encodeLevel_shared_prime_cross_level {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {N k j P Mj : ℕ} (hk : k < N) (hj : j < N) (hP : Nat.Prime P) (hP2 : 2 < P)
    (hP_gt : placeWeight m N ≤ P) (hP_lt : P ≤ placeWeight p N)
    {u₁ u₂ u₃ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s < N, u₁ s < m s) (hu₂ : ∀ s < N, u₂ s < m s)
    (hu₃ : ∀ s < N, u₃ s < m s) (hu₄ : ∀ s < N, u₄ s < m s)
    (hx₁_ge : Mj ≤ mixedRadix m N u₁) (hx₄_lt : mixedRadix m N u₄ < Mj)
    (heq : encodeLevel p m N k u₁ ((mixedRadix m N u₁) ^ 2 % P) +
           encodeLevel p m N j u₂ ((mixedRadix m N u₂) ^ 2 % P) =
           encodeLevel p m N k u₃ ((mixedRadix m N u₃) ^ 2 % P) +
           encodeLevel p m N j u₄ ((mixedRadix m N u₄) ^ 2 % P)) :
    (∀ s < N, u₁ s = u₃ s) ∧ (∀ s < N, u₂ s = u₄ s) := by
  have hP_pos : 0 < P := Nat.Prime.pos hP
  have hW_lt : ∀ x : ℕ, x ^ 2 % P < placeWeight p N :=
    fun x => lt_of_lt_of_le (Nat.mod_lt _ hP_pos) hP_lt
  obtain ⟨_, hu_sum, hW_sum⟩ := encodeLevel_add_unpacked hp hk hj hk hj
    hu₁ hu₂ hu₃ hu₄ (hW_lt _) (hW_lt _) (hW_lt _) (hW_lt _) heq
  have hX_sum : mixedRadix m N u₁ + mixedRadix m N u₂ =
                mixedRadix m N u₃ + mixedRadix m N u₄ := by
    rw [mixedRadix_add, mixedRadix_add]
    exact mixedRadix_eq_of_DigitsEq m N hu_sum
  have hx₁ : mixedRadix m N u₁ < P := lt_of_lt_of_le (mixedRadix_lt_placeWeight N u₁ hu₁) hP_gt
  have hx₃ : mixedRadix m N u₃ < P := lt_of_lt_of_le (mixedRadix_lt_placeWeight N u₃ hu₃) hP_gt
  obtain ⟨h13, h24⟩ := parabola_mod_prime_cross_level hP hP2 hx₁ hx₃ hx₄_lt hx₁_ge hX_sum hW_sum
  exact ⟨(mixedRadix_inj N hu₁ hu₃).mp h13, (mixedRadix_inj N hu₂ hu₄).mp h24⟩

/-- Cross-Level Pair Uniqueness Theorem for `encodeLevel` (Way 2 / Theorem 35.2):
For any fixed pair `(u₂, u₄)` at level `j`, at most one non-trivial pair `(u₁, u₃)` at level `k`
(with `mixedRadix m N u₁ ≠ mixedRadix m N u₃`) can collide with `(u₂, u₄)`. -/
theorem encodeLevel_way2_cross_level_unique {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {N k j Pk W₂ W₄ : ℕ} (hk : k < N) (hj : j < N) (hPk : Nat.Prime Pk) (hPk2 : 2 < Pk)
    (hPk_gt : placeWeight m N ≤ Pk / 2) (hPk_lt : Pk ≤ placeWeight p N)
    {u₁ u₃ u₁' u₃' u₂ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s < N, u₁ s < m s) (hu₃ : ∀ s < N, u₃ s < m s)
    (hu₁' : ∀ s < N, u₁' s < m s) (hu₃' : ∀ s < N, u₃' s < m s)
    (hu₂ : ∀ s < N, u₂ s < m s) (hu₄ : ∀ s < N, u₄ s < m s)
    (hW₂ : W₂ < placeWeight p N) (hW₄ : W₄ < placeWeight p N)
    (hne : mixedRadix m N u₁ ≠ mixedRadix m N u₃)
    (heq₁ : encodeLevel p m N k u₁ ((mixedRadix m N u₁) ^ 2 % Pk) +
            encodeLevel p m N j u₂ W₂ =
            encodeLevel p m N k u₃ ((mixedRadix m N u₃) ^ 2 % Pk) +
            encodeLevel p m N j u₄ W₄)
    (heq₂ : encodeLevel p m N k u₁' ((mixedRadix m N u₁') ^ 2 % Pk) +
            encodeLevel p m N j u₂ W₂ =
            encodeLevel p m N k u₃' ((mixedRadix m N u₃') ^ 2 % Pk) +
            encodeLevel p m N j u₄ W₄) :
    (∀ s < N, u₁ s = u₁' s) ∧ (∀ s < N, u₃ s = u₃' s) := by
  have hPk_pos : 0 < Pk := Nat.Prime.pos hPk
  have hW_lt : ∀ x : ℕ, x ^ 2 % Pk < placeWeight p N :=
    fun x => lt_of_lt_of_le (Nat.mod_lt _ hPk_pos) hPk_lt
  obtain ⟨_, hu_sum₁, hW_sum₁⟩ := encodeLevel_add_unpacked hp hk hj hk hj
    hu₁ hu₂ hu₃ hu₄ (hW_lt _) hW₂ (hW_lt _) hW₄ heq₁
  obtain ⟨_, hu_sum₂, hW_sum₂⟩ := encodeLevel_add_unpacked hp hk hj hk hj
    hu₁' hu₂ hu₃' hu₄ (hW_lt _) hW₂ (hW_lt _) hW₄ heq₂
  have hX_sum₁ : mixedRadix m N u₁ + mixedRadix m N u₂ =
                 mixedRadix m N u₃ + mixedRadix m N u₄ := by
    rw [mixedRadix_add, mixedRadix_add]
    exact mixedRadix_eq_of_DigitsEq m N hu_sum₁
  have hX_sum₂ : mixedRadix m N u₁' + mixedRadix m N u₂ =
                 mixedRadix m N u₃' + mixedRadix m N u₄ := by
    rw [mixedRadix_add, mixedRadix_add]
    exact mixedRadix_eq_of_DigitsEq m N hu_sum₂
  have hd_eq : (mixedRadix m N u₁ : ℤ) - (mixedRadix m N u₃ : ℤ) =
               (mixedRadix m N u₁' : ℤ) - (mixedRadix m N u₃' : ℤ) := by omega
  have hx₁ : mixedRadix m N u₁ < Pk / 2 := lt_of_lt_of_le (mixedRadix_lt_placeWeight N u₁ hu₁) hPk_gt
  have hx₃ : mixedRadix m N u₃ < Pk / 2 := lt_of_lt_of_le (mixedRadix_lt_placeWeight N u₃ hu₃) hPk_gt
  have hx₁' : mixedRadix m N u₁' < Pk / 2 := lt_of_lt_of_le (mixedRadix_lt_placeWeight N u₁' hu₁') hPk_gt
  have hx₃' : mixedRadix m N u₃' < Pk / 2 := lt_of_lt_of_le (mixedRadix_lt_placeWeight N u₃' hu₃') hPk_gt
  obtain ⟨h1, h3⟩ := parabola_cross_level_unique hPk hPk2 hx₁ hx₃ hx₁' hx₃' hne hd_eq hW_sum₁ hW_sum₂
  exact ⟨(mixedRadix_inj N hu₁ hu₁').mp h1, (mixedRadix_inj N hu₃ hu₃').mp h3⟩


/-- Dead-Zone Cross-Level No-Collision Theorem for `encodeLevel` (Theorem 44):
When `Pj ≤ (mixedRadix m N u₁)^2 - (mixedRadix m N u₃)^2 ≤ Pk - Pj` and `W₂, W₄ < Pj`,
no cross-level collision can occur between `(k, u₁, u₃)` and `(j, u₂, u₄)`. -/
theorem encodeLevel_dead_zone_no_collision {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {N k j Pk Pj W₂ W₄ : ℕ} (hk : k < N) (hj : j < N) (hPk_pos : 0 < Pk)
    (hPk_lt : Pk ≤ placeWeight p N) (hPj_le : Pj ≤ Pk)
    {u₁ u₂ u₃ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s < N, u₁ s < m s) (hu₂ : ∀ s < N, u₂ s < m s)
    (hu₃ : ∀ s < N, u₃ s < m s) (hu₄ : ∀ s < N, u₄ s < m s)
    (hW₂_Pj : W₂ < Pj) (hW₄_Pj : W₄ < Pj)
    (hAB : (mixedRadix m N u₃) ^ 2 ≤ (mixedRadix m N u₁) ^ 2)
    (hlo : Pj ≤ (mixedRadix m N u₁) ^ 2 - (mixedRadix m N u₃) ^ 2)
    (hhi : (mixedRadix m N u₁) ^ 2 - (mixedRadix m N u₃) ^ 2 ≤ Pk - Pj) :
    encodeLevel p m N k u₁ ((mixedRadix m N u₁) ^ 2 % Pk) +
    encodeLevel p m N j u₂ W₂ ≠
    encodeLevel p m N k u₃ ((mixedRadix m N u₃) ^ 2 % Pk) +
    encodeLevel p m N j u₄ W₄ := by
  intro heq
  have hW_lt : ∀ x : ℕ, x ^ 2 % Pk < placeWeight p N :=
    fun x => lt_of_lt_of_le (Nat.mod_lt _ hPk_pos) hPk_lt
  have hW₂_lt : W₂ < placeWeight p N := lt_of_lt_of_le hW₂_Pj (le_trans hPj_le hPk_lt)
  have hW₄_lt : W₄ < placeWeight p N := lt_of_lt_of_le hW₄_Pj (le_trans hPj_le hPk_lt)
  obtain ⟨_, _, hW_sum⟩ := encodeLevel_add_unpacked hp hk hj hk hj
    hu₁ hu₂ hu₃ hu₄ (hW_lt _) hW₂_lt (hW_lt _) hW₄_lt heq
  exact dead_zone_no_collision hlo hAB hhi hPj_le hW₂_Pj hW₄_Pj hW_sum


/-- Canonical level-`k` encoding `encodeLevel p m (k + 1) k u W` (independent of any ambient `N`). -/
def encodeElem (p m : ℕ → ℕ) (k : ℕ) (u : ℕ → ℕ) (W : ℕ) : ℕ :=
  encodeLevel p m (k + 1) k u W

/-- Zero-padding invariance: if `u s = 0` for `s ≥ k + 1` and `W < placeWeight p (k + 1)`,
then `encodeLevel p m N k u W = encodeElem p m k u W` for all `N ≥ k + 1`. -/
lemma encodeLevel_eq_encodeElem {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {k N : ℕ} (hN : k + 1 ≤ N) {u : ℕ → ℕ} {W : ℕ}
    (hu_zero : ∀ s ≥ k + 1, u s = 0)
    (hW : W < placeWeight p (k + 1)) :
    encodeLevel p m N k u W = encodeElem p m k u W := by
  unfold encodeElem encodeLevel
  apply mixedRadix_pad_zero (outerBase p m) (by omega : 3 * (k + 1) ≤ 3 * N)
  intro n hlo _hhi
  have hs : k + 1 ≤ n / 3 := by omega
  unfold levelDigits
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · simp [h0, extractDigit]
    have hle : placeWeight p (k + 1) ≤ placeWeight p (n / 3) := placeWeight_mono hp hs
    have hdiv : W / placeWeight p (n / 3) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hW hle)
    simp [hdiv]
  · simp [h1, hu_zero (n / 3) hs]
  · have hne : n / 3 ≠ k := by omega
    simp [h2, hne]

lemma outerBase_pos {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s) (hm : ∀ s, 0 < m s) (n : ℕ) :
    0 < outerBase p m n := by
  unfold outerBase
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · simp [h0]
    exact hp (n / 3)
  · simp [h1]
    exact hm (n / 3)
  · simp [h2]

/-- Every `encodeElem p m k u W` is strictly positive (`1 ≤ encodeElem p m k u W`) because its
level-marker digit at slot `3 * k + 2` is `1`. -/
lemma encodeElem_pos {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s) (hm : ∀ s, 0 < m s)
    (k : ℕ) (u : ℕ → ℕ) (W : ℕ) :
    1 ≤ encodeElem p m k u W := by
  unfold encodeElem encodeLevel
  have heq : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
  rw [heq, mixedRadix_succ]
  have hmod2 : (3 * k + 2) % 3 = 2 := by omega
  have hdiv : (3 * k + 2) / 3 = k := by omega
  have hdigit : levelDigits p k u W (3 * k + 2) = 1 := by
    simp [levelDigits, hmod2, hdiv]
  have hW_pos : 0 < placeWeight (outerBase p m) (3 * k + 2) :=
    placeWeight_pos (outerBase_pos hp hm) (3 * k + 2)
  rw [hdigit, one_mul]
  omega

/-- Upper bound `encodeElem p m k u W < placeWeight (outerBase p m) (3 * (k + 1))`. -/
lemma encodeElem_lt_placeWeight {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    (k : ℕ) {u : ℕ → ℕ} (hu : ∀ s < k + 1, u s < m s) (W : ℕ) :
    encodeElem p m k u W < placeWeight (outerBase p m) (3 * (k + 1)) := by
  unfold encodeElem encodeLevel
  apply mixedRadix_lt_placeWeight
  intro n hn
  have h := @levelDigits_add_lt_outerBase p m hp (k + 1) k k u u W W hu hu n hn
  omega


/-- Ambient-free Unpacking Theorem for `encodeElem`:
Any 4-tuple sum equality `encodeElem ... + encodeElem ... = encodeElem ... + encodeElem ...`
unpacks into level-index multiset equality, coordinatewise sum equality `∀ s, u₁ s + u₂ s = u₃ s + u₄ s`,
and quadratic residue sum equality `W₁ + W₂ = W₃ + W₄`. -/
theorem encodeElem_add_unpacked {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {k₁ k₂ j₁ j₂ : ℕ}
    {u₁ u₂ u₃ u₄ : ℕ → ℕ} {W₁ W₂ W₃ W₄ : ℕ}
    (hu₁ : ∀ s, u₁ s < m s) (hu₂ : ∀ s, u₂ s < m s)
    (hu₃ : ∀ s, u₃ s < m s) (hu₄ : ∀ s, u₄ s < m s)
    (hz₁ : ∀ s ≥ k₁ + 1, u₁ s = 0) (hz₂ : ∀ s ≥ k₂ + 1, u₂ s = 0)
    (hz₃ : ∀ s ≥ j₁ + 1, u₃ s = 0) (hz₄ : ∀ s ≥ j₂ + 1, u₄ s = 0)
    (hW₁ : W₁ < placeWeight p (k₁ + 1)) (hW₂ : W₂ < placeWeight p (k₂ + 1))
    (hW₃ : W₃ < placeWeight p (j₁ + 1)) (hW₄ : W₄ < placeWeight p (j₂ + 1))
    (heq : encodeElem p m k₁ u₁ W₁ + encodeElem p m k₂ u₂ W₂ =
           encodeElem p m j₁ u₃ W₃ + encodeElem p m j₂ u₄ W₄) :
    ((k₁ = j₁ ∧ k₂ = j₂) ∨ (k₁ = j₂ ∧ k₂ = j₁)) ∧
    (∀ s, u₁ s + u₂ s = u₃ s + u₄ s) ∧
    W₁ + W₂ = W₃ + W₄ := by
  let N := max (max k₁ k₂) (max j₁ j₂) + 1
  have hk₁ : k₁ < N := by omega
  have hk₂ : k₂ < N := by omega
  have hj₁ : j₁ < N := by omega
  have hj₂ : j₂ < N := by omega
  have hWN₁ : W₁ < placeWeight p N := lt_of_lt_of_le hW₁ (placeWeight_mono hp (by omega))
  have hWN₂ : W₂ < placeWeight p N := lt_of_lt_of_le hW₂ (placeWeight_mono hp (by omega))
  have hWN₃ : W₃ < placeWeight p N := lt_of_lt_of_le hW₃ (placeWeight_mono hp (by omega))
  have hWN₄ : W₄ < placeWeight p N := lt_of_lt_of_le hW₄ (placeWeight_mono hp (by omega))
  rw [← encodeLevel_eq_encodeElem hp (by omega : k₁ + 1 ≤ N) hz₁ hW₁,
      ← encodeLevel_eq_encodeElem hp (by omega : k₂ + 1 ≤ N) hz₂ hW₂,
      ← encodeLevel_eq_encodeElem hp (by omega : j₁ + 1 ≤ N) hz₃ hW₃,
      ← encodeLevel_eq_encodeElem hp (by omega : j₂ + 1 ≤ N) hz₄ hW₄] at heq
  obtain ⟨hk_eq, hu_eq, hW_eq⟩ := encodeLevel_add_unpacked hp hk₁ hk₂ hj₁ hj₂
    (fun s _ => hu₁ s) (fun s _ => hu₂ s) (fun s _ => hu₃ s) (fun s _ => hu₄ s)
    hWN₁ hWN₂ hWN₃ hWN₄ heq
  refine ⟨hk_eq, fun s => ?_, hW_eq⟩
  by_cases hs : s < N
  · exact hu_eq s hs
  · rw [hz₁ s (by omega), hz₂ s (by omega), hz₃ s (by omega), hz₄ s (by omega)]

/-- Injectivity of `encodeElem` across all levels, coordinate tuples, and quadratic residues. -/
theorem encodeElem_inj {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {k₁ k₂ : ℕ} {u₁ u₂ : ℕ → ℕ} {W₁ W₂ : ℕ}
    (hu₁ : ∀ s, u₁ s < m s) (hu₂ : ∀ s, u₂ s < m s)
    (hz₁ : ∀ s ≥ k₁ + 1, u₁ s = 0) (hz₂ : ∀ s ≥ k₂ + 1, u₂ s = 0)
    (hW₁ : W₁ < placeWeight p (k₁ + 1)) (hW₂ : W₂ < placeWeight p (k₂ + 1))
    (heq : encodeElem p m k₁ u₁ W₁ = encodeElem p m k₂ u₂ W₂) :
    k₁ = k₂ ∧ (∀ s, u₁ s = u₂ s) ∧ W₁ = W₂ := by
  have hadd : encodeElem p m k₁ u₁ W₁ + encodeElem p m k₁ u₁ W₁ =
              encodeElem p m k₂ u₂ W₂ + encodeElem p m k₂ u₂ W₂ := by omega
  obtain ⟨hk, hu, hW⟩ := encodeElem_add_unpacked hp hu₁ hu₁ hu₂ hu₂ hz₁ hz₁ hz₂ hz₂ hW₁ hW₁ hW₂ hW₂ hadd
  refine ⟨by rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun s => ?_, by omega⟩
  have hs := hu s
  omega


lemma encodeElem_congr (p m : ℕ → ℕ) (k : ℕ) {u₁ u₂ : ℕ → ℕ} {W₁ W₂ : ℕ}
    (hu : ∀ s < k + 1, u₁ s = u₂ s) (hW : W₁ = W₂) :
    encodeElem p m k u₁ W₁ = encodeElem p m k u₂ W₂ := by
  subst hW
  unfold encodeElem encodeLevel
  apply mixedRadix_eq_of_DigitsEq
  intro n hn
  have hs : n / 3 < k + 1 := by omega
  unfold levelDigits
  rw [hu (n / 3) hs]

/-- Ambient-free Same-Level Sidon Theorem for `encodeElem`. -/
theorem encodeElem_same_level_eq {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {k P : ℕ} (hP : Nat.Prime P) (hP2 : 2 < P)
    (hP_gt : placeWeight m (k + 1) ≤ P) (hP_lt : P ≤ placeWeight p (k + 1))
    {u₁ u₂ u₃ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s < k + 1, u₁ s < m s) (hu₂ : ∀ s < k + 1, u₂ s < m s)
    (hu₃ : ∀ s < k + 1, u₃ s < m s) (hu₄ : ∀ s < k + 1, u₄ s < m s)
    (heq : encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P) +
           encodeElem p m k u₂ ((mixedRadix m (k + 1) u₂) ^ 2 % P) =
           encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P) +
           encodeElem p m k u₄ ((mixedRadix m (k + 1) u₄) ^ 2 % P)) :
    (encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P) =
       encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P) ∧
     encodeElem p m k u₂ ((mixedRadix m (k + 1) u₂) ^ 2 % P) =
       encodeElem p m k u₄ ((mixedRadix m (k + 1) u₄) ^ 2 % P)) ∨
    (encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P) =
       encodeElem p m k u₄ ((mixedRadix m (k + 1) u₄) ^ 2 % P) ∧
     encodeElem p m k u₂ ((mixedRadix m (k + 1) u₂) ^ 2 % P) =
       encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P)) := by
  have hor := encodeLevel_same_level_sidon hp (Nat.lt_succ_self k) hP hP2 hP_gt hP_lt
    hu₁ hu₂ hu₃ hu₄ heq
  rcases hor with h13 | h14
  · left
    have hX : mixedRadix m (k + 1) u₁ = mixedRadix m (k + 1) u₃ :=
      mixedRadix_eq_of_DigitsEq m (k + 1) h13
    have ha : encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P) =
              encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P) :=
      encodeElem_congr p m k h13 (by rw [hX])
    exact ⟨ha, by omega⟩
  · right
    have hX : mixedRadix m (k + 1) u₁ = mixedRadix m (k + 1) u₄ :=
      mixedRadix_eq_of_DigitsEq m (k + 1) h14
    have ha : encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P) =
              encodeElem p m k u₄ ((mixedRadix m (k + 1) u₄) ^ 2 % P) :=
      encodeElem_congr p m k h14 (by rw [hX])
    exact ⟨ha, by omega⟩

/-- Master Union Sidon Theorem:
If each level `k` uses prime `P k` (which automatically eliminates all same-level collisions via
`encodeElem_same_level_eq`) and cross-level pairs `j < k` are collision-free on `U k × U j`,
then the union `⋃ k, image (encodeElem ...) (U k)` is a Sidon set. -/
theorem iUnion_encodeElem_isSidon {p m P : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    (hP_prime : ∀ k, Nat.Prime (P k)) (hP2 : ∀ k, 2 < P k)
    (hP_gt : ∀ k, placeWeight m (k + 1) ≤ P k)
    (hP_lt : ∀ k, P k ≤ placeWeight p (k + 1))
    (U : ℕ → Finset (ℕ → ℕ))
    (hU_lt : ∀ k, ∀ u ∈ U k, ∀ s, u s < m s)
    (hU_zero : ∀ k, ∀ u ∈ U k, ∀ s ≥ k + 1, u s = 0)
    (hCross : ∀ k j, j < k → ∀ u₁ ∈ U k, ∀ u₃ ∈ U k, ∀ u₂ ∈ U j, ∀ u₄ ∈ U j,
      encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P k) +
      encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P j) =
      encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P k) +
      encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P j) →
      encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P k) =
      encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P k) ∧
      encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P j) =
      encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P j)) :
    IsSidon (⋃ k, (((U k).image (fun u =>
      encodeElem p m k u ((mixedRadix m (k + 1) u) ^ 2 % P k)) : Finset ℕ) : Set ℕ)) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨k₁, u₁, hu₁_mem, rfl⟩ := hi₁
  obtain ⟨j₁_idx, u₃, hu₃_mem, rfl⟩ := hj₁
  obtain ⟨k₂, u₂, hu₂_mem, rfl⟩ := hi₂
  obtain ⟨j₂_idx, u₄, hu₄_mem, rfl⟩ := hj₂
  have hW_lt : ∀ k (u : ℕ → ℕ), (mixedRadix m (k + 1) u) ^ 2 % P k < placeWeight p (k + 1) :=
    fun k u => lt_of_lt_of_le (Nat.mod_lt _ (Nat.Prime.pos (hP_prime k))) (hP_lt k)
  obtain ⟨hk_eq, _, _⟩ := encodeElem_add_unpacked hp
    (hU_lt k₁ u₁ hu₁_mem) (hU_lt k₂ u₂ hu₂_mem)
    (hU_lt j₁_idx u₃ hu₃_mem) (hU_lt j₂_idx u₄ hu₄_mem)
    (hU_zero k₁ u₁ hu₁_mem) (hU_zero k₂ u₂ hu₂_mem)
    (hU_zero j₁_idx u₃ hu₃_mem) (hU_zero j₂_idx u₄ hu₄_mem)
    (hW_lt k₁ u₁) (hW_lt k₂ u₂) (hW_lt j₁_idx u₃) (hW_lt j₂_idx u₄) hsum
  rcases hk_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · left
      have hcomm :
        encodeElem p m k₂ u₂ ((mixedRadix m (k₂ + 1) u₂) ^ 2 % P k₂) +
        encodeElem p m k₁ u₁ ((mixedRadix m (k₁ + 1) u₁) ^ 2 % P k₁) =
        encodeElem p m k₂ u₄ ((mixedRadix m (k₂ + 1) u₄) ^ 2 % P k₂) +
        encodeElem p m k₁ u₃ ((mixedRadix m (k₁ + 1) u₃) ^ 2 % P k₁) := by omega
      obtain ⟨h24, h13⟩ := hCross k₂ k₁ hlt u₂ hu₂_mem u₄ hu₄_mem u₁ hu₁_mem u₃ hu₃_mem hcomm
      exact ⟨h13, h24⟩
    · exact encodeElem_same_level_eq hp (hP_prime k₁) (hP2 k₁) (hP_gt k₁) (hP_lt k₁)
        (fun s _ => hU_lt k₁ u₁ hu₁_mem s) (fun s _ => hU_lt k₁ u₂ hu₂_mem s)
        (fun s _ => hU_lt k₁ u₃ hu₃_mem s) (fun s _ => hU_lt k₁ u₄ hu₄_mem s) hsum
    · left
      exact hCross k₁ k₂ hgt u₁ hu₁_mem u₃ hu₃_mem u₂ hu₂_mem u₄ hu₄_mem hsum
  · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · right
      have hcomm :
        encodeElem p m k₂ u₂ ((mixedRadix m (k₂ + 1) u₂) ^ 2 % P k₂) +
        encodeElem p m k₁ u₁ ((mixedRadix m (k₁ + 1) u₁) ^ 2 % P k₁) =
        encodeElem p m k₂ u₃ ((mixedRadix m (k₂ + 1) u₃) ^ 2 % P k₂) +
        encodeElem p m k₁ u₄ ((mixedRadix m (k₁ + 1) u₄) ^ 2 % P k₁) := by omega
      obtain ⟨h23, h14⟩ := hCross k₂ k₁ hlt u₂ hu₂_mem u₃ hu₃_mem u₁ hu₁_mem u₄ hu₄_mem hcomm
      exact ⟨h14, h23⟩
    · exact encodeElem_same_level_eq hp (hP_prime k₁) (hP2 k₁) (hP_gt k₁) (hP_lt k₁)
        (fun s _ => hU_lt k₁ u₁ hu₁_mem s) (fun s _ => hU_lt k₁ u₂ hu₂_mem s)
        (fun s _ => hU_lt k₁ u₃ hu₃_mem s) (fun s _ => hU_lt k₁ u₄ hu₄_mem s) hsum
    · right
      have hcomm :
        encodeElem p m k₁ u₁ ((mixedRadix m (k₁ + 1) u₁) ^ 2 % P k₁) +
        encodeElem p m k₂ u₂ ((mixedRadix m (k₂ + 1) u₂) ^ 2 % P k₂) =
        encodeElem p m k₁ u₄ ((mixedRadix m (k₁ + 1) u₄) ^ 2 % P k₁) +
        encodeElem p m k₂ u₃ ((mixedRadix m (k₂ + 1) u₃) ^ 2 % P k₂) := by omega
      exact hCross k₁ k₂ hgt u₁ hu₁_mem u₄ hu₄_mem u₂ hu₂_mem u₃ hu₃_mem hcomm


lemma outerBase_placeWeight_strictMono {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s) (hm : ∀ s, 0 < m s) :
    StrictMono (fun k => placeWeight (outerBase p m) (3 * (k + 1))) := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  have heq : 3 * (k + 2) = (3 * (k + 1) + 2) + 1 := by omega
  rw [heq, placeWeight_succ]
  have hle : placeWeight (outerBase p m) (3 * (k + 1)) ≤
             placeWeight (outerBase p m) (3 * (k + 1) + 2) :=
    placeWeight_mono (outerBase_pos hp hm) (by omega)
  have hpos : 0 < placeWeight (outerBase p m) (3 * (k + 1) + 2) :=
    placeWeight_pos (outerBase_pos hp hm) (3 * (k + 1) + 2)
  have hbase : outerBase p m (3 * (k + 1) + 2) = 3 := by
    have hmod : (3 * (k + 1) + 2) % 3 = 2 := by omega
    simp [outerBase, hmod]
  rw [hbase]
  omega

lemma card_image_encodeElem {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {k P : ℕ} (hP_pos : 0 < P) (hP_lt : P ≤ placeWeight p (k + 1))
    (Uk : Finset (ℕ → ℕ))
    (hU_lt : ∀ u ∈ Uk, ∀ s, u s < m s)
    (hU_zero : ∀ u ∈ Uk, ∀ s ≥ k + 1, u s = 0) :
    (Uk.image (fun u => encodeElem p m k u ((mixedRadix m (k + 1) u) ^ 2 % P))).card = Uk.card := by
  apply Finset.card_image_of_injOn
  intro u₁ hu₁ u₂ hu₂ heq
  have hW₁ : (mixedRadix m (k + 1) u₁) ^ 2 % P < placeWeight p (k + 1) :=
    lt_of_lt_of_le (Nat.mod_lt _ hP_pos) hP_lt
  have hW₂ : (mixedRadix m (k + 1) u₂) ^ 2 % P < placeWeight p (k + 1) :=
    lt_of_lt_of_le (Nat.mod_lt _ hP_pos) hP_lt
  obtain ⟨_, hu_eq, _⟩ := encodeElem_inj hp (hU_lt u₁ hu₁) (hU_lt u₂ hu₂)
    (hU_zero u₁ hu₁) (hU_zero u₂ hu₂) hW₁ hW₂ heq
  funext s
  exact hu_eq s

/-- Complete Level-Family Reduction Theorem for Erdős Problem 39:
Combines `asymptotic_reduction`, `iUnion_encodeElem_isSidon`, `encodeElem_pos`,
`encodeElem_lt_placeWeight`, `outerBase_placeWeight_strictMono`, and `card_image_encodeElem`. -/
theorem erdos_39_from_level_family {p m P : ℕ → ℕ} (hp : ∀ s, 0 < p s) (hm : ∀ s, 0 < m s)
    (hP_prime : ∀ k, Nat.Prime (P k)) (hP2 : ∀ k, 2 < P k)
    (hP_gt : ∀ k, placeWeight m (k + 1) ≤ P k)
    (hP_lt : ∀ k, P k ≤ placeWeight p (k + 1))
    (U : ℕ → Finset (ℕ → ℕ))
    (hU_lt : ∀ k, ∀ u ∈ U k, ∀ s, u s < m s)
    (hU_zero : ∀ k, ∀ u ∈ U k, ∀ s ≥ k + 1, u s = 0)
    (hCard : ∀ k, k < (U k).card)
    (hCross : ∀ k j, j < k → ∀ u₁ ∈ U k, ∀ u₃ ∈ U k, ∀ u₂ ∈ U j, ∀ u₄ ∈ U j,
      encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P k) +
      encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P j) =
      encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P k) +
      encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P j) →
      encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P k) =
      encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P k) ∧
      encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P j) =
      encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P j))
    (hGrowth : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ K : ℕ, ∀ k ≥ K,
      (placeWeight (outerBase p m) (3 * (k + 2)) : ℝ) ^ (1 / 2 - ε) ≤ ((U k).card : ℝ)) :
    ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ᵉ (ε > (0 : ℝ)),
      (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[Filter.atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
  let V : ℕ → Finset ℕ := fun k =>
    (U k).image (fun u => encodeElem p m k u ((mixedRadix m (k + 1) u) ^ 2 % P k))
  let Nmax : ℕ → ℕ := fun k => placeWeight (outerBase p m) (3 * (k + 1))
  have hV_card : ∀ k, (V k).card = (U k).card := fun k =>
    card_image_encodeElem hp (Nat.Prime.pos (hP_prime k)) (hP_lt k) (U k) (hU_lt k) (hU_zero k)
  apply asymptotic_reduction V Nmax (outerBase_placeWeight_strictMono hp hm)
  · intro k a ha
    simp only [V, Finset.mem_image] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    refine ⟨encodeElem_pos hp hm k u _, le_of_lt ?_⟩
    exact encodeElem_lt_placeWeight hp k (fun s _ => hU_lt k u hu s) _
  · intro k
    rw [hV_card k]
    exact hCard k
  · exact iUnion_encodeElem_isSidon hp hP_prime hP2 hP_gt hP_lt U hU_lt hU_zero hCross
  · intro ε hε hε_half
    obtain ⟨K, hK⟩ := hGrowth ε hε hε_half
    refine ⟨K, fun k hk => ?_⟩
    rw [hV_card k]
    exact hK k hk


/-- Exact closed-form product identity for `placeWeight (outerBase p m) (3 * N)`:
`placeWeight (outerBase p m) (3 * N) = 12 ^ N * placeWeight p N * placeWeight m N`. -/
theorem placeWeight_outerBase_mul_three (p m : ℕ → ℕ) (N : ℕ) :
    placeWeight (outerBase p m) (3 * N) = 12 ^ N * placeWeight p N * placeWeight m N := by
  induction N with
  | zero =>
    simp [placeWeight_zero]
  | succ N ih =>
    have heq : 3 * (N + 1) = 3 * N + 1 + 1 + 1 := by omega
    rw [heq, placeWeight_succ, placeWeight_succ, placeWeight_succ, ih]
    have h0 : outerBase p m (3 * N) = 2 * p N := by
      have hm0 : (3 * N) % 3 = 0 := by omega
      have hd0 : (3 * N) / 3 = N := by omega
      simp [outerBase, hm0, hd0]
    have h1 : outerBase p m (3 * N + 1) = 2 * m N := by
      have hm1 : (3 * N + 1) % 3 = 1 := by omega
      have hd1 : (3 * N + 1) / 3 = N := by omega
      simp [outerBase, hm1, hd1]
    have h2 : outerBase p m (3 * N + 1 + 1) = 3 := by
      have hm2 : (3 * N + 1 + 1) % 3 = 2 := by omega
      simp [outerBase, hm2]
    rw [h0, h1, h2, pow_succ, placeWeight_succ, placeWeight_succ]
    ring

/-- Ambient-free Shared-Prime Cross-Level Sidon Theorem for `encodeElem`. -/
theorem encodeElem_shared_prime_cross_level {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {k j P : ℕ} (hjk : j < k) (hP : Nat.Prime P) (hP2 : 2 < P)
    (hP_gt : placeWeight m (k + 1) ≤ P) (hP_lt : P ≤ placeWeight p (j + 1))
    {u₁ u₂ u₃ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s, u₁ s < m s) (hu₂ : ∀ s, u₂ s < m s)
    (hu₃ : ∀ s, u₃ s < m s) (hu₄ : ∀ s, u₄ s < m s)
    (hz₁ : ∀ s ≥ k + 1, u₁ s = 0) (hz₂ : ∀ s ≥ j + 1, u₂ s = 0)
    (hz₃ : ∀ s ≥ k + 1, u₃ s = 0) (hz₄ : ∀ s ≥ j + 1, u₄ s = 0)
    (hx₁_ge : placeWeight m (j + 1) ≤ mixedRadix m (k + 1) u₁)
    (heq : encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P) +
           encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P) =
           encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P) +
           encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P)) :
    encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P) =
    encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P) ∧
    encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P) =
    encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P) := by
  have hP_pos : 0 < P := Nat.Prime.pos hP
  have hP_lt_k : P ≤ placeWeight p (k + 1) := le_trans hP_lt (placeWeight_mono hp (by omega))
  obtain ⟨_, hu_sum, hW_sum⟩ := encodeElem_add_unpacked hp hu₁ hu₂ hu₃ hu₄ hz₁ hz₂ hz₃ hz₄
    (lt_of_lt_of_le (Nat.mod_lt _ hP_pos) hP_lt_k)
    (lt_of_lt_of_le (Nat.mod_lt _ hP_pos) hP_lt)
    (lt_of_lt_of_le (Nat.mod_lt _ hP_pos) hP_lt_k)
    (lt_of_lt_of_le (Nat.mod_lt _ hP_pos) hP_lt)
    heq
  have hpad₂ : mixedRadix m (k + 1) u₂ = mixedRadix m (j + 1) u₂ :=
    mixedRadix_pad_zero m (by omega) u₂ (fun s hlo _ => hz₂ s hlo)
  have hpad₄ : mixedRadix m (k + 1) u₄ = mixedRadix m (j + 1) u₄ :=
    mixedRadix_pad_zero m (by omega) u₄ (fun s hlo _ => hz₄ s hlo)
  have hX_sum : mixedRadix m (k + 1) u₁ + mixedRadix m (j + 1) u₂ =
                mixedRadix m (k + 1) u₃ + mixedRadix m (j + 1) u₄ := by
    rw [← hpad₂, ← hpad₄, mixedRadix_add, mixedRadix_add]
    exact mixedRadix_eq_of_DigitsEq m (k + 1) (fun s _ => hu_sum s)
  have hx₁ : mixedRadix m (k + 1) u₁ < P :=
    lt_of_lt_of_le (mixedRadix_lt_placeWeight (k + 1) u₁ (fun s _ => hu₁ s)) hP_gt
  have hx₃ : mixedRadix m (k + 1) u₃ < P :=
    lt_of_lt_of_le (mixedRadix_lt_placeWeight (k + 1) u₃ (fun s _ => hu₃ s)) hP_gt
  have hx₄ : mixedRadix m (j + 1) u₄ < placeWeight m (j + 1) :=
    mixedRadix_lt_placeWeight (j + 1) u₄ (fun s _ => hu₄ s)
  obtain ⟨h13, h24⟩ := parabola_mod_prime_cross_level hP hP2 hx₁ hx₃ hx₄ hx₁_ge hX_sum hW_sum
  have hu13 := (mixedRadix_inj (k + 1) (fun s _ => hu₁ s) (fun s _ => hu₃ s)).mp h13
  have hu24 := (mixedRadix_inj (j + 1) (fun s _ => hu₂ s) (fun s _ => hu₄ s)).mp h24
  exact ⟨encodeElem_congr p m k hu13 (by rw [h13]), encodeElem_congr p m j hu24 (by rw [h24])⟩


/-- Ambient-free Cross-Level Pair Uniqueness Theorem for `encodeElem` (Way 2 / Theorem 35.2). -/
theorem encodeElem_way2_cross_level_unique {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {k j Pk Pj : ℕ} (_hjk : j < k) (hPk : Nat.Prime Pk) (hPk2 : 2 < Pk)
    (hPj_pos : 0 < Pj)
    (hPk_gt : placeWeight m (k + 1) ≤ Pk / 2)
    (hPk_lt : Pk ≤ placeWeight p (k + 1)) (hPj_lt : Pj ≤ placeWeight p (j + 1))
    {u₁ u₃ u₁' u₃' u₂ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s, u₁ s < m s) (hu₃ : ∀ s, u₃ s < m s)
    (hu₁' : ∀ s, u₁' s < m s) (hu₃' : ∀ s, u₃' s < m s)
    (hu₂ : ∀ s, u₂ s < m s) (hu₄ : ∀ s, u₄ s < m s)
    (hz₁ : ∀ s ≥ k + 1, u₁ s = 0) (hz₃ : ∀ s ≥ k + 1, u₃ s = 0)
    (hz₁' : ∀ s ≥ k + 1, u₁' s = 0) (hz₃' : ∀ s ≥ k + 1, u₃' s = 0)
    (hz₂ : ∀ s ≥ j + 1, u₂ s = 0) (hz₄ : ∀ s ≥ j + 1, u₄ s = 0)
    (hne : mixedRadix m (k + 1) u₁ ≠ mixedRadix m (k + 1) u₃)
    (heq₁ : encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % Pk) +
            encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % Pj) =
            encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % Pk) +
            encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % Pj))
    (heq₂ : encodeElem p m k u₁' ((mixedRadix m (k + 1) u₁') ^ 2 % Pk) +
            encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % Pj) =
            encodeElem p m k u₃' ((mixedRadix m (k + 1) u₃') ^ 2 % Pk) +
            encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % Pj)) :
    (∀ s, u₁ s = u₁' s) ∧ (∀ s, u₃ s = u₃' s) := by
  have hPk_pos : 0 < Pk := Nat.Prime.pos hPk
  have hWk : ∀ x : ℕ, x ^ 2 % Pk < placeWeight p (k + 1) :=
    fun x => lt_of_lt_of_le (Nat.mod_lt _ hPk_pos) hPk_lt
  have hWj : ∀ x : ℕ, x ^ 2 % Pj < placeWeight p (j + 1) :=
    fun x => lt_of_lt_of_le (Nat.mod_lt _ hPj_pos) hPj_lt
  obtain ⟨_, hu_sum₁, hW_sum₁⟩ := encodeElem_add_unpacked hp hu₁ hu₂ hu₃ hu₄
    hz₁ hz₂ hz₃ hz₄ (hWk _) (hWj _) (hWk _) (hWj _) heq₁
  obtain ⟨_, hu_sum₂, hW_sum₂⟩ := encodeElem_add_unpacked hp hu₁' hu₂ hu₃' hu₄
    hz₁' hz₂ hz₃' hz₄ (hWk _) (hWj _) (hWk _) (hWj _) heq₂
  have hX_sum₁ : mixedRadix m (k + 1) u₁ + mixedRadix m (k + 1) u₂ =
                 mixedRadix m (k + 1) u₃ + mixedRadix m (k + 1) u₄ := by
    rw [mixedRadix_add, mixedRadix_add]
    exact mixedRadix_eq_of_DigitsEq m (k + 1) (fun s _ => hu_sum₁ s)
  have hX_sum₂ : mixedRadix m (k + 1) u₁' + mixedRadix m (k + 1) u₂ =
                 mixedRadix m (k + 1) u₃' + mixedRadix m (k + 1) u₄ := by
    rw [mixedRadix_add, mixedRadix_add]
    exact mixedRadix_eq_of_DigitsEq m (k + 1) (fun s _ => hu_sum₂ s)
  have hd_eq : (mixedRadix m (k + 1) u₁ : ℤ) - (mixedRadix m (k + 1) u₃ : ℤ) =
               (mixedRadix m (k + 1) u₁' : ℤ) - (mixedRadix m (k + 1) u₃' : ℤ) := by omega
  have hx₁ : mixedRadix m (k + 1) u₁ < Pk / 2 :=
    lt_of_lt_of_le (mixedRadix_lt_placeWeight (k + 1) u₁ (fun s _ => hu₁ s)) hPk_gt
  have hx₃ : mixedRadix m (k + 1) u₃ < Pk / 2 :=
    lt_of_lt_of_le (mixedRadix_lt_placeWeight (k + 1) u₃ (fun s _ => hu₃ s)) hPk_gt
  have hx₁' : mixedRadix m (k + 1) u₁' < Pk / 2 :=
    lt_of_lt_of_le (mixedRadix_lt_placeWeight (k + 1) u₁' (fun s _ => hu₁' s)) hPk_gt
  have hx₃' : mixedRadix m (k + 1) u₃' < Pk / 2 :=
    lt_of_lt_of_le (mixedRadix_lt_placeWeight (k + 1) u₃' (fun s _ => hu₃' s)) hPk_gt
  obtain ⟨h1, h3⟩ := parabola_cross_level_unique hPk hPk2 hx₁ hx₃ hx₁' hx₃' hne hd_eq hW_sum₁ hW_sum₂
  have h1_lt := (mixedRadix_inj (k + 1) (fun s _ => hu₁ s) (fun s _ => hu₁' s)).mp h1
  have h3_lt := (mixedRadix_inj (k + 1) (fun s _ => hu₃ s) (fun s _ => hu₃' s)).mp h3
  refine ⟨fun s => ?_, fun s => ?_⟩
  · by_cases hs : s < k + 1
    · exact h1_lt s hs
    · rw [hz₁ s (by omega), hz₁' s (by omega)]
  · by_cases hs : s < k + 1
    · exact h3_lt s hs
    · rw [hz₃ s (by omega), hz₃' s (by omega)]

/-- Ambient-free Dead-Zone Cross-Level No-Collision Theorem for `encodeElem`. -/
theorem encodeElem_dead_zone_no_collision {p m : ℕ → ℕ} (hp : ∀ s, 0 < p s)
    {k j Pk Pj : ℕ} (hPk_pos : 0 < Pk) (hPj_pos : 0 < Pj)
    (hPk_lt : Pk ≤ placeWeight p (k + 1)) (hPj_lt : Pj ≤ placeWeight p (j + 1))
    (hPj_le : Pj ≤ Pk)
    {u₁ u₂ u₃ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s, u₁ s < m s) (hu₂ : ∀ s, u₂ s < m s)
    (hu₃ : ∀ s, u₃ s < m s) (hu₄ : ∀ s, u₄ s < m s)
    (hz₁ : ∀ s ≥ k + 1, u₁ s = 0) (hz₂ : ∀ s ≥ j + 1, u₂ s = 0)
    (hz₃ : ∀ s ≥ k + 1, u₃ s = 0) (hz₄ : ∀ s ≥ j + 1, u₄ s = 0)
    (hAB : (mixedRadix m (k + 1) u₃) ^ 2 ≤ (mixedRadix m (k + 1) u₁) ^ 2)
    (hlo : Pj ≤ (mixedRadix m (k + 1) u₁) ^ 2 - (mixedRadix m (k + 1) u₃) ^ 2)
    (hhi : (mixedRadix m (k + 1) u₁) ^ 2 - (mixedRadix m (k + 1) u₃) ^ 2 ≤ Pk - Pj) :
    encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % Pk) +
    encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % Pj) ≠
    encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % Pk) +
    encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % Pj) := by
  intro heq
  have hWk : ∀ x : ℕ, x ^ 2 % Pk < placeWeight p (k + 1) :=
    fun x => lt_of_lt_of_le (Nat.mod_lt _ hPk_pos) hPk_lt
  have hWj : ∀ x : ℕ, x ^ 2 % Pj < placeWeight p (j + 1) :=
    fun x => lt_of_lt_of_le (Nat.mod_lt _ hPj_pos) hPj_lt
  obtain ⟨_, _, hW_sum⟩ := encodeElem_add_unpacked hp hu₁ hu₂ hu₃ hu₄
    hz₁ hz₂ hz₃ hz₄ (hWk _) (hWj _) (hWk _) (hWj _) heq
  exact dead_zone_no_collision hlo hAB hhi hPj_le (Nat.mod_lt _ hPj_pos) (Nat.mod_lt _ hPj_pos) hW_sum


/-- Given any level encoding `f : ℕ → (ℕ → ℕ) → ℕ` that is injective on `U j` for each `j`,
filtering `B k` by removing elements `u₁` that participate in a non-trivial cross-level
collision `f k u₁ + f j u₂ = f k u₃ + f j u₄` (`u₁ ≠ u₃`) with `j < k` guarantees
that the resulting sets `U k ⊆ B k` satisfy the cross-level Sidon condition `hCross`. -/
theorem expurgated_cross_level_free (f : ℕ → (ℕ → ℕ) → ℕ)
    (B U : ℕ → Finset (ℕ → ℕ))
    (hSub : ∀ k, U k ⊆ B k)
    (hAvoid : ∀ k j, j < k → ∀ u₁ ∈ U k, ∀ u₃ ∈ B k, ∀ u₂ ∈ U j, ∀ u₄ ∈ U j,
      f k u₁ + f j u₂ = f k u₃ + f j u₄ → u₁ = u₃)
    {k j : ℕ} (hjk : j < k)
    {u₁ u₃ u₂ u₄ : ℕ → ℕ}
    (hu₁ : u₁ ∈ U k) (hu₃ : u₃ ∈ U k) (hu₂ : u₂ ∈ U j) (hu₄ : u₄ ∈ U j)
    (heq : f k u₁ + f j u₂ = f k u₃ + f j u₄) :
    f k u₁ = f k u₃ ∧ f j u₂ = f j u₄ := by
  have hu₁₃ : u₁ = u₃ := hAvoid k j hjk u₁ hu₁ u₃ (hSub k hu₃) u₂ hu₂ u₄ hu₄ heq
  subst hu₁₃
  exact ⟨rfl, by omega⟩

/-- Way 2 Bad-Set Cardinality Bound:
If for each `(u₂, u₄) ∈ Uj × Uj` there is at most one `u₁ ∈ Bk` satisfying `R u₁ (u₂, u₄)`,
then the set of `u₁ ∈ Bk` satisfying `∃ p ∈ Uj ×ˢ Uj, R u₁ p` has cardinality at most `Uj.card ^ 2`. -/
theorem badSet_card_le_sq_of_unique {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Bk : Finset α) (Uj : Finset β) (R : α → β × β → Prop) [∀ a p, Decidable (R a p)]
    (hUnique : ∀ p ∈ Uj ×ˢ Uj, ∀ a₁ ∈ Bk, ∀ a₂ ∈ Bk, R a₁ p → R a₂ p → a₁ = a₂) :
    (Bk.filter (fun a => ∃ p ∈ Uj ×ˢ Uj, R a p)).card ≤ Uj.card ^ 2 := by
  classical
  have hsub : Bk.filter (fun a => ∃ p ∈ Uj ×ˢ Uj, R a p) ⊆
      (Uj ×ˢ Uj).biUnion (fun p => Bk.filter (fun a => R a p)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_biUnion] at ha ⊢
    obtain ⟨ha_mem, p, hp_mem, hRap⟩ := ha
    exact ⟨p, hp_mem, ha_mem, hRap⟩
  calc (Bk.filter (fun a => ∃ p ∈ Uj ×ˢ Uj, R a p)).card
      ≤ ((Uj ×ˢ Uj).biUnion (fun p => Bk.filter (fun a => R a p))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Uj ×ˢ Uj, (Bk.filter (fun a => R a p)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Uj ×ˢ Uj, 1 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.card_le_one]
        intro a₁ ha₁ a₂ ha₂
        simp only [Finset.mem_filter] at ha₁ ha₂
        exact hUnique p hp a₁ ha₁.1 a₂ ha₂.1 ha₁.2 ha₂.2
    _ = Uj.card ^ 2 := by
        simp [Finset.card_product, sq]


/-- Coordinatewise Shifted Parabola Cross-Level Zero-Collision Theorem (Theorem 44):
At any coordinate `s` with prime `q s > (k + 1) * m s`, for `j < k` and `u₁ s ≥ 1`, `u₄ s < m s`,
equality of the linear sum `u₁ s + u₂ s = u₃ s + u₄ s` and shifted parabola sum modulo `q s`
forces `u₁ s = u₃ s ∧ u₂ s = u₄ s`. -/
theorem coordParabola_cross_level_zero {q m k j u₁ u₂ u₃ u₄ : ℕ}
    (hq : Nat.Prime q) (hq2 : 2 < q) (hjk : j < k) (_hm : 0 < m)
    (hu₁_pos : 1 ≤ u₁) (hu₁_lt : u₁ < m) (_hu₂_lt : u₂ < m)
    (hu₃_lt : u₃ < m) (hu₄_lt : u₄ < m)
    (hq_gt : (k + 1) * m ≤ q)
    (hlin : u₁ + u₂ = u₃ + u₄)
    (hsq : (k * m + u₁) ^ 2 % q + (j * m + u₂) ^ 2 % q =
           (k * m + u₃) ^ 2 % q + (j * m + u₄) ^ 2 % q) :
    u₁ = u₃ ∧ u₂ = u₄ := by
  have hx₁ : k * m + u₁ < q := by nlinarith
  have hx₃ : k * m + u₃ < q := by nlinarith
  have hy₄ : j * m + u₄ < k * m := by
    have : j + 1 ≤ k := hjk
    nlinarith
  have hx₁_ge : k * m ≤ k * m + u₁ := by omega
  have hsum : (k * m + u₁) + (j * m + u₂) = (k * m + u₃) + (j * m + u₄) := by omega
  obtain ⟨h13, h24⟩ := parabola_mod_prime_cross_level hq hq2 hx₁ hx₃ hy₄ hx₁_ge hsum hsq
  omega

/-- Coordinatewise Shifted Parabola Same-Level Swap Theorem (Theorem 44):
At any coordinate `s` with prime `q > (k + 1) * m`, equality of the linear sum
`u₁ + u₂ = u₃ + u₄` and shifted parabola sum modulo `q` forces
`(u₁ = u₃ ∧ u₂ = u₄) ∨ (u₁ = u₄ ∧ u₂ = u₃)`. -/
theorem coordParabola_same_level_swap {q m k u₁ u₂ u₃ u₄ : ℕ}
    (hq : Nat.Prime q) (hq2 : 2 < q)
    (hu₁_lt : u₁ < m) (_hu₂_lt : u₂ < m)
    (hu₃_lt : u₃ < m) (hu₄_lt : u₄ < m)
    (hq_gt : (k + 1) * m ≤ q)
    (hlin : u₁ + u₂ = u₃ + u₄)
    (hsq : (k * m + u₁) ^ 2 % q + (k * m + u₂) ^ 2 % q =
           (k * m + u₃) ^ 2 % q + (k * m + u₄) ^ 2 % q) :
    (u₁ = u₃ ∧ u₂ = u₄) ∨ (u₁ = u₄ ∧ u₂ = u₃) := by
  have hx₁ : k * m + u₁ < q := by nlinarith
  have hx₃ : k * m + u₃ < q := by nlinarith
  have hx₄ : k * m + u₄ < q := by nlinarith
  have hsum : (k * m + u₁) + (k * m + u₂) = (k * m + u₃) + (k * m + u₄) := by omega
  rcases parabola_mod_prime_sidon hq hq2 hx₁ hx₃ hx₄ hsum hsq with h13 | h14
  · left; omega
  · right; omega

/-- Complete 3-adic Reversed-Weight Cross-Level Zero-Collision Theorem (Theorem 50):
Whenever `Nj < Nk`, `x₁ - x₃ = 3 ^ (Nk - Nj) * (y₄ - y₂)` with `|y₄ - y₂| < 3 ^ Nj`, and
`(2 * x₁ + 3 * x₁^2) - (2 * x₃ + 3 * x₃^2) ≡ (2 * y₄ + 3 * y₄^2) - (2 * y₂ + 3 * y₂^2) (mod 3^Nj)`,
we have `x₁ = x₃ ∧ y₂ = y₄`. -/
theorem three_adic_cross_level_zero {Nk Nj : ℕ} (hlt : Nj < Nk)
    {x₁ x₃ y₂ y₄ : ℤ}
    (hD_lt : (y₄ - y₂).natAbs < 3 ^ Nj)
    (hd_shift : x₁ - x₃ = (3 : ℤ) ^ (Nk - Nj) * (y₄ - y₂))
    (hdvd : ((3 : ℤ) ^ Nj) ∣
      ((2 * x₁ + 3 * x₁ ^ 2) - (2 * x₃ + 3 * x₃ ^ 2)) -
      ((2 * y₄ + 3 * y₄ ^ 2) - (2 * y₂ + 3 * y₂ ^ 2))) :
    x₁ = x₃ ∧ y₂ = y₄ := by
  have hpow : (3 : ℤ) ^ (Nk - Nj) = 3 * (3 : ℤ) ^ (Nk - Nj - 1) := by
    have hexp : Nk - Nj = (Nk - Nj - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
  let K : ℤ := 2 * (3 : ℤ) ^ (Nk - Nj - 1) + (3 : ℤ) ^ (Nk - Nj) * (x₁ + x₃) - (y₄ + y₂)
  have hident : ((2 * x₁ + 3 * x₁ ^ 2) - (2 * x₃ + 3 * x₃ ^ 2)) -
      ((2 * y₄ + 3 * y₄ ^ 2) - (2 * y₂ + 3 * y₂ ^ 2)) =
      (y₄ - y₂) * (3 * K - 2) := by
    calc ((2 * x₁ + 3 * x₁ ^ 2) - (2 * x₃ + 3 * x₃ ^ 2)) -
           ((2 * y₄ + 3 * y₄ ^ 2) - (2 * y₂ + 3 * y₂ ^ 2))
        = (x₁ - x₃) * (2 + 3 * (x₁ + x₃)) - (y₄ - y₂) * (2 + 3 * (y₄ + y₂)) := by ring
      _ = (3 : ℤ) ^ (Nk - Nj) * (y₄ - y₂) * (2 + 3 * (x₁ + x₃)) -
            (y₄ - y₂) * (2 + 3 * (y₄ + y₂)) := by rw [hd_shift]
      _ = (y₄ - y₂) * (2 * (3 : ℤ) ^ (Nk - Nj) +
            3 * ((3 : ℤ) ^ (Nk - Nj) * (x₁ + x₃) - (y₄ + y₂)) - 2) := by ring
      _ = (y₄ - y₂) * (2 * (3 * (3 : ℤ) ^ (Nk - Nj - 1)) +
            3 * ((3 : ℤ) ^ (Nk - Nj) * (x₁ + x₃) - (y₄ + y₂)) - 2) := by rw [hpow]
      _ = (y₄ - y₂) * (3 * K - 2) := by dsimp [K]; ring
  rw [hident] at hdvd
  have hD_zero : y₄ - y₂ = 0 := three_adic_unit_eq_zero hD_lt hdvd
  refine ⟨?_, by linarith⟩
  rw [hD_zero, mul_zero] at hd_shift
  linarith


/-- Theorem 9 + 10 Forward-Reverse Magnitude Squeeze Theorem:
If the forward differences `x₁ - x₃` and `x₁ - x₄` satisfy `|x₁ - x₃| < A` and `|x₁ - x₄| < B`
with `2 * A * B ≤ M`, and `M ∣ (x₁^2 + x₂^2) - (x₃^2 + x₄^2)` where `x₁ + x₂ = x₃ + x₄`,
then `x₁ = x₃ ∨ x₁ = x₄`. -/
theorem forward_reverse_squeeze_sidon {M A B : ℕ} {x₁ x₂ x₃ x₄ : ℤ}
    (hsum : x₁ + x₂ = x₃ + x₄)
    (hA : (x₁ - x₃).natAbs < A)
    (hB : (x₁ - x₄).natAbs < B)
    (hAB : 2 * A * B ≤ M)
    (hdvd : (M : ℤ) ∣ (x₁ ^ 2 + x₂ ^ 2) - (x₃ ^ 2 + x₄ ^ 2)) :
    x₁ = x₃ ∨ x₁ = x₄ := by
  have hident := sq_add_sq_sub_eq_mul hsum
  rw [hident] at hdvd
  have hdvd_nat : M ∣ (2 * (x₁ - x₃) * (x₁ - x₄)).natAbs :=
    Int.natCast_dvd.mp hdvd
  have hlt : (2 * (x₁ - x₃) * (x₁ - x₄)).natAbs < M := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2]
    have hmul_lt : (x₁ - x₃).natAbs * (x₁ - x₄).natAbs < A * B := Nat.mul_lt_mul'' hA hB
    linarith
  have hzero : (2 * (x₁ - x₃) * (x₁ - x₄)).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt
  have hmul_zero : 2 * (x₁ - x₃) * (x₁ - x₄) = 0 :=
    Int.natAbs_eq_zero.mp hzero
  rcases mul_eq_zero.mp hmul_zero with h1 | h2
  · left
    linarith
  · right
    linarith

/-- Same-Level 3-adic Parabola Divisibility Lemma (Theorem 50):
If `x₁ + x₂ = x₃ + x₄` and `3^N` divides
`((2 * x₁ + 3 * x₁^2) + (2 * x₂ + 3 * x₂^2)) - ((2 * x₃ + 3 * x₃^2) + (2 * x₄ + 3 * x₄^2))`,
then `3^N` divides `6 * (x₁ - x₃) * (x₁ - x₄)`. -/
theorem three_adic_same_level_dvd {N : ℕ} {x₁ x₂ x₃ x₄ : ℤ}
    (hsum : x₁ + x₂ = x₃ + x₄)
    (hdvd : ((3 : ℤ) ^ N) ∣
      ((2 * x₁ + 3 * x₁ ^ 2) + (2 * x₂ + 3 * x₂ ^ 2)) -
      ((2 * x₃ + 3 * x₃ ^ 2) + (2 * x₄ + 3 * x₄ ^ 2))) :
    ((3 : ℤ) ^ N) ∣ 6 * (x₁ - x₃) * (x₁ - x₄) := by
  have hsq := sq_add_sq_sub_eq_mul hsum
  have hident : ((2 * x₁ + 3 * x₁ ^ 2) + (2 * x₂ + 3 * x₂ ^ 2)) -
      ((2 * x₃ + 3 * x₃ ^ 2) + (2 * x₄ + 3 * x₄ ^ 2)) =
      6 * (x₁ - x₃) * (x₁ - x₄) := by
    calc ((2 * x₁ + 3 * x₁ ^ 2) + (2 * x₂ + 3 * x₂ ^ 2)) -
           ((2 * x₃ + 3 * x₃ ^ 2) + (2 * x₄ + 3 * x₄ ^ 2))
        = 2 * ((x₁ + x₂) - (x₃ + x₄)) + 3 * ((x₁ ^ 2 + x₂ ^ 2) - (x₃ ^ 2 + x₄ ^ 2)) := by ring
      _ = 2 * ((x₃ + x₄) - (x₃ + x₄)) + 3 * (2 * (x₁ - x₃) * (x₁ - x₄)) := by rw [hsum, hsq]
      _ = 6 * (x₁ - x₃) * (x₁ - x₄) := by ring
  rwa [← hident]

/-- Forward Difference Magnitude Bound from Top Agreement Index (Theorem 10):
If `d₁ s = d₂ s` for all `k ≤ s < n` (where `k ≤ n`) and `2 * |d₁ s - d₂ s| < B s` for `s < k`,
then `2 * |signedMixedRadix B n d₁ - signedMixedRadix B n d₂| < placeWeight B k`. -/
theorem abs_signedMixedRadix_sub_lt_of_eq_above {B : ℕ → ℕ} (hB : ∀ s, 0 < B s)
    {k n : ℕ} (hkn : k ≤ n) {d₁ d₂ : ℕ → ℤ}
    (hdiff : ∀ s < k, 2 * |d₁ s - d₂ s| < (B s : ℤ))
    (heq_above : ∀ s, k ≤ s → s < n → d₁ s = d₂ s) :
    2 * |signedMixedRadix B n d₁ - signedMixedRadix B n d₂| < (placeWeight B k : ℤ) := by
  rw [signedMixedRadix_sub]
  have hpad : signedMixedRadix B n (fun s => d₁ s - d₂ s) =
              signedMixedRadix B k (fun s => d₁ s - d₂ s) := by
    induction hkn with
    | refl => rfl
    | @step m hkm ih =>
      rw [signedMixedRadix_succ, heq_above m hkm (Nat.lt_succ_self m), sub_self, zero_mul, add_zero]
      exact ih (fun s hks hsm => heq_above s hks (Nat.lt_succ_of_lt hsm))
  rw [hpad]
  exact abs_signedMixedRadix_lt_half hB k (fun s => d₁ s - d₂ s) hdiff


lemma placeWeight_dvd_of_le (B : ℕ → ℕ) {r s : ℕ} (hrs : r ≤ s) :
    placeWeight B r ∣ placeWeight B s := by
  induction hrs with
  | refl => exact dvd_rfl
  | @step m _ ih =>
    rw [placeWeight_succ]
    exact dvd_mul_of_dvd_left ih (B m)

lemma placeWeight_dvd_signedMixedRadix_sub_prefix (B : ℕ → ℕ) {r n : ℕ} (hrn : r ≤ n)
    (d : ℕ → ℤ) :
    (placeWeight B r : ℤ) ∣ signedMixedRadix B n d - signedMixedRadix B r d := by
  induction hrn with
  | refl => simp
  | @step m hrm ih =>
    rw [signedMixedRadix_succ, add_sub_right_comm]
    apply dvd_add ih
    have hdvd : (placeWeight B r : ℤ) ∣ (placeWeight B m : ℤ) :=
      Int.natCast_dvd_natCast.mpr (placeWeight_dvd_of_le B hrm)
    exact dvd_mul_of_dvd_right hdvd (d m)

/-- Bottom-Digit Agreement from Place-Weight Divisibility (Theorem 9 & Theorem 50):
If `(placeWeight B r : ℤ)` divides `signedMixedRadix B n d₁ - signedMixedRadix B n d₂` (`r ≤ n`)
and `2 * |d₁ s - d₂ s| < B s` for all `s < r`, then `d₁ s = d₂ s` for all `s < r`. -/
theorem signedMixedRadix_eq_below_of_dvd_placeWeight {B : ℕ → ℕ} (hB : ∀ s, 0 < B s)
    {r n : ℕ} (hrn : r ≤ n) {d₁ d₂ : ℕ → ℤ}
    (hdiff : ∀ s < r, 2 * |d₁ s - d₂ s| < (B s : ℤ))
    (hdvd : (placeWeight B r : ℤ) ∣ signedMixedRadix B n d₁ - signedMixedRadix B n d₂) :
    ∀ s < r, d₁ s = d₂ s := by
  rw [signedMixedRadix_sub] at hdvd
  have hdvd_top := placeWeight_dvd_signedMixedRadix_sub_prefix B hrn (fun s => d₁ s - d₂ s)
  have hdvd_bot : (placeWeight B r : ℤ) ∣ signedMixedRadix B r (fun s => d₁ s - d₂ s) := by
    have hsub := dvd_sub hdvd hdvd_top
    simpa using hsub
  have hlt_half := abs_signedMixedRadix_lt_half hB r (fun s => d₁ s - d₂ s) hdiff
  have hlt : (signedMixedRadix B r (fun s => d₁ s - d₂ s)).natAbs < placeWeight B r := by
    have habs : ((signedMixedRadix B r (fun s => d₁ s - d₂ s)).natAbs : ℤ) =
        |signedMixedRadix B r (fun s => d₁ s - d₂ s)| := Int.natCast_natAbs _
    omega
  have hdvd_nat : placeWeight B r ∣ (signedMixedRadix B r (fun s => d₁ s - d₂ s)).natAbs :=
    Int.natCast_dvd.mp hdvd_bot
  have hzero_nat : (signedMixedRadix B r (fun s => d₁ s - d₂ s)).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt
  have hzero : signedMixedRadix B r d₁ = signedMixedRadix B r d₂ := by
    have h := Int.natAbs_eq_zero.mp hzero_nat
    rw [← signedMixedRadix_sub] at h
    linarith
  exact signedMixedRadix_inj hB r hdiff hzero


lemma placeWeight_le_mixedRadix_of_pos_top {m : ℕ → ℕ} (hm : ∀ s, 0 < m s)
    {k j : ℕ} (hjk : j < k) {u : ℕ → ℕ} (hu_pos : 1 ≤ u k) :
    placeWeight m (j + 1) ≤ mixedRadix m (k + 1) u := by
  rw [mixedRadix_succ]
  have hmono : placeWeight m (j + 1) ≤ placeWeight m k := placeWeight_mono hm hjk
  have hmul : placeWeight m k ≤ u k * placeWeight m k := Nat.le_mul_of_pos_left _ hu_pos
  omega

/-- Shared-Prime Cross-Level Sidon Theorem when the top coordinate satisfies `1 ≤ u₁ k`:
If `P k = P j = P` with `placeWeight m (k + 1) ≤ P ≤ placeWeight p (j + 1)` and `1 ≤ u₁ k`,
then any cross-level collision between level `k` and level `j < k` is trivial. -/
theorem encodeElem_shared_prime_cross_level_of_pos_top {p m : ℕ → ℕ}
    (hp : ∀ s, 0 < p s) (hm : ∀ s, 0 < m s)
    {k j P : ℕ} (hjk : j < k) (hP : Nat.Prime P) (hP2 : 2 < P)
    (hP_gt : placeWeight m (k + 1) ≤ P) (hP_lt : P ≤ placeWeight p (j + 1))
    {u₁ u₂ u₃ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s, u₁ s < m s) (hu₂ : ∀ s, u₂ s < m s)
    (hu₃ : ∀ s, u₃ s < m s) (hu₄ : ∀ s, u₄ s < m s)
    (hz₁ : ∀ s ≥ k + 1, u₁ s = 0) (hz₂ : ∀ s ≥ j + 1, u₂ s = 0)
    (hz₃ : ∀ s ≥ k + 1, u₃ s = 0) (hz₄ : ∀ s ≥ j + 1, u₄ s = 0)
    (hu₁_pos : 1 ≤ u₁ k)
    (heq : encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P) +
           encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P) =
           encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P) +
           encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P)) :
    encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P) =
    encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P) ∧
    encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P) =
    encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P) :=
  encodeElem_shared_prime_cross_level hp hjk hP hP2 hP_gt hP_lt
    hu₁ hu₂ hu₃ hu₄ hz₁ hz₂ hz₃ hz₄
    (placeWeight_le_mixedRadix_of_pos_top hm hjk hu₁_pos) heq


/-- Canonical prime in `(2 * M, 4 * M]` for `M ≥ 1` via Bertrand's postulate
(`Nat.exists_prime_lt_and_le_two_mul`). -/
noncomputable def bertrandPrime (M : ℕ) : ℕ :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul (2 * max M 1) (by omega))

lemma bertrandPrime_spec (M : ℕ) :
    Nat.Prime (bertrandPrime M) ∧ 2 * max M 1 < bertrandPrime M ∧
    bertrandPrime M ≤ 2 * (2 * max M 1) :=
  Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (2 * max M 1) (by omega))

lemma bertrandPrime_prime (M : ℕ) : Nat.Prime (bertrandPrime M) :=
  (bertrandPrime_spec M).1

lemma bertrandPrime_gt_two (M : ℕ) : 2 < bertrandPrime M := by
  have h := (bertrandPrime_spec M).2.1
  omega

lemma le_bertrandPrime_div_two (M : ℕ) : M ≤ bertrandPrime M / 2 := by
  have h := (bertrandPrime_spec M).2.1
  omega

lemma le_bertrandPrime (M : ℕ) : M ≤ bertrandPrime M := by
  have h := (bertrandPrime_spec M).2.1
  omega

lemma bertrandPrime_le_four_mul {M : ℕ} (hM : 1 ≤ M) : bertrandPrime M ≤ 4 * M := by
  have h := (bertrandPrime_spec M).2.2
  have hmax : max M 1 = M := max_eq_left hM
  omega

/-- Unified Cross-Level Dispatch Lemma (Theorem 49):
For any `j < k`, if either:
1. `P k = P j` with `P k ≤ placeWeight p (j + 1)` and `1 ≤ u₁ k` (Same-Epoch Case), or
2. `u₁ = u₃` (Expurgated / Collision-Free Case),
then the cross-level collision is trivial on both level `k` and level `j`. -/
theorem cross_level_of_shared_or_eq {p m P : ℕ → ℕ}
    (hp : ∀ s, 0 < p s) (hm : ∀ s, 0 < m s)
    {k j : ℕ} (hjk : j < k)
    (hP_prime : Nat.Prime (P k)) (hP2 : 2 < P k)
    (hP_gt : placeWeight m (k + 1) ≤ P k)
    {u₁ u₂ u₃ u₄ : ℕ → ℕ}
    (hu₁ : ∀ s, u₁ s < m s) (hu₂ : ∀ s, u₂ s < m s)
    (hu₃ : ∀ s, u₃ s < m s) (hu₄ : ∀ s, u₄ s < m s)
    (hz₁ : ∀ s ≥ k + 1, u₁ s = 0) (hz₂ : ∀ s ≥ j + 1, u₂ s = 0)
    (hz₃ : ∀ s ≥ k + 1, u₃ s = 0) (hz₄ : ∀ s ≥ j + 1, u₄ s = 0)
    (hCase : (P k = P j ∧ P k ≤ placeWeight p (j + 1) ∧ 1 ≤ u₁ k) ∨ u₁ = u₃)
    (heq : encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P k) +
           encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P j) =
           encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P k) +
           encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P j)) :
    encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P k) =
    encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P k) ∧
    encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P j) =
    encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P j) := by
  rcases hCase with ⟨hP_eq, hP_lt_j, hu₁_pos⟩ | rfl
  · rw [← hP_eq] at heq ⊢
    exact encodeElem_shared_prime_cross_level_of_pos_top hp hm hjk hP_prime hP2 hP_gt hP_lt_j
      hu₁ hu₂ hu₃ hu₄ hz₁ hz₂ hz₃ hz₄ hu₁_pos heq
  · exact ⟨rfl, by omega⟩


lemma placeWeight_four_mul (m : ℕ → ℕ) (N : ℕ) :
    placeWeight (fun s => 4 * m s) N = 4 ^ N * placeWeight m N := by
  induction N with
  | zero => simp [placeWeight_zero]
  | succ N ih =>
    rw [placeWeight_succ, placeWeight_succ, ih, pow_succ]
    ring

lemma placeWeight_outerBase_four_mul (m : ℕ → ℕ) (N : ℕ) :
    placeWeight (outerBase (fun s => 4 * m s) m) (3 * N) =
      48 ^ N * (placeWeight m N) ^ 2 := by
  rw [placeWeight_outerBase_mul_three, placeWeight_four_mul]
  have h48 : (48 : ℕ) ^ N = 12 ^ N * 4 ^ N := by
    rw [← Nat.mul_pow]
  rw [h48]
  ring

/-- Specialization of `erdos_39_from_level_family` to `p s = 4 * m s` and
`P k = bertrandPrime (placeWeight m (k + 1))`, eliminating all prime-existence and
quadratic-base hypotheses and reducing the outer place weight to `48 ^ (k + 2) * (placeWeight m (k + 2)) ^ 2`. -/
theorem erdos_39_from_bertrandPrime {m : ℕ → ℕ} (hm : ∀ s, 0 < m s)
    (U : ℕ → Finset (ℕ → ℕ))
    (hU_lt : ∀ k, ∀ u ∈ U k, ∀ s, u s < m s)
    (hU_zero : ∀ k, ∀ u ∈ U k, ∀ s ≥ k + 1, u s = 0)
    (hCard : ∀ k, k < (U k).card)
    (hCross : ∀ k j, j < k → ∀ u₁ ∈ U k, ∀ u₃ ∈ U k, ∀ u₂ ∈ U j, ∀ u₄ ∈ U j,
      let p := fun s => 4 * m s
      let P := fun l => bertrandPrime (placeWeight m (l + 1))
      encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P k) +
      encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P j) =
      encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P k) +
      encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P j) →
      encodeElem p m k u₁ ((mixedRadix m (k + 1) u₁) ^ 2 % P k) =
      encodeElem p m k u₃ ((mixedRadix m (k + 1) u₃) ^ 2 % P k) ∧
      encodeElem p m j u₂ ((mixedRadix m (j + 1) u₂) ^ 2 % P j) =
      encodeElem p m j u₄ ((mixedRadix m (j + 1) u₄) ^ 2 % P j))
    (hGrowth : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ K : ℕ, ∀ k ≥ K,
      ((48 ^ (k + 2) * (placeWeight m (k + 2)) ^ 2 : ℕ) : ℝ) ^ (1 / 2 - ε) ≤ ((U k).card : ℝ)) :
    ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ᵉ (ε > (0 : ℝ)),
      (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[Filter.atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
  let p : ℕ → ℕ := fun s => 4 * m s
  let P : ℕ → ℕ := fun k => bertrandPrime (placeWeight m (k + 1))
  have hp : ∀ s, 0 < p s := fun s => by dsimp [p]; have := hm s; omega
  have hP_lt : ∀ k, P k ≤ placeWeight p (k + 1) := by
    intro k
    dsimp [P, p]
    rw [placeWeight_four_mul]
    have h1 : P k ≤ 4 * placeWeight m (k + 1) :=
      bertrandPrime_le_four_mul (placeWeight_pos hm (k + 1))
    have h4 : 4 ≤ 4 ^ (k + 1) := by
      have : 4 ^ 1 ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    nlinarith
  apply erdos_39_from_level_family hp hm
    (fun k => bertrandPrime_prime _) (fun k => bertrandPrime_gt_two _)
    (fun k => le_bertrandPrime _) hP_lt U hU_lt hU_zero hCard hCross
  intro ε hε hε_half
  obtain ⟨K, hK⟩ := hGrowth ε hε hε_half
  refine ⟨K, fun k hk => ?_⟩
  rw [placeWeight_outerBase_four_mul m (k + 2)]
  exact hK k hk


/-- Canonical growing coordinate alphabet `baseM s = 4 ^ (s + 1)`. -/
def baseM (s : ℕ) : ℕ := 4 ^ (s + 1)

lemma baseM_pos (s : ℕ) : 0 < baseM s := by
  unfold baseM
  positivity

/-- Closed-form identity `placeWeight baseM k = 4 ^ (k * (k + 1) / 2)`. -/
theorem placeWeight_baseM (k : ℕ) :
    placeWeight baseM k = 4 ^ (k * (k + 1) / 2) := by
  induction k with
  | zero => simp [placeWeight_zero]
  | succ k ih =>
    rw [placeWeight_succ, ih, baseM, ← pow_add]
    congr 1
    have h : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
      have hring : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [hring, Nat.add_mul_div_left _ _ (by omega)]
    exact h


/-- Upper bound on the outer place weight for `baseM`:
`48 ^ (k + 2) * (placeWeight baseM (k + 2)) ^ 2 ≤ 4 ^ ((k + 2) * (k + 6))`. -/
theorem outer_placeWeight_baseM_le (k : ℕ) :
    48 ^ (k + 2) * (placeWeight baseM (k + 2)) ^ 2 ≤ 4 ^ ((k + 2) * (k + 6)) := by
  rw [placeWeight_baseM]
  have h48 : (48 : ℕ) ^ (k + 2) ≤ (4 ^ 3) ^ (k + 2) :=
    Nat.pow_le_pow_left (by omega) (k + 2)
  rw [← pow_mul] at h48
  rw [← pow_mul]
  have h2 : (k + 2) * (k + 3) / 2 * 2 ≤ (k + 2) * (k + 3) :=
    Nat.div_mul_le_self _ 2
  have hpow2 : 4 ^ ((k + 2) * (k + 3) / 2 * 2) ≤ 4 ^ ((k + 2) * (k + 3)) :=
    Nat.pow_le_pow_right (by omega) h2
  calc 48 ^ (k + 2) * 4 ^ ((k + 2) * (k + 3) / 2 * 2)
      ≤ 4 ^ (3 * (k + 2)) * 4 ^ ((k + 2) * (k + 3)) := Nat.mul_le_mul h48 hpow2
    _ = 4 ^ (3 * (k + 2) + (k + 2) * (k + 3)) := (pow_add 4 _ _).symm
    _ = 4 ^ ((k + 2) * (k + 6)) := by congr 1; ring

/-- Real-power (`rpow`) asymptotic bound for powers of 4:
If `((k + 2) * (k + 6) : ℝ) * (1 / 2 - ε) ≤ (E : ℝ)` for `0 < ε < 1 / 2`, then
`((48 ^ (k + 2) * (placeWeight baseM (k + 2)) ^ 2 : ℕ) : ℝ) ^ (1 / 2 - ε) ≤ (4 ^ E : ℕ)`. -/
theorem rpow_outer_placeWeight_baseM_le {k E : ℕ} {ε : ℝ}
    (_hε_pos : 0 < ε) (hε_half : ε < 1 / 2)
    (hexp : ((k + 2) * (k + 6) : ℝ) * (1 / 2 - ε) ≤ (E : ℝ)) :
    ((48 ^ (k + 2) * (placeWeight baseM (k + 2)) ^ 2 : ℕ) : ℝ) ^ (1 / 2 - ε) ≤
      ((4 ^ E : ℕ) : ℝ) := by
  have hle_nat := outer_placeWeight_baseM_le k
  have hle_real : ((48 ^ (k + 2) * (placeWeight baseM (k + 2)) ^ 2 : ℕ) : ℝ) ≤
      (4 : ℝ) ^ ((k + 2) * (k + 6)) := by
    exact_mod_cast hle_nat
  have hrpow1 : ((48 ^ (k + 2) * (placeWeight baseM (k + 2)) ^ 2 : ℕ) : ℝ) ^ (1 / 2 - ε) ≤
      ((4 : ℝ) ^ ((k + 2) * (k + 6))) ^ (1 / 2 - ε) :=
    Real.rpow_le_rpow (by positivity) hle_real (by linarith)
  rw [← Real.rpow_natCast (4 : ℝ) ((k + 2) * (k + 6)),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4)] at hrpow1
  have hrpow2 : (4 : ℝ) ^ ((((k + 2) * (k + 6) : ℕ) : ℝ) * (1 / 2 - ε)) ≤ (4 : ℝ) ^ (E : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact hexp
  have hcastE : (4 : ℝ) ^ (E : ℝ) = ((4 ^ E : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    norm_cast
  linarith

/-- For every `0 < ε < 1 / 2`, eventually
`((48 ^ (k + 2) * (placeWeight baseM (k + 2)) ^ 2 : ℕ) : ℝ) ^ (1 / 2 - ε) ≤ (placeWeight baseM k : ℝ)`. -/
theorem eventually_rpow_outer_placeWeight_baseM_le (ε : ℝ) (hε_pos : 0 < ε) (hε_half : ε < 1 / 2) :
    ∃ K : ℕ, ∀ k ≥ K,
      ((48 ^ (k + 2) * (placeWeight baseM (k + 2)) ^ 2 : ℕ) : ℝ) ^ (1 / 2 - ε) ≤
        (placeWeight baseM k : ℝ) := by
  refine ⟨Nat.ceil (8 / ε) + 6, fun k hk => ?_⟩
  rw [placeWeight_baseM k]
  apply rpow_outer_placeWeight_baseM_le hε_pos hε_half
  have hdiv_nat : k * (k + 1) ≤ 2 * (k * (k + 1) / 2) + 1 := by omega
  have hdiv_real : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * ((k * (k + 1) / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hdiv_nat
  have hk_ge : (8 / ε : ℝ) + 6 ≤ (k : ℝ) := by
    have hceil : (8 / ε : ℝ) ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil (8 / ε)
    have hk_cast : (Nat.ceil (8 / ε) : ℝ) + 6 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hε_mul : 8 ≤ ε * ((k : ℝ) + 6) := by
    have h1 : 8 / ε ≤ (k : ℝ) + 6 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
    have h3 : ε * (8 / ε) = 8 := mul_div_cancel₀ 8 (ne_of_gt hε_pos)
    linarith
  have hk2_pos : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have hquad : ((k : ℝ) + 2) * 8 ≤ ((k : ℝ) + 2) * (ε * ((k : ℝ) + 6)) :=
    mul_le_mul_of_nonneg_left hε_mul hk2_pos
  nlinarith


lemma lt_placeWeight_baseM (k : ℕ) : k < placeWeight baseM k := by
  induction k with
  | zero => simp [placeWeight_zero]
  | succ k ih =>
    rw [placeWeight_succ, baseM]
    have h4 : 4 ≤ 4 ^ (k + 1) := by
      have : 4 ^ 1 ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hpos : 1 ≤ placeWeight baseM k := placeWeight_pos baseM_pos k
    nlinarith

/-- Complete Reduction of Erdős Problem 39 to a `baseM` Level Family:
Discharges `hGrowth`, `hCard`, prime existence (`bertrandPrime`), and mixed-radix bounds,
leaving only `U : ℕ → Finset (ℕ → ℕ)` with `placeWeight baseM k ≤ (U k).card` and `hCross`. -/
theorem erdos_39_from_baseM_family
    (U : ℕ → Finset (ℕ → ℕ))
    (hU_lt : ∀ k, ∀ u ∈ U k, ∀ s, u s < baseM s)
    (hU_zero : ∀ k, ∀ u ∈ U k, ∀ s ≥ k + 1, u s = 0)
    (hCard_ge : ∀ k, placeWeight baseM k ≤ (U k).card)
    (hCross : ∀ k j, j < k → ∀ u₁ ∈ U k, ∀ u₃ ∈ U k, ∀ u₂ ∈ U j, ∀ u₄ ∈ U j,
      let p := fun s => 4 * baseM s
      let P := fun l => bertrandPrime (placeWeight baseM (l + 1))
      encodeElem p baseM k u₁ ((mixedRadix baseM (k + 1) u₁) ^ 2 % P k) +
      encodeElem p baseM j u₂ ((mixedRadix baseM (j + 1) u₂) ^ 2 % P j) =
      encodeElem p baseM k u₃ ((mixedRadix baseM (k + 1) u₃) ^ 2 % P k) +
      encodeElem p baseM j u₄ ((mixedRadix baseM (j + 1) u₄) ^ 2 % P j) →
      encodeElem p baseM k u₁ ((mixedRadix baseM (k + 1) u₁) ^ 2 % P k) =
      encodeElem p baseM k u₃ ((mixedRadix baseM (k + 1) u₃) ^ 2 % P k) ∧
      encodeElem p baseM j u₂ ((mixedRadix baseM (j + 1) u₂) ^ 2 % P j) =
      encodeElem p baseM j u₄ ((mixedRadix baseM (j + 1) u₄) ^ 2 % P j)) :
    ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ᵉ (ε > (0 : ℝ)),
      (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[Filter.atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
  apply erdos_39_from_bertrandPrime baseM_pos U hU_lt hU_zero
  · intro k
    exact lt_of_lt_of_le (lt_placeWeight_baseM k) (hCard_ge k)
  · exact hCross
  · intro ε hε_pos hε_half
    obtain ⟨K, hK⟩ := eventually_rpow_outer_placeWeight_baseM_le ε hε_pos hε_half
    refine ⟨K, fun k hk => ?_⟩
    have hle : (placeWeight baseM k : ℝ) ≤ ((U k).card : ℝ) := by
      exact_mod_cast hCard_ge k
    linarith [hK k hk]





end Erdos39
