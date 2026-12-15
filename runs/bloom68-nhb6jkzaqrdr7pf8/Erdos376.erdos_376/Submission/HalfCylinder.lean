import Submission.KummerBridge
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos376

open Nat

/-! ## Per-index characterization of `LowDigits` -/

/-- The base-`b` digit of `n` at index `i`. -/
def digitAt (b i n : ℕ) : ℕ := n / b ^ i % b

/-- `LowDigits b n` iff every indexed base-`b` digit is `≤ (b - 1) / 2`. -/
theorem lowDigits_iff_digitAt {b n : ℕ} (hb : 2 ≤ b) :
    LowDigits b n ↔ ∀ i, digitAt b i n ≤ (b - 1) / 2 := by
  unfold LowDigits digitAt
  constructor
  · intro h i
    rw [← getD_digits n i hb]
    rcases lt_or_ge i (Nat.digits b n).length with hi | hi
    · simp_all
    · simp_all
  · intro h d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    rw [← List.getD_eq_getElem _ 0 hi, getD_digits n i hb]
    exact h i

/-- For `i < k`, the index-`i` base-`b` digit of `u + b^k * h` is the digit of `u`. -/
theorem digitAt_add_low {b : ℕ} (hb : 1 ≤ b) {k u h i : ℕ} (hik : i < k) :
    digitAt b i (u + b ^ k * h) = digitAt b i u := by
  unfold digitAt
  set c := b ^ (k - (i + 1)) * h with hc
  have hsplit : b ^ k * h = (b * c) * b ^ i := by
    have : b * c * b ^ i = b ^ (1 + (k - (i + 1)) + i) * h := by
      rw [hc, pow_add, pow_add, pow_one]; ring
    rw [this]; congr 2; omega
  rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos (by omega) i),
      Nat.add_mul_mod_self_left]

/-- For `k ≤ i` and `u < b^k`, the index-`i` base-`b` digit of `u + b^k * h` is the
index-`(i - k)` digit of `h`. -/
theorem digitAt_add_high {b : ℕ} {k u h i : ℕ} (hu : u < b ^ k) (hki : k ≤ i) :
    digitAt b i (u + b ^ k * h) = digitAt b (i - k) h := by
  unfold digitAt
  have hbk0 : 0 < b ^ k := Nat.pos_of_ne_zero (by rintro h0; rw [h0] at hu; omega)
  have hbk : b ^ i = b ^ k * b ^ (i - k) := by rw [← pow_add]; congr 1; omega
  have hdiv : (u + b ^ k * h) / b ^ k = h := by
    rw [Nat.add_mul_div_left _ _ hbk0, Nat.div_eq_of_lt hu, zero_add]
  rw [hbk, ← Nat.div_div_eq_div_mul, hdiv]

/-- Disjoint base-`b` decomposition of `LowDigits`. -/
theorem lowDigits_add_mul_pow_iff {b : ℕ} (hb : 2 ≤ b) {k u h : ℕ} (hu : u < b ^ k) :
    LowDigits b (u + b ^ k * h) ↔ LowDigits b u ∧ LowDigits b h := by
  rw [lowDigits_iff_digitAt hb, lowDigits_iff_digitAt hb, lowDigits_iff_digitAt hb]
  constructor
  · intro H
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rcases lt_or_ge i k with hik | hki
      · have := H i; rwa [digitAt_add_low (by omega) hik] at this
      · have hbi : b ^ k ≤ b ^ i := Nat.pow_le_pow_right (by omega) hki
        have : u / b ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hu hbi)
        simp [digitAt, this]
    · have := H (k + j)
      rw [digitAt_add_high hu (Nat.le_add_right k j)] at this
      simpa [Nat.add_sub_cancel_left] using this
  · rintro ⟨hlu, hlh⟩ i
    rcases lt_or_ge i k with hik | hki
    · rw [digitAt_add_low (by omega) hik]; exact hlu i
    · rw [digitAt_add_high hu hki]; exact hlh (i - k)

theorem lowDigits_mod_and_div_iff {b : ℕ} (hb : 2 ≤ b) (k n : ℕ) :
    LowDigits b n ↔ LowDigits b (n % b ^ k) ∧ LowDigits b (n / b ^ k) := by
  have hbk : 0 < b ^ k := pow_pos (by omega) k
  have hu : n % b ^ k < b ^ k := Nat.mod_lt n hbk
  conv_lhs => rw [← Nat.mod_add_div n (b ^ k)]
  exact lowDigits_add_mul_pow_iff hb hu

theorem lowDigits_zero (b : ℕ) : LowDigits b 0 := by
  simp [LowDigits]

/-! ## Digit-free Half-Cylinder Characterization (`InS`) -/

/-- `InS b k n`: for every scale `j ≥ k`, `n % b^j ≤ (b^j - 1) / 2`. -/
def InS (b k n : ℕ) : Prop :=
  ∀ j, k ≤ j → n % b ^ j ≤ (b ^ j - 1) / 2

theorem inS_step_iff (b k n : ℕ) :
    InS b k n ↔ InS b (k + 1) n ∧ n % b ^ k ≤ (b ^ k - 1) / 2 := by
  unfold InS
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h k (le_refl k)⟩
  · rintro ⟨h1, h0⟩ j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact h0
    · exact h1 j hlt

theorem lowDigits_le_half_pow {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b) :
    ∀ k n, n < b ^ k → LowDigits b n → 2 * n + 1 ≤ b ^ k := by
  intro k
  induction k with
  | zero =>
      intro n hn _
      simp only [pow_zero] at hn ⊢
      omega
  | succ k ih =>
      intro n hn hlow
      have hb2 : 2 ≤ b := by omega
      have hbk : 0 < b ^ k := pow_pos (by omega) k
      have hsplit := (lowDigits_mod_and_div_iff hb2 k n).mp hlow
      have hmod_lt : n % b ^ k < b ^ k := Nat.mod_lt n hbk
      have hih := ih (n % b ^ k) hmod_lt hsplit.1
      have hdiv_lt : n / b ^ k < b := by
        rw [Nat.div_lt_iff_lt_mul hbk]
        simpa [pow_succ, Nat.mul_comm] using hn
      have hdig : n / b ^ k ≤ (b - 1) / 2 := by
        have hd0 := (lowDigits_iff_digitAt hb2).mp hsplit.2 0
        simpa [digitAt, Nat.mod_eq_of_lt hdiv_lt] using hd0
      have hB2 : 2 * ((b - 1) / 2) = b - 1 := by
        obtain ⟨c, rfl⟩ := hbodd; omega
      have hdiv_bound : 2 * (n / b ^ k) ≤ b - 1 := by omega
      have hdecomp : n = n % b ^ k + b ^ k * (n / b ^ k) := (Nat.mod_add_div n (b ^ k)).symm
      have hpow : b ^ (k + 1) = b ^ k * (b - 1) + b ^ k := by
        rw [pow_succ]
        have : b = (b - 1) + 1 := by omega
        conv_lhs => rhs; rw [this]
        ring
      calc 2 * n + 1
          = 2 * (n % b ^ k) + 1 + b ^ k * (2 * (n / b ^ k)) := by
            conv_lhs => rw [hdecomp]
            ring
        _ ≤ b ^ k + b ^ k * (b - 1) := by
            have := Nat.mul_le_mul_left (b ^ k) hdiv_bound
            omega
        _ = b ^ (k + 1) := by rw [hpow]; ring

/-- **Digit-Free Half-Cylinder Theorem**: For any odd `b ≥ 3`,
`LowDigits b n ↔ ∀ j ≥ 1, n % b^j ≤ (b^j - 1) / 2`. -/
theorem lowDigits_iff_inS_one {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b) (n : ℕ) :
    LowDigits b n ↔ InS b 1 n := by
  have hb2 : 2 ≤ b := by omega
  constructor
  · intro hlow j _hj
    have hsplit := (lowDigits_mod_and_div_iff hb2 j n).mp hlow
    have hlt : n % b ^ j < b ^ j := Nat.mod_lt n (pow_pos (by omega) j)
    have h2 := lowDigits_le_half_pow hb3 hbodd j (n % b ^ j) hlt hsplit.1
    omega
  · intro hinS
    rw [lowDigits_iff_digitAt hb2]
    intro i
    have hmod := hinS (i + 1) (by omega)
    have hbi : 0 < b ^ i := pow_pos (by omega) i
    have hB2 : 2 * ((b - 1) / 2) = b - 1 := by
      obtain ⟨c, rfl⟩ := hbodd; omega
    unfold digitAt
    have h_eq : n / b ^ i % b = (n % b ^ (i + 1)) / b ^ i := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [h_eq]
    by_contra hcon
    push Not at hcon
    have hge : ((b - 1) / 2 + 1) * b ^ i ≤ (n % b ^ (i + 1)) / b ^ i * b ^ i :=
      Nat.mul_le_mul_right (b ^ i) hcon
    have hle : (n % b ^ (i + 1)) / b ^ i * b ^ i ≤ n % b ^ (i + 1) :=
      Nat.div_mul_le_self _ _
    have h2 : 2 * (((b - 1) / 2 + 1) * b ^ i) = b ^ (i + 1) + b ^ i := by
      rw [pow_succ]
      calc 2 * (((b - 1) / 2 + 1) * b ^ i)
          = (2 * ((b - 1) / 2) + 2) * b ^ i := by ring
        _ = (b - 1 + 2) * b ^ i := by rw [hB2]
        _ = (b + 1) * b ^ i := by congr 1; omega
        _ = b ^ i * b + b ^ i := by ring
    omega

/-! ## Finite LowDigits Sets, Cardinality `(b+1)/2 ^ k`, and Reflection Involution -/

/-- The finite set of `LowDigits b` integers in `[0, b^k)`. -/
noncomputable def LowDigitsSet (b k : ℕ) : Finset ℕ :=
  haveI : DecidablePred (LowDigits b) := Classical.decPred _
  (Finset.range (b ^ k)).filter (LowDigits b)

theorem mem_lowDigitsSet {b k n : ℕ} :
    n ∈ LowDigitsSet b k ↔ n < b ^ k ∧ LowDigits b n := by
  simp [LowDigitsSet]

/-- Cardinality of `LowDigitsSet b k` is `((b + 1) / 2) ^ k` for odd `b ≥ 3`. -/
theorem card_lowDigitsSet {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b) (k : ℕ) :
    (LowDigitsSet b k).card = ((b + 1) / 2) ^ k := by
  have hb2 : 2 ≤ b := by omega
  have hr : (b - 1) / 2 + 1 = (b + 1) / 2 := by
    obtain ⟨c, rfl⟩ := hbodd; omega
  induction k with
  | zero =>
      have hset : LowDigitsSet b 0 = {0} := by
        ext n
        rw [mem_lowDigitsSet, pow_zero, Finset.mem_singleton]
        constructor
        · rintro ⟨hn, _⟩; omega
        · rintro rfl; exact ⟨by omega, lowDigits_zero b⟩
      simp [hset]
  | succ k ih =>
      have hbk : 0 < b ^ k := pow_pos (by omega) k
      set S := LowDigitsSet b k ×ˢ Finset.range ((b + 1) / 2)
      have hbij : Finset.image (fun p : ℕ × ℕ => p.1 + b ^ k * p.2) S =
          LowDigitsSet b (k + 1) := by
        ext n
        simp only [Finset.mem_image, S, Finset.mem_product, mem_lowDigitsSet,
          Finset.mem_range, Prod.exists]
        constructor
        · rintro ⟨u, d, ⟨⟨hu, hlu⟩, hd⟩, rfl⟩
          have hd_le : d ≤ (b - 1) / 2 := by omega
          have hd_lt : d < b := by omega
          have hn_lt : u + b ^ k * d < b ^ (k + 1) := by
            rw [pow_succ]
            have : b ^ k * d + b ^ k ≤ b ^ k * b := by
              calc b ^ k * d + b ^ k = b ^ k * (d + 1) := by ring
                _ ≤ b ^ k * b := Nat.mul_le_mul_left _ (by omega)
            omega
          have hld : LowDigits b d := by
            rw [lowDigits_iff_digitAt hb2]
            intro i
            rcases i with _ | i
            · simpa [digitAt, Nat.mod_eq_of_lt hd_lt] using hd_le
            · have hbpow : b ≤ b ^ (i + 1) := by
                simpa [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ i + 1)
              have : d / b ^ (i + 1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hd_lt hbpow)
              simp [digitAt, this]
          exact ⟨hn_lt, (lowDigits_add_mul_pow_iff hb2 hu).mpr ⟨hlu, hld⟩⟩
        · rintro ⟨hn, hln⟩
          refine ⟨n % b ^ k, n / b ^ k, ⟨⟨Nat.mod_lt n hbk, ?_⟩, ?_⟩,
            Nat.mod_add_div n (b ^ k)⟩
          · exact ((lowDigits_mod_and_div_iff hb2 k n).mp hln).1
          · have hdiv_lt : n / b ^ k < b := by
              rw [Nat.div_lt_iff_lt_mul hbk]
              simpa [pow_succ, Nat.mul_comm] using hn
            have hd0 := (lowDigits_iff_digitAt hb2).mp
              (((lowDigits_mod_and_div_iff hb2 k n).mp hln).2) 0
            simp only [digitAt, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hdiv_lt] at hd0
            omega
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + b ^ k * p.2) S := by
        rintro ⟨u1, d1⟩ h1 ⟨u2, d2⟩ h2 heq
        simp only [S, Finset.mem_coe, Finset.mem_product, mem_lowDigitsSet,
          Finset.mem_range] at h1 h2
        dsimp at heq
        have hdiv1 : (u1 + b ^ k * d1) / b ^ k = d1 := by
          rw [Nat.add_mul_div_left _ _ hbk, Nat.div_eq_of_lt h1.1.1, zero_add]
        have hdiv2 : (u2 + b ^ k * d2) / b ^ k = d2 := by
          rw [Nat.add_mul_div_left _ _ hbk, Nat.div_eq_of_lt h2.1.1, zero_add]
        have hd : d1 = d2 := by rw [← hdiv1, ← hdiv2, heq]
        subst hd
        ext <;> omega
      rw [← hbij, Finset.card_image_of_injOn hinj, Finset.card_product,
        ih, Finset.card_range, pow_succ]

/-! ## Finite Solution Sets and Unboundedness Reduction -/

/-- The finite set of solutions to Erdős 376 in `[0, 3^K)`. -/
noncomputable def SolSet (K : ℕ) : Finset ℕ :=
  haveI : DecidablePred (fun n => LowDigits 3 n ∧ LowDigits 5 n ∧ LowDigits 7 n) :=
    Classical.decPred _
  (Finset.range (3 ^ K)).filter (fun n => LowDigits 3 n ∧ LowDigits 5 n ∧ LowDigits 7 n)

/-- If `(SolSet K).card` is unbounded, then `{n | LowDigits 3 n ∧ LowDigits 5 n ∧ LowDigits 7 n}` is infinite. -/
theorem lowDigits_3_5_7_infinite_of_solSet_unbounded
    (hunb : ∀ C : ℕ, ∃ K : ℕ, C < (SolSet K).card) :
    { (n : ℕ) | LowDigits 3 n ∧ LowDigits 5 n ∧ LowDigits 7 n }.Infinite := by
  intro hfin
  obtain ⟨K, hK⟩ := hunb hfin.toFinset.card
  have hsub : SolSet K ⊆ hfin.toFinset := by
    intro x hx
    simp only [SolSet, Finset.mem_filter, Finset.mem_range] at hx
    exact hfin.mem_toFinset.mpr hx.2
  have hle : (SolSet K).card ≤ hfin.toFinset.card := Finset.card_le_card hsub
  omega

/-- Bridge from `SolSet` unboundedness to `Erdos376.erdos_376`. -/
theorem erdos_376_of_solSet_unbounded
    (hunb : ∀ C : ℕ, ∃ K : ℕ, C < (SolSet K).card) :
    { (n : ℕ) | n.centralBinom.Coprime 105 }.Infinite := by
  have hset : { (n : ℕ) | n.centralBinom.Coprime 105 } =
      { (n : ℕ) | LowDigits 3 n ∧ LowDigits 5 n ∧ LowDigits 7 n } := by
    ext n
    exact centralBinom_coprime_105_iff n
  rw [hset]
  exact lowDigits_3_5_7_infinite_of_solSet_unbounded hunb

end Erdos376
