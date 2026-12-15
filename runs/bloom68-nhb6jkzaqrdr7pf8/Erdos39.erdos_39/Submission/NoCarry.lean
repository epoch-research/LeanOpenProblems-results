import FormalConjecturesUtil

/-!
# Variable-Base Mixed-Radix Encoding and No-Carry Addition Lemmas
-/

namespace Erdos39

open Finset

/-- Place weight `∏ i ∈ range s, B i` for variable-base mixed-radix representation. -/
def placeWeight (B : ℕ → ℕ) (s : ℕ) : ℕ :=
  ∏ i ∈ range s, B i

@[simp]
lemma placeWeight_zero (B : ℕ → ℕ) : placeWeight B 0 = 1 := by
  simp [placeWeight]

lemma placeWeight_succ (B : ℕ → ℕ) (s : ℕ) :
    placeWeight B (s + 1) = placeWeight B s * B s := by
  simp [placeWeight, prod_range_succ]

lemma placeWeight_pos {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) (s : ℕ) :
    0 < placeWeight B s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [placeWeight_succ]
    exact Nat.mul_pos ih (hB s)

lemma placeWeight_mono {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) {s t : ℕ} (hst : s ≤ t) :
    placeWeight B s ≤ placeWeight B t := by
  induction hst with
  | refl => rfl
  | @step m _ ih =>
    rw [placeWeight_succ]
    have hBs : 1 ≤ B m := hB m
    nlinarith

/-- Mixed-radix evaluation `∑ s ∈ range n, d s * placeWeight B s`. -/
def mixedRadix (B : ℕ → ℕ) (n : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ s ∈ range n, d s * placeWeight B s

@[simp]
lemma mixedRadix_zero (B : ℕ → ℕ) (d : ℕ → ℕ) : mixedRadix B 0 d = 0 := by
  simp [mixedRadix]

lemma mixedRadix_succ (B : ℕ → ℕ) (n : ℕ) (d : ℕ → ℕ) :
    mixedRadix B (n + 1) d = mixedRadix B n d + d n * placeWeight B n := by
  simp [mixedRadix, sum_range_succ]

lemma mixedRadix_add (B : ℕ → ℕ) (n : ℕ) (d₁ d₂ : ℕ → ℕ) :
    mixedRadix B n d₁ + mixedRadix B n d₂ = mixedRadix B n (fun s => d₁ s + d₂ s) := by
  simp only [mixedRadix, ← sum_add_distrib, add_mul]

lemma mixedRadix_eq_of_DigitsEq (B : ℕ → ℕ) (n : ℕ) {d₁ d₂ : ℕ → ℕ}
    (h : ∀ s < n, d₁ s = d₂ s) :
    mixedRadix B n d₁ = mixedRadix B n d₂ := by
  apply sum_congr rfl
  intro s hs
  rw [h s (mem_range.mp hs)]

lemma mixedRadix_pad_zero (B : ℕ → ℕ) {k n : ℕ} (hkn : k ≤ n) (d : ℕ → ℕ)
    (hzero : ∀ s, k ≤ s → s < n → d s = 0) :
    mixedRadix B n d = mixedRadix B k d := by
  induction hkn with
  | refl => rfl
  | @step m hkm ih =>
    rw [mixedRadix_succ, hzero m hkm (Nat.lt_succ_self m), zero_mul, add_zero]
    exact ih (fun s hks hsm => hzero s hks (Nat.lt_succ_of_lt hsm))

/-- Fundamental upper bound: if `d s < B s` for all `s < n`, then `mixedRadix B n d < placeWeight B n`. -/
lemma mixedRadix_lt_placeWeight {B : ℕ → ℕ} (n : ℕ) (d : ℕ → ℕ)
    (hd : ∀ s < n, d s < B s) :
    mixedRadix B n d < placeWeight B n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mixedRadix_succ, placeWeight_succ]
    have hlt1 : mixedRadix B n d < placeWeight B n :=
      ih (fun s hs => hd s (Nat.lt_succ_of_lt hs))
    have hlt2 : d n + 1 ≤ B n := hd n (Nat.lt_succ_self n)
    nlinarith

/-- Euclidean division step: if `r₁ < W` and `r₂ < W`, then `r₁ + q₁ * W = r₂ + q₂ * W`
implies `q₁ = q₂` and `r₁ = r₂`. -/
lemma div_mod_unique_step {W r₁ r₂ q₁ q₂ : ℕ} (hr₁ : r₁ < W) (hr₂ : r₂ < W)
    (heq : r₁ + q₁ * W = r₂ + q₂ * W) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q₁ + 1 ≤ q₂ := hlt
      nlinarith
    · have : q₂ + 1 ≤ q₁ := hgt
      nlinarith
  subst hq
  omega

/-- Uniqueness of mixed-radix representation: if `f s < B s` and `g s < B s` for all `s < n`,
then `mixedRadix B n f = mixedRadix B n g` iff `f s = g s` for all `s < n`. -/
theorem mixedRadix_inj {B : ℕ → ℕ} (n : ℕ) {f g : ℕ → ℕ}
    (hf : ∀ s < n, f s < B s) (hg : ∀ s < n, g s < B s) :
    mixedRadix B n f = mixedRadix B n g ↔ ∀ s < n, f s = g s := by
  refine ⟨?_, mixedRadix_eq_of_DigitsEq B n⟩
  induction n with
  | zero =>
    intro _ s hs
    exact False.elim (Nat.not_lt_zero s hs)
  | succ n ih =>
    rw [mixedRadix_succ, mixedRadix_succ]
    intro heq
    have hlt_f : mixedRadix B n f < placeWeight B n :=
      mixedRadix_lt_placeWeight n f (fun s hs => hf s (Nat.lt_succ_of_lt hs))
    have hlt_g : mixedRadix B n g < placeWeight B n :=
      mixedRadix_lt_placeWeight n g (fun s hs => hg s (Nat.lt_succ_of_lt hs))
    obtain ⟨hq, hr⟩ := div_mod_unique_step hlt_f hlt_g heq
    have hrec := ih (fun s hs => hf s (Nat.lt_succ_of_lt hs))
                    (fun s hs => hg s (Nat.lt_succ_of_lt hs)) hr
    intro s hs
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hslt
    · exact hq
    · exact hrec s hslt

/-- No-carry addition theorem for variable-base mixed-radix encodings:
if `d₁ s + d₂ s < B s` and `d₃ s + d₄ s < B s` for all `s < n`, then
`mixedRadix B n d₁ + mixedRadix B n d₂ = mixedRadix B n d₃ + mixedRadix B n d₄`
if and only if `d₁ s + d₂ s = d₃ s + d₄ s` for all `s < n`. -/
theorem mixedRadix_add_eq_iff {B : ℕ → ℕ} (n : ℕ)
    {d₁ d₂ d₃ d₄ : ℕ → ℕ}
    (h12 : ∀ s < n, d₁ s + d₂ s < B s)
    (h34 : ∀ s < n, d₃ s + d₄ s < B s) :
    mixedRadix B n d₁ + mixedRadix B n d₂ = mixedRadix B n d₃ + mixedRadix B n d₄ ↔
      ∀ s < n, d₁ s + d₂ s = d₃ s + d₄ s := by
  rw [mixedRadix_add, mixedRadix_add]
  exact mixedRadix_inj n h12 h34


/-- Extract the `s`-th mixed-radix digit `(W / placeWeight B s) % B s` of an integer `W`. -/
def extractDigit (B : ℕ → ℕ) (W : ℕ) (s : ℕ) : ℕ :=
  (W / placeWeight B s) % B s

lemma extractDigit_lt {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) (W s : ℕ) :
    extractDigit B W s < B s :=
  Nat.mod_lt _ (hB s)

/-- For any `W` and `n`, evaluating the first `n` extracted digits gives `W % placeWeight B n`. -/
lemma mixedRadix_extractDigit_eq_mod {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) (W n : ℕ) :
    mixedRadix B n (extractDigit B W) = W % placeWeight B n := by
  induction n with
  | zero =>
    simp [placeWeight_zero]
    omega
  | succ n ih =>
    rw [mixedRadix_succ, ih, placeWeight_succ, extractDigit]
    have hW := Nat.div_add_mod W (placeWeight B n)
    have hQ := Nat.div_add_mod (W / placeWeight B n) (B n)
    have hrem1 : W % placeWeight B n < placeWeight B n :=
      Nat.mod_lt W (placeWeight_pos hB n)
    have hrem2 : (W / placeWeight B n) % B n < B n :=
      Nat.mod_lt _ (hB n)
    have hlt : W % placeWeight B n +
        ((W / placeWeight B n) % B n) * placeWeight B n < placeWeight B n * B n := by
      have : ((W / placeWeight B n) % B n) + 1 ≤ B n := hrem2
      nlinarith
    have heq : W = (W % placeWeight B n + ((W / placeWeight B n) % B n) * placeWeight B n) +
        (placeWeight B n * B n) * ((W / placeWeight B n) / B n) := by
      nlinarith
    have hmod := Nat.add_mul_mod_self_left
      (W % placeWeight B n + ((W / placeWeight B n) % B n) * placeWeight B n)
      (placeWeight B n * B n) ((W / placeWeight B n) / B n)
    rw [← heq] at hmod
    rw [hmod, Nat.mod_eq_of_lt hlt]

/-- If `W < placeWeight B n`, then `mixedRadix B n (extractDigit B W) = W`. -/
theorem mixedRadix_extractDigit {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) {W n : ℕ}
    (hW : W < placeWeight B n) :
    mixedRadix B n (extractDigit B W) = W := by
  rw [mixedRadix_extractDigit_eq_mod hB W n, Nat.mod_eq_of_lt hW]

/-- Two-layer mixed-radix sum recovery: if `W₁, W₂, W₃, W₄ < placeWeight B n` and their
extracted digits have the same pairwise sums at every `s < n`, then `W₁ + W₂ = W₃ + W₄`. -/
theorem extractDigit_sum_eq {B : ℕ → ℕ} (hB : ∀ s, 0 < B s) {n W₁ W₂ W₃ W₄ : ℕ}
    (hW₁ : W₁ < placeWeight B n) (hW₂ : W₂ < placeWeight B n)
    (hW₃ : W₃ < placeWeight B n) (hW₄ : W₄ < placeWeight B n)
    (hsum : ∀ s < n, extractDigit B W₁ s + extractDigit B W₂ s =
                     extractDigit B W₃ s + extractDigit B W₄ s) :
    W₁ + W₂ = W₃ + W₄ := by
  rw [← mixedRadix_extractDigit hB hW₁, ← mixedRadix_extractDigit hB hW₂,
      ← mixedRadix_extractDigit hB hW₃, ← mixedRadix_extractDigit hB hW₄,
      mixedRadix_add, mixedRadix_add]
  exact mixedRadix_eq_of_DigitsEq B n hsum

end Erdos39
