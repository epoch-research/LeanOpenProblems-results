import FormalConjecturesUtil
import Mathlib

/-! A verified elementary partial result for Erdős Problem 773.
This proves a square-root lower bound, not the conjectured exponent. -/

namespace Erdos773Research

set_option maxHeartbeats 2000000

/-- Positive base `K` and offsets of width at most `M`: squaring gives a Sidon set. -/
theorem square_sidon_offsets (K M : ℤ) (hK : M ^ 2 < K)
    (a b c d : ℤ)
    (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M)
    (hc : 0 ≤ c ∧ c ≤ M) (hd : 0 ≤ d ∧ d ≤ M)
    (heq : (K + a) ^ 2 + (K + b) ^ 2 = (K + c) ^ 2 + (K + d) ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have sqb (x : ℤ) (hx : 0 ≤ x ∧ x ≤ M) : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ M ^ 2 := by
    refine ⟨sq_nonneg x, ?_⟩
    have hp := mul_nonneg (show 0 ≤ M - x by omega) (show 0 ≤ M + x by omega)
    nlinarith
  have ha2 := sqb a ha
  have hb2 := sqb b hb
  have hc2 := sqb c hc
  have hd2 := sqb d hd
  have hK0 : 0 ≤ K := by nlinarith [sq_nonneg M]
  have hsum : a + b = c + d := by
    by_contra hne
    have hcases : 1 ≤ a + b - c - d ∨ 1 ≤ c + d - a - b := by omega
    rcases hcases with hgt | hlt
    · have hp := mul_nonneg hK0 (show 0 ≤ a + b - c - d - 1 by omega)
      nlinarith
    · have hp := mul_nonneg hK0 (show 0 ≤ c + d - a - b - 1 by omega)
      nlinarith
  have hsumsq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by nlinarith [heq]
  have hprod : a * b = c * d := by nlinarith [hsum, hsumsq]
  have hmulsum := congrArg (fun z : ℤ => a * z) hsum
  have hmul : (a - c) * (a - d) = 0 := by nlinarith [hmulsum]
  rcases mul_eq_zero.mp hmul with h | h
  · have hac : a = c := by omega
    exact Or.inl ⟨hac, by omega⟩
  · have had : a = d := by omega
    exact Or.inr ⟨had, by omega⟩

/-- Squares of the roots in a sufficiently short interval are Sidon. -/
theorem square_image_sidon (K M : ℕ) (hK : M ^ 2 < K) :
    IsSidon ((Finset.image (fun i : ℕ => (K + i) ^ 2) (Finset.range (M + 1)) :
      Finset ℕ) : Set ℕ) := by
  classical
  intro a ha b hb c hc d hd heq
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at ha hb hc hd
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨d, hd, rfl⟩ := hd
  have ha' : 0 ≤ (a : ℤ) ∧ (a : ℤ) ≤ M := by
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (show a ≤ M by omega)
  have hb' : 0 ≤ (b : ℤ) ∧ (b : ℤ) ≤ M := by
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (show b ≤ M by omega)
  have hc' : 0 ≤ (c : ℤ) ∧ (c : ℤ) ≤ M := by
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (show c ≤ M by omega)
  have hd' : 0 ≤ (d : ℤ) ∧ (d : ℤ) ≤ M := by
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (show d ≤ M by omega)
  have hK' : (M : ℤ) ^ 2 < (K : ℤ) := by exact_mod_cast hK
  have heq' : ((K : ℤ) + a) ^ 2 + ((K : ℤ) + c) ^ 2 =
      ((K : ℤ) + b) ^ 2 + ((K : ℤ) + d) ^ 2 := by exact_mod_cast heq
  rcases square_sidon_offsets K M hK' a c b d ha' hc' hb' hd' heq' with
    ⟨hab, hcd⟩ | ⟨had, hcb⟩
  · have hab' : a = b := by exact_mod_cast hab
    have hcd' : c = d := by exact_mod_cast hcd
    exact Or.inl ⟨by rw [hab'], by rw [hcd']⟩
  · have had' : a = d := by exact_mod_cast had
    have hcb' : c = b := by exact_mod_cast hcb
    exact Or.inr ⟨by rw [had'], by rw [hcb']⟩

theorem square_image_card (K M : ℕ) :
    (Finset.image (fun i : ℕ => (K + i) ^ 2) (Finset.range (M + 1))).card = M + 1 := by
  rw [Finset.card_image_of_injective _]
  · exact Finset.card_range _
  · intro x y heq
    have h : K + x = K + y := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) heq
    omega

/-- Completely formal elementary lower bound, valid including `N = 0`. -/
theorem max_sidon_squares_at_least_sqrt (N : ℕ) :
    Nat.sqrt N ≤ Finset.maxSidonSubsetCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
  classical
  by_cases hN : N = 0
  · simp [hN]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let m := Nat.sqrt N
  let M := m - 1
  let K := N - M
  have hmpos : 0 < m := Nat.sqrt_pos.mpr hNpos
  have hMp : M + 1 = m := by dsimp [M]; omega
  have hmle : m ≤ N := Nat.sqrt_le_self N
  have hMle : M ≤ N := by dsimp [M]; omega
  have hKM : K + M = N := by dsimp [K]; omega
  have hN2 : m ^ 2 ≤ N := Nat.sqrt_le' N
  have hK : M ^ 2 < K := by nlinarith
  let A : Finset ℕ := Finset.image (fun i : ℕ => (K + i) ^ 2) (Finset.range (M + 1))
  have hs : IsSidon (A : Set ℕ) := square_image_sidon K M hK
  have hsub : A ⊆ Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hiM : i ≤ M := by simpa [Finset.mem_range] using hi
    apply Finset.mem_image.mpr
    refine ⟨K + i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · have hKpos : 0 < K := by nlinarith
      omega
    · omega
  have hcard : A.card = m := by
    rw [show A = Finset.image (fun i : ℕ => (K + i) ^ 2) (Finset.range (M + 1)) by rfl]
    rw [square_image_card, hMp]
  have hsup : A.card ≤ Finset.maxSidonSubsetCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hs⟩
  simpa [hcard, m] using hsup

/-- Nontrivial Sidon collisions have either three or four distinct values. -/
theorem isSidon_iff_no_three_four (S : Set ℕ) : IsSidon S ↔
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → a ≠ c → b ≠ c → a + a ≠ b + c) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        a + b ≠ c + d) := by
  constructor
  · intro h
    constructor
    · intro a ha b hb c hc hab hac hbc eqn
      rcases h a ha b hb a ha c hc eqn with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact hac h1
    · intro a ha b hb c hc d hd hab hac had hbc hbd hcd eqn
      rcases h a ha c hc b hb d hd eqn with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac h1
      · exact had h1
  · rintro ⟨h3, h4⟩ a ha b hb c hc d hd eqn
    by_cases hab : a = b
    · left; constructor <;> omega
    by_cases had : a = d
    · right; constructor <;> omega
    have hcb : c ≠ b := by intro h; exact had (by omega)
    have hcd : c ≠ d := by intro h; exact hab (by omega)
    by_cases hac : a = c
    · by_cases hbd : b = d
      · exfalso; apply hab; omega
      · exfalso
        apply h3 a ha b hb d hd hab had hbd
        omega
    · by_cases hbd : b = d
      · exfalso
        apply h3 b hb a ha c hc (Ne.symm hab) (Ne.symm hcb) hac
        omega
      · exfalso
        apply h4 a ha c hc b hb d hd hac hab had hcb hcd hbd
        omega


end Erdos773Research
