import Submission.Reduction
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Preorder.Finite

/-! A prime-divisor reformulation and its consequence for non-Wieferich primes. -/

open Nat

namespace Erdos364

/-- A prime dividing `n` to exponent exactly one. -/
def SimplePrime (p n : ℕ) : Prop := p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n

lemma not_powerful_iff {n : ℕ} : ¬ Powerful n ↔ ∃ p, SimplePrime p n := by
  simp only [powerful_iff_prime, SimplePrime, not_forall, exists_prop]

lemma neighbors_iff {n : ℕ} (he : 2 ∣ n + 1) :
    Powerful ((n + 1) ^ 2 - 1) ↔ Powerful n ∧ Powerful (n + 2) := by
  have eq : (n + 1) ^ 2 - 1 = n * (n + 2) := by apply Nat.sub_eq_of_eq_add; ring
  rw [eq, powerful_mul_iff]
  rw [coprime_self_add_right, coprime_two_right]
  exact ⟨n / 2, by omega⟩

/-- The original nonexistence assertion is an assertion about a prime at
    exponent one in a single difference of squares. -/
theorem no_triple_iff_simplePrime :
    (¬ ∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) ↔
      ∀ m : ℕ, 0 < m → 2 ∣ m → Powerful m → ∃ p, SimplePrime p (m ^ 2 - 1) := by
  constructor
  · intro h m hm he hpow
    cases m with
    | zero => exact False.elim (Nat.lt_irrefl 0 hm)
    | succ n =>
      apply not_powerful_iff.mp
      intro hp
      obtain ⟨hl, hr⟩ := (neighbors_iff he).mp hp
      exact h ⟨n, hl, hpow, hr⟩
  · rintro h ⟨n, hl, hpow, hr⟩
    have he : 2 ∣ n + 1 := (by decide : 2 ∣ 4).trans (middle_four_dvd hl hpow hr)
    exact not_powerful_iff.mpr (h _ (Nat.succ_pos n) he hpow) ((neighbors_iff he).mpr ⟨hl, hr⟩)

/-- Once `p ∣ b - 1`, raising `b` to a power coprime to `p` does not
    change whether `p` occurs at least twice. -/
lemma lifting_square {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (h : p ∣ b - 1) (k : ℕ) :
    p ^ 2 ∣ b ^ k - 1 ↔ p ^ 2 ∣ b - 1 ∨ p ∣ k := by
  have hb1 : 1 ≤ b := hb
  have hmod : 1 ≡ b [MOD p] := (Nat.modEq_iff_dvd' hb1).mpr h
  have hsum : (∑ i ∈ Finset.range k, b ^ i) ≡ k [MOD p] := by
    simpa using (Nat.ModEq.sum (s := Finset.range k) (f := fun i ↦ b ^ i)
      (g := fun i ↦ 1 ^ i) fun i _ ↦ hmod.symm.pow i)
  have eq : b ^ k - 1 = (b - 1) * ∑ i ∈ Finset.range k, b ^ i := by
    apply Nat.sub_eq_of_eq_add
    rw [mul_comm]
    simpa only [Nat.sub_add_cancel hb1] using (geom_sum_mul_add (b - 1) k).symm
  obtain ⟨c, hc⟩ := h
  rw [eq, hc, sq, mul_assoc, Nat.mul_dvd_mul_iff_left hp.pos, hp.dvd_mul,
    Nat.mul_dvd_mul_iff_left hp.pos, hsum.dvd_iff (dvd_refl p)]

/-- A prime that is non-Wieferich to base `a`. -/
def NonWieferich (a p : ℕ) : Prop := p.Prime ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1

/-- The exponent-one witnesses after powering the base are exactly the
    non-Wieferich primes dividing `a ^ k - 1` that do not divide `k`. -/
lemma simplePrime_pow_iff {a k p : ℕ} (ha : 0 < a) (hk : 0 < k) :
    SimplePrime p (a ^ k - 1) ↔ NonWieferich a p ∧ p ∣ a ^ k - 1 ∧ ¬ p ∣ k := by
  have iff_aux (hp : p.Prime) (hd : p ∣ a ^ k - 1) :
      ¬ p ∣ a ∧ (p ^ 2 ∣ a ^ k - 1 ↔ p ^ 2 ∣ a ^ (p - 1) - 1 ∨ p ∣ k) := by
    have ha' : ¬ p ∣ a := by
      intro h
      have hmod := (Nat.modEq_iff_dvd' (Nat.one_le_pow k a ha)).mpr hd
      exact hp.not_dvd_one ((hmod.dvd_iff (dvd_refl p)).mpr (h.trans (dvd_pow_self a hk.ne')))
    have hfer : p ∣ a ^ (p - 1) - 1 := Nat.dvd_of_mod_eq_zero
      (Nat.pow_card_sub_one_sub_one_mod_card hp (hp.coprime_iff_not_dvd.mpr ha').symm)
    have hk' : ¬ p ∣ p - 1 := by
      intro h
      have := hp.two_le
      have := Nat.eq_zero_of_dvd_of_lt h (by omega : p - 1 < p)
      omega
    refine ⟨ha', ?_⟩
    rw [← or_iff_left hk' (a := p ^ 2 ∣ a ^ k - 1),
      ← lifting_square hp (Nat.pow_pos ha) hd,
      ← lifting_square hp (Nat.pow_pos ha) hfer, ← pow_mul, ← pow_mul, mul_comm k]
  constructor
  · rintro ⟨hp, hd, hn⟩
    obtain ⟨hp', he⟩ := iff_aux hp hd
    obtain ⟨h₁, h₂⟩ := not_or.mp (mt he.mpr hn)
    exact ⟨⟨hp, hp', h₁⟩, hd, h₂⟩
  · rintro ⟨⟨hp, _, hn⟩, hd, hk'⟩
    exact ⟨hp, hd, mt (iff_aux hp hd).2.mp (not_or.mpr ⟨hn, hk'⟩)⟩

/-- In particular, nonexistence of powerful triples would supply arbitrarily
    large non-Wieferich primes for each positive even base. -/
theorem infinite_nonWieferich_of_no_triple
    (h : ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2))
    {a : ℕ} (ha : 0 < a) (he : 2 ∣ a) : {p | NonWieferich a p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let k := 2 * n.factorial
  have hfac : 0 < n.factorial := factorial_pos _
  have hk : 2 ≤ k := by unfold k; omega
  have hpow : Powerful (a ^ k) := by
    rw [powerful_iff_prime]
    intro p hp hd
    exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2).trans (pow_dvd_pow a hk)
  have he' : 2 ∣ a ^ k := he.trans (dvd_pow_self _ (by omega))
  obtain ⟨p, hp⟩ := no_triple_iff_simplePrime.mp h _ (Nat.pow_pos ha) he' hpow
  rw [← pow_mul] at hp
  obtain ⟨hnw, _, hn⟩ := (simplePrime_pow_iff ha (by omega : 0 < k * 2)).mp hp
  refine ⟨p, hnw, lt_of_not_ge fun hle ↦ hn ?_⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_factorial hnw.1.pos hle) 2) 2

end Erdos364
