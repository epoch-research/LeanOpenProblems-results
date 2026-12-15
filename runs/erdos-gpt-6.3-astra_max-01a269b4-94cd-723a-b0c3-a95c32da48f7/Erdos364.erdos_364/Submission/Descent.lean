import Submission.Prime
import Mathlib.Data.Nat.Squarefree

/-! Restrictions on the exponent of a smallest possible center. -/

open Nat

namespace Erdos364

/-- An even positive powerful integer with powerful neighbors. -/
def Center (m : ℕ) : Prop := 0 < m ∧ 2 ∣ m ∧ Powerful m ∧ Powerful (m ^ 2 - 1)

def LeastCenter (m : ℕ) : Prop := Center m ∧ ∀ n, Center n → m ≤ n

theorem exists_triple_iff_leastCenter :
    (∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) ↔
      ∃ m, LeastCenter m := by
  classical
  constructor
  · rintro ⟨n, hl, hm, hr⟩
    have he : 2 ∣ n + 1 := (by decide : 2 ∣ 4).trans (middle_four_dvd hl hm hr)
    have h : ∃ m, Center m :=
      ⟨n + 1, Nat.succ_pos _, he, hm, (neighbors_iff he).mpr ⟨hl,hr⟩⟩
    exact ⟨Nat.find h, Nat.find_spec h, fun _ ↦ Nat.find_min' h⟩
  · rintro ⟨m, ⟨hm, he, hp, ha⟩, _⟩
    cases m with
    | zero => exact False.elim (Nat.lt_irrefl 0 hm)
    | succ n =>
      obtain ⟨hl, hr⟩ := (neighbors_iff he).mp ha
      exact ⟨n, hl, hp, hr⟩

lemma powerful_pow {a k : ℕ} (hk : 2 ≤ k) : Powerful (a ^ k) := by
  refine powerful_iff_prime.mpr fun p hp hd ↦ ?_
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2).trans (pow_dvd_pow a hk)

lemma Center.base {a k : ℕ} (h : Center (a ^ k)) : 1 < a ∧ 2 ∣ a ∧ 0 < k := by
  have he := prime_two.dvd_of_dvd_pow h.2.1
  have hk : 0 < k := by
    by_contra! hn
    have h1 := h.2.1
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at h1
    exact prime_two.not_dvd_one h1
  refine ⟨?_, he, hk⟩
  have ha : 0 < a := by
    by_contra! hn
    have h1 := h.1
    rw [Nat.eq_zero_of_le_zero hn, zero_pow hk.ne'] at h1
    exact Nat.lt_irrefl _ h1
  omega

/-- Each exponent-one prime of the lower power must divide the multiplier
    in the exponent. No minimality assumption is needed here. -/
lemma Center.dvd_multiplier {b k p : ℕ} (h : Center (b ^ k))
    (hp : SimplePrime p (b ^ 2 - 1)) : p ∣ k := by
  have hb := Nat.lt_trans Nat.zero_lt_one h.base.1
  have hs : b ^ 2 - 1 ∣ (b ^ k) ^ 2 - 1 := by
    rw [← pow_mul, Nat.mul_comm k, pow_mul]
    have he : 1 ≡ b ^ 2 [MOD b ^ 2 - 1] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hb)).mpr (dvd_refl _)
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Nat.pow_pos hb))).mp
      (by simpa using he.pow k)
  have hp2 := powerful_iff_prime.mp h.2.2.2 _ hp.1 (hp.2.1.trans hs)
  rw [← pow_mul, Nat.mul_comm k, pow_mul,
    lifting_square hp.1 (Nat.pow_pos hb) hp.2.1] at hp2
  exact hp2.resolve_left hp.2.2

/-- Removing a prime from the exponent of a least center leaves exactly
    one simple prime in the neighbors, if the smaller power is powerful. -/
theorem LeastCenter.remove_prime {a j p : ℕ} (h : LeastCenter (a ^ (j * p)))
    (hp : p.Prime) (hl : Powerful (a ^ j)) :
    (∀ q, SimplePrime q ((a ^ j) ^ 2 - 1) ↔ q = p) ∧
      NonWieferich a p ∧ ¬ p ∣ j * 2 := by
  obtain ⟨ha, he, hk⟩ := h.1.base
  have hj : 0 < j := Nat.pos_of_dvd_of_pos (dvd_mul_right j p) hk
  have smaller : a ^ j < a ^ (j * p) := by
    apply Nat.pow_lt_pow_right ha
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hj
  have ha0 : 0 < a := Nat.lt_trans Nat.zero_lt_one ha
  have notpow : ¬ Powerful ((a ^ j) ^ 2 - 1) := by
    intro hu
    exact smaller.not_ge (h.2 _ ⟨Nat.pow_pos ha0, he.trans (dvd_pow_self _ hj.ne'), hl, hu⟩)
  have hq {q : ℕ} (hq : SimplePrime q ((a ^ j) ^ 2 - 1)) : q = p := by
    have hc := h.1
    rw [pow_mul] at hc
    exact (prime_dvd_prime_iff_eq hq.1 hp).mp (hc.dvd_multiplier hq)
  obtain ⟨q, hq'⟩ := not_powerful_iff.mp notpow
  have hs : SimplePrime p ((a ^ j) ^ 2 - 1) := hq hq' ▸ hq'
  refine ⟨fun q ↦ ⟨hq, fun hqp ↦ hqp.symm ▸ hs⟩, ?_⟩
  rw [← pow_mul, simplePrime_pow_iff ha0 (Nat.mul_pos hj (by decide : 0 < 2))] at hs
  exact ⟨hs.1, hs.2.2⟩

/-- No square of a prime can divide any exponent of the least center. -/
theorem LeastCenter.squarefree_exponent {a k : ℕ} (h : LeastCenter (a ^ k)) :
    Squarefree k := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  rintro p hp ⟨j, hj⟩
  rw [hj, mul_comm (p * p) j, ← mul_assoc] at h
  have hjp : 0 < j * p := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) h.1.base.2.2
  have h2 : 2 ≤ j * p := hp.two_le.trans (Nat.le_of_dvd hjp (dvd_mul_left _ _))
  exact (h.remove_prime hp (powerful_pow h2)).2.2
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

/-- The only possible even exponent is two, over a non-powerful base. -/
theorem LeastCenter.even_exponent {a k : ℕ} (h : LeastCenter (a ^ k)) (he : 2 ∣ k) :
    k = 2 ∧ ¬ Powerful a := by
  obtain ⟨j, rfl⟩ := he
  rw [mul_comm 2] at h
  have hj : 0 < j := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) h.1.base.2.2
  have hn : ¬ Powerful (a ^ j) := fun hl ↦
    (h.remove_prime prime_two hl).2.2 (dvd_mul_left _ _)
  have hlt : j < 2 := lt_of_not_ge fun h2 ↦ hn (powerful_pow h2)
  have hj1 : j = 1 := by omega
  simpa [hj1] using hn

/-- A newly appearing exponent-one prime is linked to a prime dividing the
    exponent multiplier. In particular the new prime is strictly larger. -/
theorem predecessor_of_new_prime {a n k p : ℕ} (ha : 0 < a) (hn : 0 < n) (hk : 0 < k)
    (hp : SimplePrime p (a ^ (n * k) - 1)) (ho : ¬ SimplePrime p (a ^ n - 1)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q ∣ p - 1 ∧ q < p := by
  obtain ⟨hnw, hd, hnp⟩ := (simplePrime_pow_iff ha (Nat.mul_pos hn hk)).mp hp
  have hnd : ¬ p ∣ a ^ n - 1 := fun h ↦ ho ((simplePrime_pow_iff ha hn).mpr
    ⟨hnw, h, fun hpn ↦ hnp (dvd_mul_of_dvd_left hpn _)⟩)
  have hnc : ¬ k.Coprime (p - 1) := by
    intro hc
    have hpow := (hp.1.coprime_iff_not_dvd.mpr hnw.2.1).pow_right n
    have hf : p ∣ (a ^ n) ^ (p - 1) - 1 := Nat.dvd_of_mod_eq_zero
      (Nat.pow_card_sub_one_sub_one_mod_card hp.1 hpow.symm)
    rw [pow_mul] at hd
    have h := Nat.dvd_gcd hd hf
    rw [Nat.pow_sub_one_gcd_pow_sub_one, hc.gcd_eq_one, pow_one] at h
    exact hnd h
  obtain ⟨q, hq, hqk, hqp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hp2 := hp.1.two_le
  exact ⟨q, hq, hqk, hqp, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hqp) (by omega)⟩

end Erdos364
