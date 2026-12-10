import FormalConjecturesUtil

/-! # Signed local residues for the reduced sums and differences -/

namespace E126

def rsum (a b : ℕ) : ℕ := (a + b) / a.gcd b

def rdif (a b : ℕ) : ℕ := ((a - b) + (b - a)) / a.gcd b

def key (p j a : ℕ) : ℕ × ZMod (p ^ (j + 1)) :=
  (padicValNat p a, ↑(a.divMaxPow p))

def flip {p j : ℕ} (u : ℕ × ZMod (p ^ (j + 1))) : ℕ × ZMod (p ^ (j + 1)) :=
  (u.1, -u.2)

theorem flip_involutive {p j : ℕ} : Function.Involutive (flip (p := p) (j := j)) := by
  rintro ⟨u,v⟩
  simp [flip]

private theorem level_iff_dvd {p j a b x : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hd : a.gcd b ∣ x) :
    j < (x / a.gcd b).factorization p ↔
      p ^ (min (padicValNat p a) (padicValNat p b) + (j+1)) ∣ x := by
  rw [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.factorization_gcd ha.ne' hb.ne',
    Finsupp.inf_apply, Nat.factorization_def a hp, Nat.factorization_def b hp,
    Nat.factorization_def x hp, Nat.pow_dvd_iff_le_padicValNat hp.ne_one hx.ne']
  change j < _ - min _ _ ↔ _
  omega

private theorem eq_val_if_high {p j a b x : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (rel : ∀ m : ℕ, m ∣ x → (m ∣ a ↔ m ∣ b))
    (h : p ^ (min (padicValNat p a) (padicValNat p b) + (j+1)) ∣ x) :
    padicValNat p a = padicValNat p b := by
  set m := min (padicValNat p a) (padicValNat p b)
  have h₁ : p ^ (m + 1) ∣ x := (pow_dvd_pow p (show m + 1 ≤ m + (j+1) by omega)).trans h
  have h₂ := rel _ h₁
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one ha.ne',
    Nat.pow_dvd_iff_le_padicValNat hp.ne_one hb.ne'] at h₂
  dsimp [m] at h₂
  omega

theorem key_neg_iff {p j a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    key p j a = flip (p := p) (j := j) (key p j b) ↔ j < (rsum a b).factorization p := by
  have hd := dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  simp only [key, flip, Prod.mk.injEq, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
    ZMod.natCast_eq_zero_iff, rsum]
  rw [level_iff_dvd hp ha hb (by omega) hd]
  by_cases h : padicValNat p a = padicValNat p b
  · rw [← h, min_self, and_iff_right rfl, pow_add p (padicValNat p a) (j + 1)]
    have h₁ := Nat.pow_padicValNat_mul_divMaxPow p a
    have h₂ := Nat.pow_padicValNat_mul_divMaxPow p b
    rw [← h] at h₂
    have hs : a + b = p ^ padicValNat p a * (a.divMaxPow p + b.divMaxPow p) := by
      rw [Nat.mul_add, h₁, h₂]
    rw [hs, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
  · simp only [h, false_and, false_iff]
    intro hpow
    apply h
    apply eq_val_if_high hp ha hb (x := a+b) (j := j) _ hpow
    intro m hm
    exact ⟨fun hma => (Nat.dvd_add_iff_right hma).2 hm, fun hmb => (Nat.dvd_add_iff_left hmb).2 hm⟩

private theorem key_eq_iff_lt {p j a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a < b) :
    key p j a = key p j b ↔ j < (rdif a b).factorization p := by
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  simp only [key, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff, rdif, Nat.sub_eq_zero_of_le hab.le,
    zero_add]
  rw [level_iff_dvd hp ha hb (by omega) hd]
  by_cases h : padicValNat p a = padicValNat p b
  · rw [← h, min_self, and_iff_right rfl, pow_add p (padicValNat p a) (j + 1)]
    have h₁ := Nat.pow_padicValNat_mul_divMaxPow p a
    have h₂ := Nat.pow_padicValNat_mul_divMaxPow p b
    rw [← h] at h₂
    have hpow : 0 < p ^ padicValNat p a := pow_pos hp.pos _
    have hl : a.divMaxPow p ≤ b.divMaxPow p := Nat.le_of_mul_le_mul_left (by rw [h₁, h₂]; exact hab.le) hpow
    have hs : b - a = p ^ padicValNat p a * (b.divMaxPow p - a.divMaxPow p) := by
      rw [Nat.mul_sub_left_distrib, h₁, h₂]
    rw [Nat.modEq_iff_dvd' hl, hs, Nat.mul_dvd_mul_iff_left hpow]
  · simp only [h, false_and, false_iff]
    intro hpow
    apply h
    apply eq_val_if_high hp ha hb (x := b-a) (j := j) _ hpow
    intro m hm
    have hsub := Nat.dvd_add_iff_right (m := b-a) (n := a) hm
    rwa [Nat.sub_add_cancel hab.le] at hsub

theorem key_eq_iff {p j a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    key p j a = key p j b ↔ j < (rdif a b).factorization p := by
  rcases hab.lt_or_gt with h | h
  · exact key_eq_iff_lt hp ha hb h
  · have hsymm : rdif a b = rdif b a := by simp only [rdif, Nat.gcd_comm a b, Nat.add_comm (a-b)]
    rw [eq_comm, hsymm]
    exact key_eq_iff_lt hp hb ha h

theorem key_neg_self {p j a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : key p j a = flip (p := p) (j := j) (key p j a)) : p = 2 ∧ j = 0 := by
  have h' := (key_neg_iff hp ha ha).1 h
  have h₂ : rsum a a = 2 := by simp [rsum, ← two_mul, Nat.mul_div_cancel _ ha]
  rw [h₂] at h'
  have hp₂ := Nat.prime_two.eq_of_factorization_pos (q := p) (by omega)
  subst p
  rw [Nat.prime_two.factorization_self] at h'
  exact ⟨rfl, by omega⟩

end E126
