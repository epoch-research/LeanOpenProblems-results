import Mathlib

/-!
# Erdős 126: basic facts about the reduced sum `Nf` and reduced difference `Df`.
-/

namespace Erdos126Aux

/-- reduced sum `(a + b) / gcd a b`. -/
def Nf (a b : ℕ) : ℕ := a / Nat.gcd a b + b / Nat.gcd a b

/-- reduced difference `|a - b| / gcd a b`. -/
def Df (a b : ℕ) : ℕ :=
  (a / Nat.gcd a b - b / Nat.gcd a b) + (b / Nat.gcd a b - a / Nat.gcd a b)

lemma Nf_comm (a b : ℕ) : Nf a b = Nf b a := by
  unfold Nf; rw [Nat.gcd_comm b a, add_comm]

lemma Df_comm (a b : ℕ) : Df a b = Df b a := by
  unfold Df; rw [Nat.gcd_comm b a, add_comm]

lemma spec (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ g x y, 0 < g ∧ 0 < x ∧ 0 < y ∧ Nat.Coprime x y ∧ a = x * g ∧ b = y * g ∧
      Nf a b = x + y ∧ Df a b = (x - y) + (y - x) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨x, y, hxy, hx, hy⟩ := Nat.exists_coprime a b
  have h1 : a / Nat.gcd a b = x := Nat.div_eq_of_eq_mul_left hg hx
  have h2 : b / Nat.gcd a b = y := Nat.div_eq_of_eq_mul_left hg hy
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, zero_mul] at hx; omega
    · exact h
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · rw [h, zero_mul] at hy; omega
    · exact h
  refine ⟨Nat.gcd a b, x, y, hg, hx0, hy0, hxy, hx, hy, ?_, ?_⟩
  · unfold Nf; rw [h1, h2]
  · unfold Df; rw [h1, h2]

lemma Nf_mul_gcd (a b : ℕ) : Nf a b * Nat.gcd a b = a + b := by
  unfold Nf
  rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
    Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]

lemma Nf_dvd_add (a b : ℕ) : Nf a b ∣ a + b := ⟨Nat.gcd a b, (Nf_mul_gcd a b).symm⟩

lemma ne_of_spec {g x y a b : ℕ} (hx : a = x * g) (hy : b = y * g) (hab : a ≠ b) : x ≠ y := by
  rintro rfl
  exact hab (hx.trans hy.symm)

lemma Nf_ge_three (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : 3 ≤ Nf a b := by
  obtain ⟨g, x, y, hg, hx0, hy0, hxy, hx, hy, hN, hD⟩ := spec a b ha hb
  have := ne_of_spec hx hy hab
  omega

lemma Df_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : 0 < Df a b := by
  obtain ⟨g, x, y, hg, hx0, hy0, hxy, hx, hy, hN, hD⟩ := spec a b ha hb
  have := ne_of_spec hx hy hab
  omega

lemma Df_lt_Nf (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Df a b < Nf a b := by
  obtain ⟨g, x, y, hg, hx0, hy0, hxy, hx, hy, hN, hD⟩ := spec a b ha hb
  omega

lemma Nf_triangle (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nf a b ≤ Nf a c * Nf c b := by
  have h1 := Nf_mul_gcd a b
  have h2 := Nf_mul_gcd a c
  have h3 := Nf_mul_gcd c b
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hg1 : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_left c ha
  have hg2 : 0 < Nat.gcd c b := Nat.gcd_pos_of_pos_left b hc
  have hdvd : Nat.gcd a c * Nat.gcd c b ∣ c * Nat.gcd a b := by
    have e : Nat.gcd (c * a) (c * b) = c * Nat.gcd a b := Nat.gcd_mul_left c a b
    rw [← e]
    apply Nat.dvd_gcd
    · rw [mul_comm c a]
      exact mul_dvd_mul (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left c b)
    · exact mul_dvd_mul (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_right c b)
  have hle : Nat.gcd a c * Nat.gcd c b ≤ c * Nat.gcd a b :=
    Nat.le_of_dvd (by positivity) hdvd
  have hmid : (a + b) * c ≤ (a + c) * (c + b) := by nlinarith
  have key : Nf a b * (Nat.gcd a b * (Nat.gcd a c * Nat.gcd c b)) ≤
      Nf a c * Nf c b * (Nat.gcd a b * (Nat.gcd a c * Nat.gcd c b)) := by
    calc Nf a b * (Nat.gcd a b * (Nat.gcd a c * Nat.gcd c b))
        = (a + b) * (Nat.gcd a c * Nat.gcd c b) := by rw [← mul_assoc, h1]
      _ ≤ (a + b) * (c * Nat.gcd a b) := Nat.mul_le_mul_left _ hle
      _ = ((a + b) * c) * Nat.gcd a b := by ring
      _ ≤ ((a + c) * (c + b)) * Nat.gcd a b := Nat.mul_le_mul_right _ hmid
      _ = Nf a c * Nf c b * (Nat.gcd a b * (Nat.gcd a c * Nat.gcd c b)) := by
          rw [← h2, ← h3]; ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- An odd prime dividing the reduced difference does not divide the reduced sum. -/
lemma not_dvd_Nf_of_dvd_Df (p a b : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) (hb : 0 < b)
    (hD : p ∣ Df a b) : ¬ p ∣ Nf a b := by
  obtain ⟨g, x, y, hg, hx0, hy0, hxy, hx, hy, hN, hD'⟩ := spec a b ha hb
  rw [hN]; rw [hD'] at hD
  intro hN'
  have hodd : ∀ z, p ∣ 2 * z → p ∣ z := by
    intro z hz
    rcases (Nat.Prime.dvd_mul hp).1 hz with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h) hp2
    · exact h
  have hsum := Nat.dvd_add hN' hD
  have hpx : p ∣ x ∧ p ∣ y := by
    rcases le_total x y with hle | hle
    · have e : x + y + ((x - y) + (y - x)) = 2 * y := by omega
      rw [e] at hsum
      have hy' := hodd y hsum
      exact ⟨(Nat.dvd_add_left hy').1 hN', hy'⟩
    · have e : x + y + ((x - y) + (y - x)) = 2 * x := by omega
      rw [e] at hsum
      have hx' := hodd x hsum
      exact ⟨hx', (Nat.dvd_add_right hx').1 hN'⟩
  have h1 : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx.1 hpx.2
  rw [hxy.gcd_eq_one] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

/-- (i): if `q^j ∣ Nf a b` then `a, b` have the same `q`-adic valuation and the `q`-free parts
sum to a multiple of `q^j`. -/
lemma key_of_dvd_Nf {q j a b : ℕ} (hq : q.Prime) (hj : 1 ≤ j) (ha : 0 < a) (hb : 0 < b)
    (h : q ^ j ∣ Nf a b) :
    a.factorization q = b.factorization q ∧
      q ^ j ∣ a / q ^ a.factorization q + b / q ^ b.factorization q := by
  obtain ⟨g, x, y, hg, hx0, hy0, hxy, hx, hy, hN, hD⟩ := spec a b ha hb
  rw [hN] at h
  have hq1 : q ∣ x + y := dvd_trans (dvd_pow_self q (by omega)) h
  have hcop : ∀ z w : ℕ, q ∣ z → q ∣ w → Nat.Coprime z w → False := by
    intro z w hz hw hzw
    have h1 : q ∣ Nat.gcd z w := Nat.dvd_gcd hz hw
    rw [hzw.gcd_eq_one] at h1
    exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
  have hqx : ¬ q ∣ x := fun hd => hcop x y hd ((Nat.dvd_add_right hd).1 hq1) hxy
  have hqy : ¬ q ∣ y := fun hd => hcop x y ((Nat.dvd_add_left hd).1 hq1) hd hxy
  have fx : x.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqx
  have fy : y.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqy
  have fa : a.factorization q = g.factorization q := by
    rw [hx, Nat.factorization_mul hx0.ne' hg.ne', Finsupp.add_apply, fx, zero_add]
  have fb : b.factorization q = g.factorization q := by
    rw [hy, Nat.factorization_mul hy0.ne' hg.ne', Finsupp.add_apply, fy, zero_add]
  refine ⟨by rw [fa, fb], ?_⟩
  have ca : a / q ^ a.factorization q = x * (g / q ^ g.factorization q) := by
    conv_lhs => rw [hx]
    rw [Nat.ordCompl_mul, fx, pow_zero, Nat.div_one]
  have cb : b / q ^ b.factorization q = y * (g / q ^ g.factorization q) := by
    conv_lhs => rw [hy]
    rw [Nat.ordCompl_mul, fy, pow_zero, Nat.div_one]
  rw [ca, cb, ← add_mul]
  exact Dvd.dvd.mul_right h _

/-- (ii): if `a, b` have the same `q`-adic valuation and congruent `q`-free parts mod `q^j`,
then `q^j ∣ Df a b`. -/
lemma dvd_Df_of_key {q j a b : ℕ} (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (hv : a.factorization q = b.factorization q)
    (hmod : a / q ^ a.factorization q ≡ b / q ^ b.factorization q [MOD q ^ j]) :
    q ^ j ∣ Df a b := by
  obtain ⟨g, x, y, hg, hx0, hy0, hxy, hx, hy, hN, hD⟩ := spec a b ha hb
  rw [hD]
  have fa : a.factorization q = x.factorization q + g.factorization q := by
    rw [hx, Nat.factorization_mul hx0.ne' hg.ne', Finsupp.add_apply]
  have fb : b.factorization q = y.factorization q + g.factorization q := by
    rw [hy, Nat.factorization_mul hy0.ne' hg.ne', Finsupp.add_apply]
  have hxyf : x.factorization q = y.factorization q := by omega
  have hqx : ¬ q ∣ x := by
    intro hd
    have h1 : 0 < x.factorization q := hq.factorization_pos_of_dvd hx0.ne' hd
    have h2 : q ∣ y := Nat.dvd_of_factorization_pos (by omega)
    have h3 : q ∣ Nat.gcd x y := Nat.dvd_gcd hd h2
    rw [hxy.gcd_eq_one] at h3
    exact hq.one_lt.ne' (Nat.dvd_one.1 h3)
  have fx : x.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqx
  have fy : y.factorization q = 0 := by omega
  have ca : a / q ^ a.factorization q = x * (g / q ^ g.factorization q) := by
    conv_lhs => rw [hx]
    rw [Nat.ordCompl_mul, fx, pow_zero, Nat.div_one]
  have cb : b / q ^ b.factorization q = y * (g / q ^ g.factorization q) := by
    conv_lhs => rw [hy]
    rw [Nat.ordCompl_mul, fy, pow_zero, Nat.div_one]
  rw [ca, cb] at hmod
  have hcop : Nat.gcd (q ^ j) (g / q ^ g.factorization q) = 1 :=
    Nat.Coprime.pow_left j (Nat.coprime_ordCompl hq hg.ne')
  have hmod' : x ≡ y [MOD q ^ j] := Nat.ModEq.cancel_right_of_coprime hcop hmod
  rcases le_total x y with hle | hle
  · have : x - y = 0 := by omega
    rw [this, zero_add]
    exact (Nat.modEq_iff_dvd' hle).1 hmod'
  · have : y - x = 0 := by omega
    rw [this, add_zero]
    exact (Nat.modEq_iff_dvd' hle).1 hmod'.symm

/-- the key of `a` at prime `q`, level `j`. -/
noncomputable def key (q j a : ℕ) : ℕ × ZMod (q ^ j) :=
  (a.factorization q, ((a / q ^ a.factorization q : ℕ) : ZMod (q ^ j)))

/-- negation on keys. -/
def kneg (q j : ℕ) (k : ℕ × ZMod (q ^ j)) : ℕ × ZMod (q ^ j) := (k.1, -k.2)

lemma kneg_kneg (q j : ℕ) (k : ℕ × ZMod (q ^ j)) : kneg q j (kneg q j k) = k := by
  unfold kneg; simp

lemma key_eq_kneg {q j a b : ℕ} (hq : q.Prime) (hj : 1 ≤ j) (ha : 0 < a) (hb : 0 < b)
    (h : q ^ j ∣ Nf a b) : key q j b = kneg q j (key q j a) := by
  obtain ⟨h1, h2⟩ := key_of_dvd_Nf hq hj ha hb h
  unfold key kneg
  refine Prod.ext h1.symm ?_
  have h3 : ((a / q ^ a.factorization q + b / q ^ b.factorization q : ℕ) : ZMod (q ^ j)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 h2
  push_cast at h3
  exact eq_neg_of_add_eq_zero_right h3

lemma dvd_Df_of_key_eq {q j a b : ℕ} (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (h : key q j a = key q j b) : q ^ j ∣ Df a b := by
  have h1 : a.factorization q = b.factorization q := congrArg Prod.fst h
  have h2 : ((a / q ^ a.factorization q : ℕ) : ZMod (q ^ j)) =
      ((b / q ^ b.factorization q : ℕ) : ZMod (q ^ j)) := congrArg Prod.snd h
  exact dvd_Df_of_key hq ha hb h1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h2)

end Erdos126Aux
