import FormalConjecturesUtil

/-!
# Structural Theory of Powerful Numbers and Erdős Problem 364

This module develops the foundational properties of powerful ($2$-full) numbers,
their canonical decomposition $n = d^3 u^2$ with $d = \operatorname{squarefreePart}(n)$,
coprime multiplicativity, and the Diophantine reductions of Erdős Problem 364.
-/

open Nat

namespace Erdos364

/-- A natural number `n` is powerful iff for every prime `p ∣ n`, `p^2 ∣ n`. -/
theorem powerful_iff_prime_sq_dvd (n : ℕ) :
    Powerful n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n := by
  unfold Powerful Full
  constructor
  · intro h p hp hpn
    by_cases hn : n = 0
    · subst hn; simp
    · exact h p (mem_primeFactors.mpr ⟨hp, hpn, hn⟩)
  · intro h p hp
    rcases mem_primeFactors.mp hp with ⟨hprime, hpn, _⟩
    exact h p hprime hpn

/-- If `n % 4 = 2`, then `n` is not powerful. -/
theorem not_powerful_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) : ¬ Powerful n := by
  exact not_full_of_prime_mod_prime_sq n 1 Nat.prime_two h

/-- If `n`, `n + 1`, `n + 2` are all powerful, then `n % 4 = 3`. -/
theorem mod_four_eq_three_of_consecutive_powerful {n : ℕ}
    (h0 : Powerful n) (h1 : Powerful (n + 1)) (h2 : Powerful (n + 2)) :
    n % 4 = 3 := by
  have hn0 : n % 4 ≠ 2 := fun h ↦ not_powerful_of_mod_four_eq_two h h0
  have hn1 : (n + 1) % 4 ≠ 2 := fun h ↦ not_powerful_of_mod_four_eq_two h h1
  have hn2 : (n + 2) % 4 ≠ 2 := fun h ↦ not_powerful_of_mod_four_eq_two h h2
  omega

/-- If `n`, `n + 1`, `n + 2` are all powerful, then `4 ∣ n + 1`. -/
theorem four_dvd_middle_of_consecutive_powerful {n : ℕ}
    (h0 : Powerful n) (h1 : Powerful (n + 1)) (h2 : Powerful (n + 2)) :
    4 ∣ (n + 1) := by
  have h := mod_four_eq_three_of_consecutive_powerful h0 h1 h2
  omega

/-- If `n`, `n + 1`, `n + 2` are all powerful, then `3 ≤ n`. -/
theorem three_le_of_consecutive_powerful {n : ℕ}
    (h0 : Powerful n) (h1 : Powerful (n + 1)) (h2 : Powerful (n + 2)) :
    3 ≤ n := by
  have h := mod_four_eq_three_of_consecutive_powerful h0 h1 h2
  omega

/-- If `n`, `n + 1`, `n + 2` are all powerful, then `n` and `n + 2` are odd, and `n, n+1, n+2`
are pairwise coprime. -/
theorem coprime_of_consecutive_powerful {n : ℕ}
    (h0 : Powerful n) (h1 : Powerful (n + 1)) (h2 : Powerful (n + 2)) :
    n.Coprime (n + 1) ∧ (n + 1).Coprime (n + 2) ∧ n.Coprime (n + 2) := by
  refine ⟨Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n),
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n + 1)), ?_⟩
  rw [Nat.coprime_self_add_right]
  have h := mod_four_eq_three_of_consecutive_powerful h0 h1 h2
  rw [Nat.Coprime, Nat.gcd_rec, show 2 % n = 2 from Nat.mod_eq_of_lt (by omega)]
  have hodd : n % 2 = 1 := by omega
  rw [Nat.gcd_rec, hodd]
  rfl

/-- The product of two powerful numbers is powerful. -/
theorem powerful_mul {a b : ℕ} (ha : Powerful a) (hb : Powerful b) :
    Powerful (a * b) := by
  rw [powerful_iff_prime_sq_dvd] at ha hb ⊢
  intro p hp hpab
  rcases hp.dvd_mul.mp hpab with hpa | hpb
  · exact dvd_mul_of_dvd_left (ha p hp hpa) b
  · exact dvd_mul_of_dvd_right (hb p hp hpb) a

/-- Any power of a powerful number is powerful. -/
theorem powerful_pow {a : ℕ} (ha : Powerful a) (k : ℕ) : Powerful (a ^ k) := by
  induction k with
  | zero => exact Full.one_right 2
  | succ k ih =>
    rw [pow_succ]
    exact powerful_mul ih ha

/-- Any square is powerful. -/
theorem powerful_sq (a : ℕ) : Powerful (a ^ 2) := by
  rw [powerful_iff_prime_sq_dvd]
  intro p hp hpa2
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpa2) 2

/-- Any cube is powerful. -/
theorem powerful_cube (a : ℕ) : Powerful (a ^ 3) := by
  rw [powerful_iff_prime_sq_dvd]
  intro p hp hpa3
  exact dvd_trans (pow_dvd_pow p (by decide : 2 ≤ 3)) (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpa3) 3)

/-- Any number of the form `d^3 * u^2` is powerful. -/
theorem powerful_of_cube_mul_sq (d u : ℕ) : Powerful (d ^ 3 * u ^ 2) :=
  powerful_mul (powerful_cube d) (powerful_sq u)

/-- For coprime `a` and `b`, `a * b` is powerful iff both `a` and `b` are powerful. -/
theorem powerful_mul_iff_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    Powerful (a * b) ↔ Powerful a ∧ Powerful b := by
  refine ⟨fun hab_pow ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ powerful_mul ha hb⟩
  · rw [powerful_iff_prime_sq_dvd] at hab_pow ⊢
    intro p hp hpa
    have hp2 : p ^ 2 ∣ a * b := hab_pow p hp (dvd_mul_of_dvd_left hpa b)
    exact ((hab.of_dvd_left hpa).pow_left 2).dvd_of_dvd_mul_right hp2
  · rw [powerful_iff_prime_sq_dvd] at hab_pow ⊢
    intro p hp hpb
    have hp2 : p ^ 2 ∣ a * b := hab_pow p hp (dvd_mul_of_dvd_right hpb a)
    exact ((hab.symm.of_dvd_left hpb).pow_left 2).dvd_of_dvd_mul_left hp2

/-- For an even `X ≥ 2`, `X - 1` and `X + 1` are coprime. -/
theorem coprime_sub_one_add_one_of_even {X : ℕ} (hX : 2 ≤ X) (heven : 2 ∣ X) :
    (X - 1).Coprime (X + 1) := by
  have h1 : X + 1 = (X - 1) + 2 := by omega
  rw [h1, Nat.coprime_self_add_right]
  rcases heven with ⟨k, rfl⟩
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  have hmod : (2 * k - 1) % 2 = 1 := by omega
  rw [hmod]
  rfl

/-- Erdős 364 is equivalent to: there is no positive multiple `X` of `4` such that
`X` and `X^2 - 1` are both powerful. -/
theorem erdos_364_iff_no_four_dvd_powerful_sq_sub_one :
    (¬ ∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) ↔
      ¬ ∃ X : ℕ, 4 ∣ X ∧ 0 < X ∧ Powerful X ∧ Powerful (X ^ 2 - 1) := by
  constructor
  · rintro h ⟨X, h4, hpos, hX, hX2⟩
    apply h
    refine ⟨X - 1, ?_⟩
    have hX4 : 4 ≤ X := Nat.le_of_dvd hpos h4
    have hsub : X - 1 + 1 = X := by omega
    have hadd : X - 1 + 2 = X + 1 := by omega
    have hsq : X ^ 2 - 1 = (X - 1) * (X + 1) := by
      zify [ show 1 ≤ X from by omega, show 1 ≤ X ^ 2 from by nlinarith ]
      ring
    rw [hsq] at hX2
    have hcop : (X - 1).Coprime (X + 1) :=
      coprime_sub_one_add_one_of_even (by omega) (dvd_trans (by decide : 2 ∣ 4) h4)
    rcases (powerful_mul_iff_of_coprime hcop).mp hX2 with ⟨hm1, hp1⟩
    rw [hsub, hadd]
    exact ⟨hm1, hX, hp1⟩
  · rintro h ⟨n, h0, h1, h2⟩
    apply h
    refine ⟨n + 1, four_dvd_middle_of_consecutive_powerful h0 h1 h2, by omega, h1, ?_⟩
    have hsq : (n + 1) ^ 2 - 1 = n * (n + 2) := by
      have hle : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
      zify [hle]
      ring
    rw [hsq]
    exact powerful_mul h0 h2

/-- For `n ≠ 0`, `n` is powerful iff every prime factor has multiplicity at least `2`. -/
theorem powerful_iff_two_le_factorization {n : ℕ} (hn : n ≠ 0) :
    Powerful n ↔ ∀ p : ℕ, p.Prime → p ∣ n → 2 ≤ n.factorization p := by
  rw [powerful_iff_prime_sq_dvd]
  refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ imp_congr_right fun _ ↦ ?_
  exact hp.pow_dvd_iff_le_factorization hn

/-- The `u` component in the canonical decomposition `n = d^3 * u^2` of a powerful number `n`. -/
def powerfulSqrtPart (n : ℕ) : ℕ :=
  n.factorization.prod fun (p e : ℕ) ↦ p ^ ((e - 3 * (e % 2)) / 2)

theorem powerfulSqrtPart_ne_zero (n : ℕ) : powerfulSqrtPart n ≠ 0 := by
  simp [powerfulSqrtPart]

theorem powerfulSqrtPart_pos (n : ℕ) : 0 < powerfulSqrtPart n :=
  Nat.pos_of_ne_zero (powerfulSqrtPart_ne_zero n)

theorem powerfulSqrtPart_factorization (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (powerfulSqrtPart n).factorization p = (n.factorization p - 3 * (n.factorization p % 2)) / 2 := by
  rw [powerfulSqrtPart, prod_factorization_eq_prod_primeFactors,
    n.prod_primeFactors_factorization_apply hp
      (f := fun p n ↦ (n.factorization p - 3 * (n.factorization p % 2)) / 2)
      (fun _ _ h ↦ by simp [factorization_eq_zero_of_not_dvd h]) (by simp)]

/-- Canonical decomposition of a positive powerful number:
every positive powerful number `n` can be written as `d^3 * u^2` where `d = n.squarefreePart`
is squarefree and `u = powerfulSqrtPart n > 0`. -/
theorem powerful_eq_squarefreePart_cube_mul_sq {n : ℕ} (hn : n ≠ 0) (hp : Powerful n) :
    n.squarefreePart ^ 3 * (powerfulSqrtPart n) ^ 2 = n := by
  have h1 : n.squarefreePart ^ 3 ≠ 0 := pow_ne_zero 3 (squarefreePart_ne_zero n)
  have h2 : (powerfulSqrtPart n) ^ 2 ≠ 0 := pow_ne_zero 2 (powerfulSqrtPart_ne_zero n)
  apply Nat.eq_of_factorization_eq (mul_ne_zero h1 h2) hn
  intro p
  by_cases hprime : p.Prime
  · rw [Nat.factorization_mul h1 h2, Finsupp.add_apply, factorization_pow, factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      squarefreePart_factorization n hprime, powerfulSqrtPart_factorization n hprime]
    by_cases hdiv : p ∣ n
    · have hge2 : 2 ≤ n.factorization p :=
        (powerful_iff_two_le_factorization hn).mp hp p hprime hdiv
      omega
    · have h0 : n.factorization p = 0 := factorization_eq_zero_of_not_dvd hdiv
      omega
  · simp [factorization_eq_zero_of_not_prime _ hprime]

/-- A positive integer `n` is powerful iff `n = d^3 * u^2` for some positive integers `d, u`
with `d` squarefree. -/
theorem powerful_iff_exists_squarefree_cube_mul_sq {n : ℕ} (hn : 0 < n) :
    Powerful n ↔ ∃ d u : ℕ, Squarefree d ∧ 0 < d ∧ 0 < u ∧ n = d ^ 3 * u ^ 2 := by
  constructor
  · intro hp
    refine ⟨n.squarefreePart, powerfulSqrtPart n, squarefree_squarefreePart n,
      Nat.pos_of_ne_zero (squarefreePart_ne_zero n), powerfulSqrtPart_pos n,
      (powerful_eq_squarefreePart_cube_mul_sq (by omega) hp).symm⟩
  · rintro ⟨d, u, _, _, _, rfl⟩
    exact powerful_of_cube_mul_sq d u

/-- Erdős 364 is equivalent to the non-existence of positive integers `x, y, z, w` with
`2 ∣ x * y` and `x^6 * y^4 = z^3 * w^2 + 1`. -/
theorem erdos_364_iff_no_even_sixth_fourth_sub_cube_sq :
    (¬ ∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) ↔
      ¬ ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ 2 ∣ x * y ∧
        x ^ 6 * y ^ 4 = z ^ 3 * w ^ 2 + 1 := by
  rw [erdos_364_iff_no_four_dvd_powerful_sq_sub_one]
  constructor
  · rintro h ⟨x, y, z, w, hx, hy, hz, hw, heven, heq⟩
    apply h
    refine ⟨x ^ 3 * y ^ 2, ?_, by positivity, powerful_of_cube_mul_sq x y, ?_⟩
    · rcases (Nat.Prime.dvd_mul Nat.prime_two).mp heven with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨2 * k ^ 3 * y ^ 2, by ring⟩
      · refine ⟨x ^ 3 * k ^ 2, by ring⟩
    · have hsub : (x ^ 3 * y ^ 2) ^ 2 - 1 = z ^ 3 * w ^ 2 := by
        have hpow : (x ^ 3 * y ^ 2) ^ 2 = x ^ 6 * y ^ 4 := by ring
        omega
      rw [hsub]
      exact powerful_of_cube_mul_sq z w
  · rintro h ⟨X, h4, hXpos, hXpow, hX2pow⟩
    apply h
    have hX4 : 4 ≤ X := Nat.le_of_dvd hXpos h4
    have hX2 : 16 ≤ X ^ 2 := Nat.pow_le_pow_left hX4 2
    have hX2pos : 0 < X ^ 2 - 1 := by omega
    rcases (powerful_iff_exists_squarefree_cube_mul_sq hXpos).mp hXpow with
      ⟨x, y, _, hx, hy, rfl⟩
    rcases (powerful_iff_exists_squarefree_cube_mul_sq hX2pos).mp hX2pow with
      ⟨z, w, _, hz, hw, hzw⟩
    refine ⟨x, y, z, w, hx, hy, hz, hw, ?_, ?_⟩
    · by_contra hodd
      have hcop : Nat.Coprime 2 (x * y) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
      have hcop_pow : Nat.Coprime 2 ((x * y) ^ 3) := hcop.pow_right 3
      have hdvd : 2 ∣ (x * y) ^ 3 := by
        have h2X : 2 ∣ x ^ 3 * y ^ 2 := dvd_trans (by decide : 2 ∣ 4) h4
        exact dvd_trans h2X ⟨y, by ring⟩
      exact absurd (Nat.dvd_one.mp (hcop_pow.dvd_of_dvd_mul_right (by simpa using hdvd))) (by decide)
    · have hpow : (x ^ 3 * y ^ 2) ^ 2 = x ^ 6 * y ^ 4 := by ring
      omega

/-- Reverse ordering of `d` and `u` for nearby powerful numbers:
if `d1 < d2`, `0 < u2`, and `d2^3 * u2^2 ≤ d1^3 * u1^2 + 2`, then `u2 < u1`. -/
theorem lt_of_lt_of_cube_mul_sq_le_add_two {d1 u1 d2 u2 : ℕ}
    (hd1 : 0 < d1) (hu2 : 0 < u2) (hd : d1 < d2)
    (hle : d2 ^ 3 * u2 ^ 2 ≤ d1 ^ 3 * u1 ^ 2 + 2) :
    u2 < u1 := by
  by_contra hge
  have hge' : u1 ≤ u2 := Nat.le_of_not_lt hge
  have hd_cube : d1 ^ 3 + 7 ≤ d2 ^ 3 := by
    calc d1 ^ 3 + 7 ≤ d1 ^ 3 + 3 * d1 ^ 2 + 3 * d1 + 1 := by nlinarith
      _ = (d1 + 1) ^ 3 := by ring
      _ ≤ d2 ^ 3 := Nat.pow_le_pow_left hd 3
  have hu_sq : u1 ^ 2 ≤ u2 ^ 2 := Nat.pow_le_pow_left hge' 2
  have hu1_pos : 1 ≤ u1 ^ 2 := by
    rcases Nat.eq_zero_or_pos u1 with rfl | hu1
    · simp at hle
      have hle_mul : d2 ^ 3 ≤ d2 ^ 3 * u2 ^ 2 :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 u2 hu2)
      omega
    · exact Nat.one_le_pow 2 u1 hu1
  have h1 : (d1 ^ 3 + 7) * u1 ^ 2 ≤ d2 ^ 3 * u2 ^ 2 := Nat.mul_le_mul hd_cube hu_sq
  nlinarith

/-- For any positive integer `X`, `X` and `X^2 - 1` are coprime. -/
theorem coprime_self_sq_sub_one {X : ℕ} (hX : 1 ≤ X) :
    Nat.Coprime X (X ^ 2 - 1) := by
  have h1 : (X ^ 2 - 1) + 1 = X * X := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow 2 X hX), sq]
  refine Nat.coprime_of_dvd' (fun p _ hpX hpX2 => ?_)
  have hp_XX : p ∣ X * X := dvd_mul_of_dvd_left hpX X
  rw [← h1] at hp_XX
  exact (Nat.dvd_add_right hpX2).mp hp_XX

/-- Erdős 364 is equivalent to the non-existence of a positive even integer `X`
such that `X^3 - X` is powerful. -/
theorem erdos_364_iff_no_even_powerful_cube_sub_self :
    (¬ ∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) ↔
      ¬ ∃ X : ℕ, 0 < X ∧ 2 ∣ X ∧ Powerful (X ^ 3 - X) := by
  rw [erdos_364_iff_no_four_dvd_powerful_sq_sub_one]
  constructor
  · rintro h ⟨X, hXpos, h2X, hpow⟩
    have hmul : X ^ 3 - X = X * (X ^ 2 - 1) := by
      have : X ≤ X ^ 3 := Nat.le_self_pow (by decide) _
      zify [this, show 1 ≤ X ^ 2 from Nat.one_le_pow 2 X hXpos]
      ring
    rw [hmul, powerful_mul_iff_of_coprime (coprime_self_sq_sub_one hXpos)] at hpow
    have h4X : 4 ∣ X := (powerful_iff_prime_sq_dvd X).mp hpow.1 2 Nat.prime_two h2X
    exact h ⟨X, h4X, hXpos, hpow.1, hpow.2⟩
  · rintro h ⟨X, h4X, hXpos, hXpow, hX2pow⟩
    have hmul : X ^ 3 - X = X * (X ^ 2 - 1) := by
      have : X ≤ X ^ 3 := Nat.le_self_pow (by decide) _
      zify [this, show 1 ≤ X ^ 2 from Nat.one_le_pow 2 X hXpos]
      ring
    refine h ⟨X, hXpos, dvd_trans (by decide : 2 ∣ 4) h4X, ?_⟩
    rw [hmul, powerful_mul_iff_of_coprime (coprime_self_sq_sub_one hXpos)]
    exact ⟨hXpow, hX2pow⟩

/-- Sandwich divisibility characterization of powerful numbers:
a positive integer `n` is powerful if and only if there exists `y > 0` such that
`y^2 ∣ n` and `n ∣ y^3`. -/
theorem powerful_iff_exists_sq_dvd_and_dvd_cube {n : ℕ} (hn : 0 < n) :
    Powerful n ↔ ∃ y : ℕ, 0 < y ∧ y ^ 2 ∣ n ∧ n ∣ y ^ 3 := by
  constructor
  · intro hpow
    rcases (powerful_iff_exists_squarefree_cube_mul_sq hn).mp hpow with ⟨d, u, _, hd, hu, rfl⟩
    refine ⟨d * u, Nat.mul_pos hd hu, ⟨d, by ring⟩, ⟨u, by ring⟩⟩
  · rintro ⟨y, hy, ⟨d, rfl⟩, ⟨u, hu_eq⟩⟩
    have h_div : y = d * u := by
      have hy2 : 0 < y ^ 2 := pow_pos hy 2
      have h1 : y ^ 2 * y = y ^ 2 * (d * u) := by
        calc y ^ 2 * y = y ^ 3 := by ring
          _ = y ^ 2 * d * u := hu_eq
          _ = y ^ 2 * (d * u) := by ring
      exact Nat.eq_of_mul_eq_mul_left hy2 h1
    have hn_eq : y ^ 2 * d = d ^ 3 * u ^ 2 := by
      rw [h_div]
      ring
    rw [hn_eq]
    exact powerful_of_cube_mul_sq d u

/-- Erdős 364 is equivalent to the non-existence of positive integers `X, Y`
with `X` even such that `Y^2 ∣ X^3 - X` and `X^3 - X ∣ Y^3`. -/
theorem erdos_364_iff_no_even_sq_dvd_cube_sub_self_dvd_cube :
    (¬ ∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) ↔
      ¬ ∃ X Y : ℕ, 0 < X ∧ 0 < Y ∧ 2 ∣ X ∧ Y ^ 2 ∣ (X ^ 3 - X) ∧ (X ^ 3 - X) ∣ Y ^ 3 := by
  rw [erdos_364_iff_no_even_powerful_cube_sub_self]
  constructor
  · rintro h ⟨X, Y, hXpos, hYpos, h2X, h1, h2⟩
    have hX2 : 2 ≤ X := Nat.le_of_dvd hXpos h2X
    have hX3 : 0 < X ^ 3 - X := by
      have : X * 4 ≤ X * X ^ 2 := Nat.mul_le_mul_left X (by nlinarith)
      have : X * 4 ≤ X ^ 3 := by linarith [show X * X ^ 2 = X ^ 3 by ring]
      omega
    exact h ⟨X, hXpos, h2X, (powerful_iff_exists_sq_dvd_and_dvd_cube hX3).mpr ⟨Y, hYpos, h1, h2⟩⟩
  · rintro h ⟨X, hXpos, h2X, hpow⟩
    have hX2 : 2 ≤ X := Nat.le_of_dvd hXpos h2X
    have hX3 : 0 < X ^ 3 - X := by
      have : X * 4 ≤ X * X ^ 2 := Nat.mul_le_mul_left X (by nlinarith)
      have : X * 4 ≤ X ^ 3 := by linarith [show X * X ^ 2 = X ^ 3 by ring]
      omega
    rcases (powerful_iff_exists_sq_dvd_and_dvd_cube hX3).mp hpow with ⟨Y, hYpos, h1, h2⟩
    exact h ⟨X, Y, hXpos, hYpos, h2X, h1, h2⟩

/-- Runge's cubic polynomial approximation identity for `X^3 - X = D^3 * U^2`:
`(3 X^2 - 1)^3 - (3 X D)^3 U^2 = 9 X^2 - 1`. -/
theorem runge_cubic_identity {X D U : ℤ} (h : X ^ 3 - X = D ^ 3 * U ^ 2) :
    (3 * X ^ 2 - 1) ^ 3 - (3 * X * D) ^ 3 * U ^ 2 = 9 * X ^ 2 - 1 := by
  linear_combination 27 * X ^ 3 * h

/-- First degree-4 Belyi cubic identity:
`(X + 3)^3 (X - 1) - (X - 3)^3 (X + 1) = 16 X^3`. -/
theorem belyi_cubic_one (X : ℤ) :
    (X + 3) ^ 3 * (X - 1) - (X - 3) ^ 3 * (X + 1) = 16 * X ^ 3 := by
  ring

/-- Second degree-4 Belyi cubic identity:
`(3 X - 1)^3 (X + 1) - (3 X + 1)^3 (X - 1) = 16 X`. -/
theorem belyi_cubic_two (X : ℤ) :
    (3 * X - 1) ^ 3 * (X + 1) - (3 * X + 1) ^ 3 * (X - 1) = 16 * X := by
  ring

/-- Third degree-4 Belyi cubic identity:
`(X + 2)^3 X - (X - 1)^3 (X + 1) = (2 X + 1)^3`. -/
theorem belyi_cubic_three (X : ℤ) :
    (X + 2) ^ 3 * X - (X - 1) ^ 3 * (X + 1) = (2 * X + 1) ^ 3 := by
  ring

/-- Fourth degree-4 Belyi cubic identity:
`(X + 1)^3 (X - 1) - (X - 2)^3 X = (2 X - 1)^3`. -/
theorem belyi_cubic_four (X : ℤ) :
    (X + 1) ^ 3 * (X - 1) - (X - 2) ^ 3 * X = (2 * X - 1) ^ 3 := by
  ring

/-- Cubic-quadratic cyclotomic bridge identity linking `X - 1 = d_1^3 u_1^2`,
`X^2 = u_2 z_2^3`, and `X + 1 = d_3^3 u_3^2`. -/
theorem cyclotomic_bridge_identity {X d1 d3 u1 u2 u3 z2 a b ε : ℤ}
    (hX1 : X - 1 = d1 ^ 3 * u1 ^ 2)
    (hX2 : X ^ 2 = u2 * z2 ^ 3)
    (hX3 : X + 1 = d3 ^ 3 * u3 ^ 2)
    (hε : ε ^ 2 = 1) :
    (a ^ 2 * d1 ^ 2 * d3 ^ 2 * u1 * u3) ^ 2 - a * d1 * d3 * (ε * u2 * b ^ 3 - a ^ 3) =
      a * d1 * d3 * u2 * (a * z2 - ε * b) * (a ^ 2 * z2 ^ 2 + ε * a * b * z2 + b ^ 2) := by
  linear_combination
    -a ^ 4 * d1 * d3 * (X + 1) * hX1 +
    a ^ 4 * d1 * d3 * hX2 -
    a ^ 4 * d1 * d3 * (d1 ^ 3 * u1 ^ 2) * hX3 +
    a ^ 2 * d1 * d3 * u2 * z2 * b ^ 2 * hε

end Erdos364
