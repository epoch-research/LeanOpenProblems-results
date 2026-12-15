import Submission.Erdos213EquilateralArithmetic
import Mathlib.NumberTheory.Pell
import Submission.Erdos213EvenPowerBounds

/-!
# Powers of two in Pell equations

For a fixed Pell equation `x^2-d*y^2=1`, at most one positive `x>1`
can be a power of two. This is independent of the planar geometry.
-/
namespace Erdos213PellPowers
open Pell Pell.Solution₁ Erdos213EquilateralArithmetic Erdos213CharacteristicGap

/-- The imaginary coordinate of a Pell power is divisible by that of the
base. -/
lemma pell_y_dvd_power {d : ℤ} (a : Solution₁ d) (n : ℕ) : a.y ∣ (a^n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

/-- Every even power of a Pell solution has odd real coordinate. -/
lemma pell_even_power_x_odd {d : ℤ} (a : Solution₁ d) (m : ℕ) :
    Odd (a^(2*m)).x := by
  have he : (a^(2*m)).x = 2*(a^m).x^2-1 := by
    rw [show 2*m=m*2 by omega, pow_mul, pow_two, x_mul]
    have hp := (a^m).prop
    nlinarith
  rw [he]
  refine ⟨(a^m).x^2-1, ?_⟩
  ring

/-- The real coordinate of an odd Pell power is the base real coordinate
times an odd integer. -/
lemma pell_odd_power_x_factor {d : ℤ} (a : Solution₁ d) (m : ℕ) :
    ∃ q : ℤ, Odd q ∧ (a^(2*m+1)).x = a.x*q := by
  have hy : (2*a.x) ∣ (a^(2*m)).y := by
    have hdiv : (a^2).y ∣ ((a^2)^m).y := pell_y_dvd_power (a^2) m
    rw [←pow_mul] at hdiv
    apply dvd_trans _ hdiv
    rw [pow_two, y_mul]
    exact ⟨a.y, by ring⟩
  obtain ⟨t,ht⟩ := hy
  let q : ℤ := (a^(2*m)).x + 2*d*a.y*t
  have hq : Odd q := by
    obtain ⟨v,hv⟩ := pell_even_power_x_odd a m
    refine ⟨v+d*a.y*t, ?_⟩
    dsimp [q]
    rw [hv]
    ring
  refine ⟨q,hq,?_⟩
  rw [pow_succ,x_mul,ht]
  dsimp [q]
  ring

/-- A positive power-of-two real coordinate of a positive Pell solution
must equal the real coordinate of the fundamental solution. -/
theorem power_two_pell_x_is_fundamental {d : ℤ} {b : Solution₁ d}
    (hbx : 1 < b.x) (hby : 0 ≤ b.y) (k : ℕ)
    (hbpow : b.x = (2 : ℤ)^k) :
    ∃ a : Solution₁ d, IsFundamental a ∧ b.x = a.x := by
  have hdpos := b.d_pos_of_one_lt_x hbx
  have hdnonsquare := b.d_nonsquare_of_one_lt_x hbx
  obtain ⟨a,ha⟩ := IsFundamental.exists_of_not_isSquare hdpos hdnonsquare
  obtain ⟨n,hn⟩ := ha.eq_pow_of_nonneg (by omega) hby
  have hk : 1 ≤ k := by
    cases k with
    | zero => simp at hbpow; omega
    | succ k => omega
  have heven : Even b.x := by
    rw [hbpow]
    apply even_iff_two_dvd.mpr
    exact dvd_pow_self (2 : ℤ) (by omega)
  have hnodd : Odd n := by
    apply Nat.not_even_iff_odd.mp
    intro hnEven
    obtain ⟨m,hm⟩ := hnEven
    have hn' : n = 2*m := by omega
    have hodd := pell_even_power_x_odd a m
    rw [←hn', ←hn] at hodd
    exact (Int.not_even_iff_odd.mpr hodd) heven
  obtain ⟨m,hm⟩ := hnodd.exists_bit1
  obtain ⟨q,hq,hfactor⟩ := pell_odd_power_x_factor a m
  have hqeq : b.x = a.x*q := by rw [hn,hm]; exact hfactor
  have hapos : 0 < a.x := ha.x_pos
  have hqpos : 0 < q := by nlinarith [hbx]
  have hqdiv : q ∣ (2 : ℤ)^k := by
    rw [←hbpow,hqeq]
    exact ⟨a.x, by ring⟩
  have hqone := positive_odd_dvd_two_pow q k hqpos hq hqdiv
  refine ⟨a,ha,?_⟩
  rw [hqeq,hqone,mul_one]

/-- Two positive Pell solutions whose real coordinates are powers of two
have the same real coordinate. -/
theorem pell_power_two_x_unique {d : ℤ} {b c : Solution₁ d}
    (hbx : 1 < b.x) (hby : 0 ≤ b.y) (hcx : 1 < c.x) (hcy : 0 ≤ c.y)
    (k l : ℕ) (hb : b.x = (2 : ℤ)^k) (hc : c.x = (2 : ℤ)^l) : b.x = c.x := by
  obtain ⟨a,ha,hba⟩ := power_two_pell_x_is_fundamental hbx hby k hb
  obtain ⟨a',ha',hca⟩ := power_two_pell_x_is_fundamental hcx hcy l hc
  have hae := IsFundamental.subsingleton ha ha'
  rw [hba,hca,hae]

/-- Two positive integers with square product admit a common squarefree
part.  Only existence is needed below. -/
lemma positive_same_squareclass (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (z : ℤ) (h : (A : ℤ)*(B : ℤ) = z^2) :
    ∃ D y₁ y₂ : ℕ, 0 < D ∧ 0 < y₁ ∧ 0 < y₂ ∧
      A = D*y₁^2 ∧ B = D*y₂^2 := by
  obtain ⟨D,y₁,hD,hy₁,hAeq,hsq⟩ := Nat.sq_mul_squarefree_of_pos hA
  have hy₁z : (y₁ : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hy₁)
  have hprod : (y₁ : ℤ)^2 * ((D : ℤ)*(B : ℤ)) = z^2 := by
    have hh : (A : ℤ) = (y₁ : ℤ)^2*(D : ℤ) := by exact_mod_cast hAeq.symm
    rw [hh] at h
    nlinarith
  obtain ⟨w,hw⟩ := square_after_cancel_square_factor (y₁ : ℤ) _ z hy₁z hprod
  have hNat : D*B = w.natAbs^2 := by
    have hh : ((D*B : ℕ) : ℤ) = (w.natAbs^2 : ℕ) := by
      simpa using hw
    exact_mod_cast hh
  have hdw2 : D ∣ w.natAbs^2 := by rw [←hNat]; exact dvd_mul_right D B
  have hdw : D ∣ w.natAbs := (hsq.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp hdw2
  obtain ⟨y₂,hy₂⟩ := hdw
  have hBeq : B = D*y₂^2 := by
    rw [hy₂] at hNat
    have hh : D*B = D*(D*y₂^2) := by nlinarith [hNat]
    exact Nat.eq_of_mul_eq_mul_left hD hh
  have hy₂pos : 0 < y₂ := by
    by_contra hn
    have : y₂=0 := by omega
    simp [this] at hBeq
    omega
  exact ⟨D,y₁,y₂,hD,hy₁,hy₂pos,by nlinarith [hAeq],hBeq⟩

/-- The square classes of `2^(2k)-1` for positive `k` are all distinct.
This gives a scale-free rigidity principle for isosceles two-power
triangles. -/
theorem two_power_minus_one_squareclasses_distinct (k l : ℕ)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (z : ℤ)
    (hsq : (((2 : ℤ)^k)^2-1)*(((2 : ℤ)^l)^2-1) = z^2) : k=l := by
  let A : ℕ := 2^(2*k)-1
  let B : ℕ := 2^(2*l)-1
  have hAreal : (A : ℤ) = ((2 : ℤ)^k)^2-1 := by
    dsimp [A]
    rw [Nat.cast_sub (by have := pow_pos (by norm_num : 0 < (2 : ℕ)) (2*k); omega)]
    push_cast
    rw [mul_comm 2 k, pow_mul]
  have hBreal : (B : ℤ) = ((2 : ℤ)^l)^2-1 := by
    dsimp [B]
    rw [Nat.cast_sub (by have := pow_pos (by norm_num : 0 < (2 : ℕ)) (2*l); omega)]
    push_cast
    rw [mul_comm 2 l, pow_mul]
  have hx : (1 : ℤ) < (2 : ℤ)^k := one_lt_pow₀ (by norm_num) (by omega)
  have hy : (1 : ℤ) < (2 : ℤ)^l := one_lt_pow₀ (by norm_num) (by omega)
  have hA : 0 < A := by
    have hh : (0 : ℤ) < (A : ℤ) := by rw [hAreal]; nlinarith
    exact_mod_cast hh
  have hB : 0 < B := by
    have hh : (0 : ℤ) < (B : ℤ) := by rw [hBreal]; nlinarith
    exact_mod_cast hh
  have hprod : (A : ℤ)*(B : ℤ) = z^2 := by rwa [hAreal,hBreal]
  obtain ⟨D,y₁,y₂,hD,hy₁,hy₂,hAe,hBe⟩ := positive_same_squareclass A B hA hB z hprod
  have heq₁ : ((2 : ℤ)^k)^2-(D : ℤ)*(y₁ : ℤ)^2 = 1 := by
    have hh : (A : ℤ) = (D : ℤ)*(y₁ : ℤ)^2 := by exact_mod_cast hAe
    rw [hAreal] at hh
    linarith
  have heq₂ : ((2 : ℤ)^l)^2-(D : ℤ)*(y₂ : ℤ)^2 = 1 := by
    have hh : (B : ℤ) = (D : ℤ)*(y₂ : ℤ)^2 := by exact_mod_cast hBe
    rw [hBreal] at hh
    linarith
  let a : Solution₁ (D : ℤ) := Solution₁.mk (2^k) y₁ heq₁
  let b : Solution₁ (D : ℤ) := Solution₁.mk (2^l) y₂ heq₂
  have heq : (2 : ℤ)^k = (2 : ℤ)^l := by
    have hh := pell_power_two_x_unique (b := a) (c := b) (by simpa [a])
      (by simp [a]) (by simpa [b]) (by simp [b]) k l (by simp [a]) (by simp [b])
    simpa [a,b] using hh
  have hkl : (2 : ℤ)^k ∣ (2 : ℤ)^l := by rw [←heq]
  have hlk : (2 : ℤ)^l ∣ (2 : ℤ)^k := by rw [heq]
  have hle := Erdos213EvenPowerBounds.int_power_two_dvd_exponent hkl
  have hge := Erdos213EvenPowerBounds.int_power_two_dvd_exponent hlk
  omega

#print axioms positive_same_squareclass
#print axioms two_power_minus_one_squareclasses_distinct
#print axioms pell_y_dvd_power
#print axioms pell_even_power_x_odd
#print axioms pell_odd_power_x_factor
#print axioms power_two_pell_x_is_fundamental
#print axioms pell_power_two_x_unique
end Erdos213PellPowers
