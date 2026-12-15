import Submission.Erdos672FourCubicGlobalReduction

/-!
# Variable prime restrictions on the mixed step

If a prime `p ≥ 5` divides the step of a hypothetical primitive positive
four-term power of exponent divisible by three, both 2 and 3 have cube roots
in `ZMod p`.  For `p ≡ 1 mod 3` this yields the explicit two Euler criteria.
This is a necessary condition at every prime factor of the unknown step, not
just a single fixed-modulus test.  It is not a global nonexistence proof: the
step `5` satisfies it, and every prime `p ≡ 2 mod 3` automatically does.
-/
namespace Erdos672FourCubicStepPrime
open Erdos672FourCubicPartial Erdos672FourCubicRows Erdos672FourCubicGlobalReduction

/-- A cube root of a square gives a cube root of the original element. -/
theorem cube_root_of_square {K : Type*} [Field K] (k a b : K)
    (hk : k ≠ 0) (hb : b ≠ 0) (h : a^3=k^2*b^3) :
    ∃ x : K, x^3=k := by
  have hh : a^6=k^4*b^6 := by linear_combination (a^3+k^2*b^3)*h
  refine ⟨a^2/(k*b^2),?_⟩
  field_simp
  linear_combination hh

private lemma cast_n_ne_zero {n d p : ℕ} (hp : p.Prime) (hcop : n.Coprime d)
    (hpd : p ∣ d) : (n:ZMod p) ≠ 0 := by
  intro hn
  have hpn : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp hn
  have h := Nat.dvd_gcd hpn hpd
  rw [hcop.gcd_eq_one] at h
  exact hp.not_dvd_one h

private lemma cast_small_ne_zero {p k : ℕ} (hp : k<p) (hk : 0<k) : (k:ZMod p) ≠ 0 := by
  intro h
  have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h
  have hle := Nat.le_of_dvd hk hdvd
  omega

/-- If a prime divides the step of the increasing mixed profile, both 2 and 3
are cubic residues at that prime. -/
theorem inc_step_prime {n d p : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hcop : n.Coprime d) (hpd : p ∣ d)
    (h : CubeProfile n d 9 4 1 6) :
    (∃ x : ZMod p, x^3=2) ∧ (∃ y : ZMod p, y^3=3) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have hd : (d:ZMod p)=0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
  have hn := cast_n_ne_zero hp hcop hpd
  have h0z : (n:ZMod p)=9*(a:ZMod p)^3 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod p)) h0
  have h1z : (n:ZMod p)+(d:ZMod p)=4*(b:ZMod p)^3 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod p)) h1
  have h2z : (n:ZMod p)+2*(d:ZMod p)=(c:ZMod p)^3 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod p)) h2
  have ha : (a:ZMod p) ≠ 0 := by
    intro ha
    apply hn
    simpa [ha] using h0z
  have hb : (b:ZMod p) ≠ 0 := by
    intro hb
    apply hn
    simpa [hd,hb] using h1z
  have htwo : (2:ZMod p) ≠ 0 := cast_small_ne_zero (by omega : 2<p) (by decide)
  have hthree : (3:ZMod p) ≠ 0 := cast_small_ne_zero (by omega : 3<p) (by decide)
  have hcb : (c:ZMod p)^3=(2:ZMod p)^2*(b:ZMod p)^3 := by
    rw [hd] at h1z h2z
    linear_combination h1z-h2z
  have hca : (c:ZMod p)^3=(3:ZMod p)^2*(a:ZMod p)^3 := by
    rw [hd] at h2z
    linear_combination h0z-h2z
  exact ⟨cube_root_of_square 2 c b htwo hb hcb,
    cube_root_of_square 3 c a hthree ha hca⟩

/-- The reflected profile has the identical variable-prime condition. -/
theorem dec_step_prime {n d p : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hcop : n.Coprime d) (hpd : p ∣ d)
    (h : CubeProfile n d 6 1 4 9) :
    (∃ x : ZMod p, x^3=2) ∧ (∃ y : ZMod p, y^3=3) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have hd : (d:ZMod p)=0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
  have hn := cast_n_ne_zero hp hcop hpd
  have h1z : (n:ZMod p)+(d:ZMod p)=(b:ZMod p)^3 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod p)) h1
  have h2z : (n:ZMod p)+2*(d:ZMod p)=4*(c:ZMod p)^3 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod p)) h2
  have h3z : (n:ZMod p)+3*(d:ZMod p)=9*(e:ZMod p)^3 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod p)) h3
  have hc : (c:ZMod p) ≠ 0 := by
    intro hc
    apply hn
    simpa [hd,hc] using h2z
  have he : (e:ZMod p) ≠ 0 := by
    intro he
    apply hn
    simpa [hd,he] using h3z
  have htwo : (2:ZMod p) ≠ 0 := cast_small_ne_zero (by omega : 2<p) (by decide)
  have hthree : (3:ZMod p) ≠ 0 := cast_small_ne_zero (by omega : 3<p) (by decide)
  have hbc : (b:ZMod p)^3=(2:ZMod p)^2*(c:ZMod p)^3 := by
    rw [hd] at h1z h2z
    linear_combination h2z-h1z
  have hbe : (b:ZMod p)^3=(3:ZMod p)^2*(e:ZMod p)^3 := by
    rw [hd] at h1z h3z
    linear_combination h3z-h1z
  exact ⟨cube_root_of_square 2 b c htwo hc hbc,
    cube_root_of_square 3 b e hthree he hbe⟩

/-- Every prime divisor at least five of a hypothetical primitive positive
step admits cube roots of both 2 and 3 modulo that prime. -/
theorem prime_divisor_step_has_two_and_three_cubic_residues {n d q l p : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hp : product4 n d=q^l) (hpp : p.Prime) (hp5 : 5≤p) (hpd : p∣d) :
    (∃ x : ZMod p, x^3=2) ∧ (∃ y : ZMod p, y^3=3) := by
  rcases mixed_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h
  · exact inc_step_prime hpp hp5 hcop hpd h
  · exact dec_step_prime hpp hp5 hcop hpd h

/-- A cubic residue satisfies Euler's cubic criterion. -/
theorem cubic_euler_criterion {p : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hmod : p%3=1) {a : ZMod p} (ha : a ≠ 0) (h : ∃ x : ZMod p, x^3=a) :
    a^((p-1)/3)=1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := h
  have hx0 : x ≠ 0 := by
    intro hx0
    apply ha
    simpa [hx0] using hx.symm
  have hdvd : 3 ∣ p-1 := by omega
  have hdiv : 3*((p-1)/3)=p-1 := Nat.mul_div_cancel' hdvd
  calc
    a^((p-1)/3) = (x^3)^((p-1)/3) := by rw [hx]
    _ = x^(3*((p-1)/3)) := (pow_mul x 3 ((p-1)/3)).symm
    _ = x^(p-1) := by rw [hdiv]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hx0

/-- For every prime `p ≡ 1 (mod 3)` dividing a putative step, both
cubic-residue Euler congruences hold. -/
theorem prime_divisor_step_euler_conditions {n d q l p : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hp : product4 n d=q^l) (hpp : p.Prime) (hp5 : 5≤p) (hpd : p∣d)
    (hmod : p%3=1) :
    (2:ZMod p)^((p-1)/3)=1 ∧ (3:ZMod p)^((p-1)/3)=1 := by
  obtain ⟨h2,h3⟩ := prime_divisor_step_has_two_and_three_cubic_residues
    hn hd hcop hl hp hpp hp5 hpd
  exact ⟨cubic_euler_criterion hpp hp5 hmod
    (cast_small_ne_zero (by omega : 2<p) (by decide)) h2,
    cubic_euler_criterion hpp hp5 hmod
    (cast_small_ne_zero (by omega : 3<p) (by decide)) h3⟩

#print axioms cube_root_of_square
#print axioms prime_divisor_step_has_two_and_three_cubic_residues
#print axioms prime_divisor_step_euler_conditions
end Erdos672FourCubicStepPrime
