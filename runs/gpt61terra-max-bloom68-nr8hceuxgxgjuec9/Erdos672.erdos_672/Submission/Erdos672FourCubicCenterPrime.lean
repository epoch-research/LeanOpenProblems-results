import Submission.Erdos672FourCubicSquareStep
/-!
# Prime-divisor and cubeclass restrictions on both square roots

A hypothetical primitive four-term cube product has the following additional
necessary condition: every prime at least five dividing its central linear form
`2*n+3*d` has cube roots of both 2 and 3 modulo that prime.  The pointwise
reconstruction shows `2*n+3*d=3*S`; together with the step-prime theorem this
applies to every prime factor of either `S` or `T` in an exact square-system
witness.  Moreover the other square root is a cubic residue modulo that prime.

Modulo `15561`, `S` is a unit cube and `T` is either plus or minus five times
that same cube.  None of these necessary conditions asserts the existence or
nonexistence of such an exact witness.
-/
namespace Erdos672FourCubicCenterPrime
open Erdos672FourCubicPartial Erdos672FourCubicRows Erdos672FourCubicGlobalReduction
  Erdos672FourCubicSquareSystem Erdos672FourCubicStepResidues
  Erdos672FourCubicStepPrime Erdos672FourCubicSquareStep Erdos672FourCubicLocalSharp

private lemma cast_n_ne_zero_of_center {n d p : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hcop : n.Coprime d) (hc : p ∣ 2*n+3*d) : (n:ZMod p) ≠ 0 := by
  intro hn0
  have hpn : p∣n := (ZMod.natCast_eq_zero_iff n p).mp hn0
  have hp3 : ¬ p∣3 := by
    intro hh
    have hh' := Nat.le_of_dvd (by decide : 0<3) hh
    omega
  have hp3d : p∣3*d := by
    have hh := Nat.dvd_sub hc (dvd_mul_of_dvd_right hpn 2)
    simpa using hh
  have hpd : p∣d := (hp.dvd_mul.mp hp3d).resolve_left hp3
  have hh := Nat.dvd_gcd hpn hpd
  rw [hcop.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

private lemma small_ne_zero {p k : ℕ} (hkp : k<p) (hk : 0<k) : (k:ZMod p) ≠ 0 := by
  intro hh
  have hdvd := (ZMod.natCast_eq_zero_iff k p).mp hh
  have hle := Nat.le_of_dvd hk hdvd
  omega

private lemma cube_root_of_multiple {K : Type*} [Field K] (k a b : K)
    (hb : b ≠ 0) (h : a^3=k*b^3) : ∃ x : K, x^3=k := by
  refine ⟨a/b,?_⟩
  rw [div_pow,h]
  field_simp

/-- A prime dividing the central linear form of the increasing mixed profile
also sees both 2 and 3 as cubic residues. -/
theorem inc_center_prime {n d p : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hcop : n.Coprime d) (hpc : p∣2*n+3*d)
    (h : CubeProfile n d 9 4 1 6) :
    (∃ x : ZMod p, x^3=2) ∧ (∃ y : ZMod p, y^3=3) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have hn := cast_n_ne_zero_of_center hp hp5 hcop hpc
  have hc : 2*(n:ZMod p)+3*(d:ZMod p)=0 := by
    have hh := (ZMod.natCast_eq_zero_iff (2*n+3*d) p).mpr hpc
    simpa using hh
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
    have hnd : (n:ZMod p)+(d:ZMod p)=0 := by simpa [hb] using h1z
    apply hn
    linear_combination 3*hnd-hc
  have htwo : (2:ZMod p) ≠ 0 := small_ne_zero (by omega : 2<p) (by decide)
  have hthree : (3:ZMod p) ≠ 0 := small_ne_zero (by omega : 3<p) (by decide)
  have hcb : (-(c:ZMod p))^3=(2:ZMod p)^2*(b:ZMod p)^3 := by
    linear_combination h1z+h2z-hc
  have hca : (-(c:ZMod p))^3=(3:ZMod p)*(a:ZMod p)^3 := by
    have hh : (3:ZMod p)*((-(c:ZMod p))^3-3*(a:ZMod p)^3)=0 := by
      linear_combination h0z+3*h2z-2*hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hthree)
  exact ⟨cube_root_of_square 2 (-(c:ZMod p)) b htwo hb hcb,
    cube_root_of_multiple 3 (-(c:ZMod p)) a ha hca⟩

/-- The reflected mixed profile has the same central-prime restriction. -/
theorem dec_center_prime {n d p : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hcop : n.Coprime d) (hpc : p∣2*n+3*d)
    (h : CubeProfile n d 6 1 4 9) :
    (∃ x : ZMod p, x^3=2) ∧ (∃ y : ZMod p, y^3=3) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have hn := cast_n_ne_zero_of_center hp hp5 hcop hpc
  have hc : 2*(n:ZMod p)+3*(d:ZMod p)=0 := by
    have hh := (ZMod.natCast_eq_zero_iff (2*n+3*d) p).mpr hpc
    simpa using hh
  have h1z : (n:ZMod p)+(d:ZMod p)=(b:ZMod p)^3 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod p)) h1
  have h2z : (n:ZMod p)+2*(d:ZMod p)=4*(c:ZMod p)^3 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod p)) h2
  have h3z : (n:ZMod p)+3*(d:ZMod p)=9*(e:ZMod p)^3 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod p)) h3
  have hcc : (c:ZMod p) ≠ 0 := by
    intro hcc
    have hnd : (n:ZMod p)+2*(d:ZMod p)=0 := by simpa [hcc] using h2z
    apply hn
    linear_combination 2*hc-3*hnd
  have he : (e:ZMod p) ≠ 0 := by
    intro he
    have hnd : (n:ZMod p)+3*(d:ZMod p)=0 := by simpa [he] using h3z
    apply hn
    linear_combination hc-hnd
  have htwo : (2:ZMod p) ≠ 0 := small_ne_zero (by omega : 2<p) (by decide)
  have hthree : (3:ZMod p) ≠ 0 := small_ne_zero (by omega : 3<p) (by decide)
  have hbc : (-(b:ZMod p))^3=(2:ZMod p)^2*(c:ZMod p)^3 := by
    linear_combination h1z+h2z-hc
  have hbe : (-(b:ZMod p))^3=(3:ZMod p)*(e:ZMod p)^3 := by
    have hh : (3:ZMod p)*((-(b:ZMod p))^3-3*(e:ZMod p)^3)=0 := by
      linear_combination h3z+3*h1z-2*hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hthree)
  exact ⟨cube_root_of_square 2 (-(b:ZMod p)) c htwo hcc hbc,
    cube_root_of_multiple 3 (-(b:ZMod p)) e he hbe⟩

/-- A prime `p≥5` dividing `2n+3d` has both cubic-residue properties. -/
theorem prime_divisor_center_has_two_and_three_cubic_residues {n d q l p : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hp : product4 n d=q^l) (hpp : p.Prime) (hp5 : 5≤p) (hpc : p∣2*n+3*d) :
    (∃ x : ZMod p, x^3=2) ∧ (∃ y : ZMod p, y^3=3) := by
  rcases mixed_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h
  · exact inc_center_prime hpp hp5 hcop hpc h
  · exact dec_center_prime hpp hp5 hcop hpc h

/-- Both nonzero square roots in an exact square-system witness have the
universal variable-prime property. -/
theorem square_system_both_roots_prime_property (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ∀ p : ℕ, p.Prime → (p∣S ∨ p∣T) →
      (∃ x : ZMod p, x^3=2) ∧ (∃ y : ZMod p, y^3=3) := by
  let R := (S-T)/2
  obtain ⟨hn,hcop,_,_,hprod⟩ := reconstruct A B S T hTpos hTS hodd hAB hB3 hS hT
  obtain ⟨_,hs2,ht2,ht3⟩ := square_roots_coprime A B S T hodd hAB hB3 hS hT
  have hs3 : ¬3∣S := by
    intro hh
    have hdiv : 3∣2*B^3 := by
      rw [hS]
      exact dvd_add ⟨A^3,by ring⟩ (dvd_pow hh (by decide))
    exact hB3 (Nat.prime_three.dvd_of_dvd_pow
      ((Nat.prime_three.dvd_mul.mp hdiv).resolve_left (by decide)))
  have hsmod : S%2=1 := by
    have hh : S%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hs2
    omega
  have htmod : T%2=1 := by
    have hh : T%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using ht2
    omega
  have hsrepr : S=2*R+T := by dsimp [R]; omega
  intro p hp hpST
  have hp5 : 5≤p := by
    have hp2 := hp.two_le
    by_contra hh
    have hlt : p<5 := by omega
    interval_cases p
    · rcases hpST with h | h
      · exact hs2 h
      · exact ht2 h
    · rcases hpST with h | h
      · exact hs3 h
      · exact ht3 h
    · norm_num at hp
  rcases hpST with hpS | hpT
  · have hcentral : p ∣ 2*(3*R)+3*T := by
      have heq : 2*(3*R)+3*T=3*S := by rw [hsrepr]; ring
      rw [heq]
      exact dvd_mul_of_dvd_right hpS 3
    exact prime_divisor_center_has_two_and_three_cubic_residues
      hn hTpos hcop (by decide) hprod hp hp5 hcentral
  · exact prime_divisor_step_has_two_and_three_cubic_residues
      hn hTpos hcop (by decide) hprod hp hp5 hpT

/-- At every prime of either root, the *other* root is also a cubic
residue.  This follows from `S²-T²=24A³` and the cubic residuosity of 3. -/
theorem square_system_roots_are_mutual_cubic_residues (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    (∀ p : ℕ, p.Prime → p∣S → ∃ x : ZMod p, x^3=(T:ZMod p)) ∧
    (∀ p : ℕ, p.Prime → p∣T → ∃ x : ZMod p, x^3=(S:ZMod p)) := by
  have hST := (square_roots_coprime A B S T hodd hAB hB3 hS hT).1
  have hdiff : T^2+24*A^3=S^2 := by nlinarith only [hS,hT]
  constructor
  · intro p hp hpS
    let : Fact p.Prime := ⟨hp⟩
    have hT0 : (T:ZMod p) ≠ 0 := by
      intro hh
      have hpT := (ZMod.natCast_eq_zero_iff T p).mp hh
      have hh := Nat.dvd_gcd hpS hpT
      rw [hST.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    have hSz : (S:ZMod p)=0 := (ZMod.natCast_eq_zero_iff S p).mpr hpS
    have hdiffz : (T:ZMod p)^2+24*(A:ZMod p)^3=(S:ZMod p)^2 := by
      simpa using congrArg (fun z : ℕ => (z:ZMod p)) hdiff
    rw [hSz] at hdiffz
    obtain ⟨_,r,hr⟩ := square_system_both_roots_prime_property
      A B S T hTpos hTS hodd hAB hB3 hS hT p hp (Or.inl hpS)
    have hh : (-(2:ZMod p)*r*(A:ZMod p))^3=(T:ZMod p)^2*(1:ZMod p)^3 := by
      rw [mul_pow,mul_pow,hr]
      norm_num only [one_pow, mul_one]
      linear_combination -hdiffz
    exact cube_root_of_square (T:ZMod p) (-(2:ZMod p)*r*(A:ZMod p)) 1
      hT0 (by norm_num) hh
  · intro p hp hpT
    let : Fact p.Prime := ⟨hp⟩
    have hS0 : (S:ZMod p) ≠ 0 := by
      intro hh
      have hpS := (ZMod.natCast_eq_zero_iff S p).mp hh
      have hh := Nat.dvd_gcd hpS hpT
      rw [hST.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    have hTz : (T:ZMod p)=0 := (ZMod.natCast_eq_zero_iff T p).mpr hpT
    have hdiffz : (T:ZMod p)^2+24*(A:ZMod p)^3=(S:ZMod p)^2 := by
      simpa using congrArg (fun z : ℕ => (z:ZMod p)) hdiff
    rw [hTz] at hdiffz
    obtain ⟨_,r,hr⟩ := square_system_both_roots_prime_property
      A B S T hTpos hTS hodd hAB hB3 hS hT p hp (Or.inr hpT)
    have hh : ((2:ZMod p)*r*(A:ZMod p))^3=(S:ZMod p)^2*(1:ZMod p)^3 := by
      rw [mul_pow,mul_pow,hr]
      norm_num only [one_pow, mul_one]
      linear_combination hdiffz
    exact cube_root_of_square (S:ZMod p) ((2:ZMod p)*r*(A:ZMod p)) 1
      hS0 (by norm_num) hh

/-- Modulo `15561`, the two square roots have correlated cubeclasses:
`S` is a unit cube and `T` is either plus or minus five times that cube. -/
theorem square_system_correlated_root_cubeclasses (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ∃ x : ZMod 15561, IsUnit x ∧ (S:ZMod 15561)=x^3 ∧
      ((T:ZMod 15561)=5*x^3 ∨ (T:ZMod 15561)= -(5*x^3)) := by
  let R := (S-T)/2
  obtain ⟨hn,hcop,_,_,hprod⟩ := reconstruct A B S T hTpos hTS hodd hAB hB3 hS hT
  change 0<3*R at hn
  change (3*R).Coprime T at hcop
  change product4 (3*R) T=(6*A*B)^3 at hprod
  obtain ⟨_,hs2,ht2,_⟩ := square_roots_coprime A B S T hodd hAB hB3 hS hT
  have hsmod : S%2=1 := by
    have hh : S%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hs2
    omega
  have htmod : T%2=1 := by
    have hh : T%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using ht2
    omega
  have hsrepr : S=2*R+T := by dsimp [R]; omega
  have hsZ : (S:ZMod 15561)=2*(R:ZMod 15561)+(T:ZMod 15561) := by
    simpa using congrArg (fun z : ℕ => (z:ZMod 15561)) hsrepr
  obtain ⟨x,hx,hTclass⟩ := step_cubeclass_of_product4_multiple_three
    hn hTpos hcop (by decide) hprod
  have h5 : IsUnit (5:ZMod 15561) := (ZMod.isUnit_iff_coprime 5 15561).mpr (by decide)
  have hprofiles := mixed_profiles_of_product4_multiple_three hn hTpos hcop (by decide) hprod
  rcases hprofiles with hinc | hdec
  · have hdiv := mixed_profile_divisible_560196 hcop hinc
    have hform : 5*(3*R)+9*T=3*(5*R+3*T) := by ring
    rw [hform] at hdiv
    have hsmall : 186732 ∣ 5*R+3*T := by
      apply (Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp
      simpa using hdiv
    have hm : 15561 ∣ 5*R+3*T := dvd_trans (by norm_num) hsmall
    have hz : 5*(R:ZMod 15561)+3*(T:ZMod 15561)=0 := by
      have hh := (ZMod.natCast_eq_zero_iff (5*R+3*T) 15561).mpr hm
      simpa using hh
    have heq : (5:ZMod 15561)*((S:ZMod 15561)+x^3)=0 := by
      linear_combination 2*hz+5*hsZ-hTclass
    have heq' : (S:ZMod 15561)=(-x)^3 := by
      have hh := h5.mul_right_eq_zero.mp heq
      linear_combination hh
    refine ⟨-x,hx.neg,heq',Or.inr ?_⟩
    linear_combination hTclass
  · have hdiv := reversed_mixed_profile_divisible_560196 hcop hdec
    have hform : 5*(3*R)+6*T=3*(5*R+2*T) := by ring
    rw [hform] at hdiv
    have hsmall : 186732 ∣ 5*R+2*T := by
      apply (Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp
      simpa using hdiv
    have hm : 15561 ∣ 5*R+2*T := dvd_trans (by norm_num) hsmall
    have hz : 5*(R:ZMod 15561)+2*(T:ZMod 15561)=0 := by
      have hh := (ZMod.natCast_eq_zero_iff (5*R+2*T) 15561).mpr hm
      simpa using hh
    have heq : (5:ZMod 15561)*((S:ZMod 15561)-x^3)=0 := by
      linear_combination 2*hz+5*hsZ+hTclass
    have heq' : (S:ZMod 15561)=x^3 := sub_eq_zero.mp (h5.mul_right_eq_zero.mp heq)
    exact ⟨x,hx,heq',Or.inl hTclass⟩

#print axioms inc_center_prime
#print axioms dec_center_prime
#print axioms prime_divisor_center_has_two_and_three_cubic_residues
#print axioms square_system_both_roots_prime_property
#print axioms square_system_roots_are_mutual_cubic_residues
#print axioms square_system_correlated_root_cubeclasses
end Erdos672FourCubicCenterPrime
