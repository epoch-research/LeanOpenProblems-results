import Submission.Erdos672FourCubicRows

/-!
# Auxiliary finite-prime restrictions for the mixed profile

Each residue calculation is a kernel-checked necessary condition. It is not
a global nonexistence result: the signed mixed-profile rational point also
satisfies all these congruences.
-/

namespace Erdos672FourCubicResidues
open Erdos672FourCubicPartial Erdos672FourCubicRows

private def C7 (x : ZMod 7) : Prop := x=0 ∨ x=1 ∨ x=6

private lemma C7_cube (x : ZMod 7) : C7 (x^3) := by
  revert x
  unfold C7
  decide

set_option maxHeartbeats 0 in
private lemma C7_sieve : ∀ A B : ZMod 7, C7 A → C7 B →
    C7 (8*B-9*A) → C7 (2*B-3*A) → A=B := by
  unfold C7
  decide

/-- Every mixed-profile point satisfies the cubic congruence modulo 7. -/
theorem mixed_cubes_equal_mod_7 (a b c e : ZMod 7)
    (h1 : 9*a^3+c^3=8*b^3) (h2 : 4*b^3+6*e^3=2*c^3) : a^3=b^3 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hc : c^3=8*b^3-9*a^3 := by linear_combination h1
  have he6 : 6*(e^3-(2*b^3-3*a^3))=0 := by
    linear_combination 2*h1+h2
  have he : e^3=2*b^3-3*a^3 := by
    have hn : (6:ZMod 7) ≠ 0 := by decide
    exact sub_eq_zero.mp ((mul_eq_zero.mp he6).resolve_left hn)
  apply C7_sieve (a^3) (b^3) (C7_cube a) (C7_cube b)
  · rw [← hc]; exact C7_cube c
  · rw [← he]; exact C7_cube e

private def C13 (x : ZMod 13) : Prop := x=0 ∨ x=1 ∨ x=5 ∨ x=8 ∨ x=12

private lemma C13_cube (x : ZMod 13) : C13 (x^3) := by
  revert x
  unfold C13
  decide

set_option maxHeartbeats 0 in
private lemma C13_sieve : ∀ A B : ZMod 13, C13 A → C13 B →
    C13 (8*B-9*A) → C13 (2*B-3*A) → A=B := by
  unfold C13
  decide

/-- Every mixed-profile point satisfies the cubic congruence modulo 13. -/
theorem mixed_cubes_equal_mod_13 (a b c e : ZMod 13)
    (h1 : 9*a^3+c^3=8*b^3) (h2 : 4*b^3+6*e^3=2*c^3) : a^3=b^3 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hc : c^3=8*b^3-9*a^3 := by linear_combination h1
  have he6 : 6*(e^3-(2*b^3-3*a^3))=0 := by
    linear_combination 2*h1+h2
  have he : e^3=2*b^3-3*a^3 := by
    have hn : (6:ZMod 13) ≠ 0 := by decide
    exact sub_eq_zero.mp ((mul_eq_zero.mp he6).resolve_left hn)
  apply C13_sieve (a^3) (b^3) (C13_cube a) (C13_cube b)
  · rw [← hc]; exact C13_cube c
  · rw [← he]; exact C13_cube e

private def C19 (x : ZMod 19) : Prop := x=0 ∨ x=1 ∨ x=7 ∨ x=8 ∨ x=11 ∨ x=12 ∨ x=18

private lemma C19_cube (x : ZMod 19) : C19 (x^3) := by
  revert x
  unfold C19
  decide

set_option maxHeartbeats 0 in
private lemma C19_sieve : ∀ A B : ZMod 19, C19 A → C19 B →
    C19 (8*B-9*A) → C19 (2*B-3*A) → A=B := by
  unfold C19
  decide

/-- Every mixed-profile point satisfies the cubic congruence modulo 19. -/
theorem mixed_cubes_equal_mod_19 (a b c e : ZMod 19)
    (h1 : 9*a^3+c^3=8*b^3) (h2 : 4*b^3+6*e^3=2*c^3) : a^3=b^3 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hc : c^3=8*b^3-9*a^3 := by linear_combination h1
  have he6 : 6*(e^3-(2*b^3-3*a^3))=0 := by
    linear_combination 2*h1+h2
  have he : e^3=2*b^3-3*a^3 := by
    have hn : (6:ZMod 19) ≠ 0 := by decide
    exact sub_eq_zero.mp ((mul_eq_zero.mp he6).resolve_left hn)
  apply C19_sieve (a^3) (b^3) (C19_cube a) (C19_cube b)
  · rw [← hc]; exact C19_cube c
  · rw [← he]; exact C19_cube e

/-- The mixed profile forces each of 7, 13 and 19 to divide `5n+9d`. -/
theorem mixed_profile_divisibilities {n d : ℕ} (h : CubeProfile n d 9 4 1 6) :
    7 ∣ 5*n+9*d ∧ 13 ∣ 5*n+9*d ∧ 19 ∣ 5*n+9*d := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have h7 : 7 ∣ 5*n+9*d := by
    have h0q : (n:ZMod 7)=9*(a:ZMod 7)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 7)) h0
    have h1q : (n:ZMod 7)+(d:ZMod 7)=4*(b:ZMod 7)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 7)) h1
    have h2q : (n:ZMod 7)+2*(d:ZMod 7)=(c:ZMod 7)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 7)) h2
    have h3q : (n:ZMod 7)+3*(d:ZMod 7)=6*(e:ZMod 7)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 7)) h3
    have hc1 : 9*(a:ZMod 7)^3+(c:ZMod 7)^3=8*(b:ZMod 7)^3 := by
      linear_combination -h0q-h2q+2*h1q
    have hc2 : 4*(b:ZMod 7)^3+6*(e:ZMod 7)^3=2*(c:ZMod 7)^3 := by
      linear_combination -h1q-h3q+2*h2q
    have heq := mixed_cubes_equal_mod_7 (a:ZMod 7) b c e hc1 hc2
    apply (ZMod.natCast_eq_zero_iff (5*n+9*d) 7).mp
    push_cast
    have hid : 5*(n:ZMod 7)+9*(d:ZMod 7) =
        36*((b:ZMod 7)^3-(a:ZMod 7)^3) := by
      linear_combination 9*h1q-4*h0q
    rw [hid, heq]
    ring
  have h13 : 13 ∣ 5*n+9*d := by
    have h0q : (n:ZMod 13)=9*(a:ZMod 13)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 13)) h0
    have h1q : (n:ZMod 13)+(d:ZMod 13)=4*(b:ZMod 13)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 13)) h1
    have h2q : (n:ZMod 13)+2*(d:ZMod 13)=(c:ZMod 13)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 13)) h2
    have h3q : (n:ZMod 13)+3*(d:ZMod 13)=6*(e:ZMod 13)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 13)) h3
    have hc1 : 9*(a:ZMod 13)^3+(c:ZMod 13)^3=8*(b:ZMod 13)^3 := by
      linear_combination -h0q-h2q+2*h1q
    have hc2 : 4*(b:ZMod 13)^3+6*(e:ZMod 13)^3=2*(c:ZMod 13)^3 := by
      linear_combination -h1q-h3q+2*h2q
    have heq := mixed_cubes_equal_mod_13 (a:ZMod 13) b c e hc1 hc2
    apply (ZMod.natCast_eq_zero_iff (5*n+9*d) 13).mp
    push_cast
    have hid : 5*(n:ZMod 13)+9*(d:ZMod 13) =
        36*((b:ZMod 13)^3-(a:ZMod 13)^3) := by
      linear_combination 9*h1q-4*h0q
    rw [hid, heq]
    ring
  have h19 : 19 ∣ 5*n+9*d := by
    have h0q : (n:ZMod 19)=9*(a:ZMod 19)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 19)) h0
    have h1q : (n:ZMod 19)+(d:ZMod 19)=4*(b:ZMod 19)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 19)) h1
    have h2q : (n:ZMod 19)+2*(d:ZMod 19)=(c:ZMod 19)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 19)) h2
    have h3q : (n:ZMod 19)+3*(d:ZMod 19)=6*(e:ZMod 19)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 19)) h3
    have hc1 : 9*(a:ZMod 19)^3+(c:ZMod 19)^3=8*(b:ZMod 19)^3 := by
      linear_combination -h0q-h2q+2*h1q
    have hc2 : 4*(b:ZMod 19)^3+6*(e:ZMod 19)^3=2*(c:ZMod 19)^3 := by
      linear_combination -h1q-h3q+2*h2q
    have heq := mixed_cubes_equal_mod_19 (a:ZMod 19) b c e hc1 hc2
    apply (ZMod.natCast_eq_zero_iff (5*n+9*d) 19).mp
    push_cast
    have hid : 5*(n:ZMod 19)+9*(d:ZMod 19) =
        36*((b:ZMod 19)^3-(a:ZMod 19)^3) := by
      linear_combination 9*h1q-4*h0q
    rw [hid, heq]
    ring
  exact ⟨h7,h13,h19⟩

/-- The three auxiliary congruences combine to the modulus 1729. -/
theorem mixed_profile_divisible_1729 {n d : ℕ} (h : CubeProfile n d 9 4 1 6) :
    1729 ∣ 5*n+9*d := by
  obtain ⟨h7,h13,h19⟩ := mixed_profile_divisibilities h
  have h91 : 91 ∣ 5*n+9*d := by
    have hc : Nat.Coprime 7 13 := by decide
    simpa using hc.mul_dvd_of_dvd_of_dvd h7 h13
  have hc : Nat.Coprime 91 19 := by decide
  simpa using hc.mul_dvd_of_dvd_of_dvd h91 h19

/-- The reversed mixed profile forces the reflected linear form to be a
multiple of 1729. -/
theorem reversed_mixed_profile_divisible_1729 {n d : ℕ}
    (h : CubeProfile n d 6 1 4 9) : 1729 ∣ 5*n+6*d := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have h7 : 7 ∣ 5*n+6*d := by
    have h0q : (n:ZMod 7)=6*(a:ZMod 7)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 7)) h0
    have h1q : (n:ZMod 7)+(d:ZMod 7)=(b:ZMod 7)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 7)) h1
    have h2q : (n:ZMod 7)+2*(d:ZMod 7)=4*(c:ZMod 7)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 7)) h2
    have h3q : (n:ZMod 7)+3*(d:ZMod 7)=9*(e:ZMod 7)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 7)) h3
    have hc1 : 9*(e:ZMod 7)^3+(b:ZMod 7)^3=8*(c:ZMod 7)^3 := by
      linear_combination -h3q-h1q+2*h2q
    have hc2 : 4*(c:ZMod 7)^3+6*(a:ZMod 7)^3=2*(b:ZMod 7)^3 := by
      linear_combination -h2q-h0q+2*h1q
    have heq := mixed_cubes_equal_mod_7 (e:ZMod 7) c b a hc1 hc2
    apply (ZMod.natCast_eq_zero_iff (5*n+6*d) 7).mp
    push_cast
    have hid : 5*(n:ZMod 7)+6*(d:ZMod 7) =
        36*((c:ZMod 7)^3-(e:ZMod 7)^3) := by
      linear_combination 9*h2q-4*h3q
    rw [hid, heq]
    ring
  have h13 : 13 ∣ 5*n+6*d := by
    have h0q : (n:ZMod 13)=6*(a:ZMod 13)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 13)) h0
    have h1q : (n:ZMod 13)+(d:ZMod 13)=(b:ZMod 13)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 13)) h1
    have h2q : (n:ZMod 13)+2*(d:ZMod 13)=4*(c:ZMod 13)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 13)) h2
    have h3q : (n:ZMod 13)+3*(d:ZMod 13)=9*(e:ZMod 13)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 13)) h3
    have hc1 : 9*(e:ZMod 13)^3+(b:ZMod 13)^3=8*(c:ZMod 13)^3 := by
      linear_combination -h3q-h1q+2*h2q
    have hc2 : 4*(c:ZMod 13)^3+6*(a:ZMod 13)^3=2*(b:ZMod 13)^3 := by
      linear_combination -h2q-h0q+2*h1q
    have heq := mixed_cubes_equal_mod_13 (e:ZMod 13) c b a hc1 hc2
    apply (ZMod.natCast_eq_zero_iff (5*n+6*d) 13).mp
    push_cast
    have hid : 5*(n:ZMod 13)+6*(d:ZMod 13) =
        36*((c:ZMod 13)^3-(e:ZMod 13)^3) := by
      linear_combination 9*h2q-4*h3q
    rw [hid, heq]
    ring
  have h19 : 19 ∣ 5*n+6*d := by
    have h0q : (n:ZMod 19)=6*(a:ZMod 19)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 19)) h0
    have h1q : (n:ZMod 19)+(d:ZMod 19)=(b:ZMod 19)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 19)) h1
    have h2q : (n:ZMod 19)+2*(d:ZMod 19)=4*(c:ZMod 19)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 19)) h2
    have h3q : (n:ZMod 19)+3*(d:ZMod 19)=9*(e:ZMod 19)^3 := by
      simpa using congrArg (fun t : ℕ => (t:ZMod 19)) h3
    have hc1 : 9*(e:ZMod 19)^3+(b:ZMod 19)^3=8*(c:ZMod 19)^3 := by
      linear_combination -h3q-h1q+2*h2q
    have hc2 : 4*(c:ZMod 19)^3+6*(a:ZMod 19)^3=2*(b:ZMod 19)^3 := by
      linear_combination -h2q-h0q+2*h1q
    have heq := mixed_cubes_equal_mod_19 (e:ZMod 19) c b a hc1 hc2
    apply (ZMod.natCast_eq_zero_iff (5*n+6*d) 19).mp
    push_cast
    have hid : 5*(n:ZMod 19)+6*(d:ZMod 19) =
        36*((c:ZMod 19)^3-(e:ZMod 19)^3) := by
      linear_combination 9*h2q-4*h3q
    rw [hid, heq]
    ring
  have h91 : 91 ∣ 5*n+6*d := by
    have hc : Nat.Coprime 7 13 := by decide
    simpa using hc.mul_dvd_of_dvd_of_dvd h7 h13
  have hc : Nat.Coprime 91 19 := by decide
  simpa using hc.mul_dvd_of_dvd_of_dvd h91 h19

/-- The linear form is also divisible by 36, directly from the two
adjacent cubic-class equations. -/
theorem mixed_profile_divisible_36 {n d : ℕ} (h : CubeProfile n d 9 4 1 6) :
    36 ∣ 5*n+9*d := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have heq : 5*n+9*d+36*a^3=36*b^3 := by nlinarith only [h0,h1]
  have hsum : 36 ∣ 5*n+9*d+36*a^3 := by
    rw [heq]
    exact dvd_mul_right 36 (b^3)
  exact (Nat.dvd_add_iff_left (dvd_mul_right 36 (a^3))).mpr hsum

/-- Reflected version of the elementary factor 36. -/
theorem reversed_mixed_profile_divisible_36 {n d : ℕ} (h : CubeProfile n d 6 1 4 9) :
    36 ∣ 5*n+6*d := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have heq : 5*n+6*d+36*e^3=36*c^3 := by nlinarith only [h2,h3]
  have hsum : 36 ∣ 5*n+6*d+36*e^3 := by
    rw [heq]
    exact dvd_mul_right 36 (c^3)
  exact (Nat.dvd_add_iff_left (dvd_mul_right 36 (e^3))).mpr hsum

/-- The local-prime and divisibility restrictions combine to 62244. -/
theorem mixed_profile_divisible_62244 {n d : ℕ} (h : CubeProfile n d 9 4 1 6) :
    62244 ∣ 5*n+9*d := by
  have hc : Nat.Coprime 36 1729 := by decide
  simpa using hc.mul_dvd_of_dvd_of_dvd (mixed_profile_divisible_36 h)
    (mixed_profile_divisible_1729 h)

/-- The reflected modulus 62244. -/
theorem reversed_mixed_profile_divisible_62244 {n d : ℕ} (h : CubeProfile n d 6 1 4 9) :
    62244 ∣ 5*n+6*d := by
  have hc : Nat.Coprime 36 1729 := by decide
  simpa using hc.mul_dvd_of_dvd_of_dvd (reversed_mixed_profile_divisible_36 h)
    (reversed_mixed_profile_divisible_1729 h)

/-- The auxiliary primes yield a concrete size bound in the mixed case. -/
theorem mixed_profile_lower_bound {n d : ℕ} (hn : 0 < n)
    (h : CubeProfile n d 9 4 1 6) : 62244 ≤ 5*n+9*d :=
  Nat.le_of_dvd (by omega) (mixed_profile_divisible_62244 h)

/-- The reflected size bound. -/
theorem reversed_mixed_profile_lower_bound {n d : ℕ} (hn : 0 < n)
    (h : CubeProfile n d 6 1 4 9) : 62244 ≤ 5*n+6*d :=
  Nat.le_of_dvd (by omega) (reversed_mixed_profile_divisible_62244 h)

private def red3_9 : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)

set_option maxHeartbeats 0 in
private lemma three_sum_cube_residue : ∀ x y z : ZMod 9,
    x^3+y^3=3*z^3 → red3_9 z=0 := by
  unfold red3_9
  decide

private lemma seven_sum_cube_residue : ∀ x y z : ZMod 7,
    x^3+y^3=3*z^3 → z=0 := by decide

/-- The same cubic equation also forces the third integer to be divisible
by 7; this is a local necessary condition, not a global obstruction. -/
theorem seven_divides_z_of_sum_of_cubes (x y z : ℤ)
    (h : x^3+y^3=3*z^3) : (7:ℤ) ∣ z := by
  have heq : (x:ZMod 7)^3+(y:ZMod 7)^3=3*(z:ZMod 7)^3 := by
    simpa using congrArg (fun t : ℤ => (t:ZMod 7)) h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 7).mp (seven_sum_cube_residue _ _ _ heq)

/-- A classical necessary condition for `x³+y³=3z³`: the third
integer is divisible by 3. This local lemma alone is not a descent. -/
theorem three_divides_z_of_sum_of_cubes (x y z : ℤ)
    (h : x^3+y^3=3*z^3) : (3:ℤ) ∣ z := by
  have heq : (x:ZMod 9)^3+(y:ZMod 9)^3=3*(z:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℤ => (t:ZMod 9)) h
  have hz : red3_9 (z:ZMod 9)=0 := three_sum_cube_residue _ _ _ heq
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp
  simpa [red3_9] using hz

set_option maxHeartbeats 0 in
private lemma cube_difference_twenty_four_residue : ∀ a b e : ZMod 9,
    b^3=e^3+24*a^3 → red3_9 a=0 := by
  unfold red3_9
  decide

private lemma cube_difference_twenty_four_seven : ∀ a b e : ZMod 7,
    b^3=e^3+24*a^3 → a=0 := by decide

/-- The 3- and 7-adic tests force a common-profile endpoint to be
divisible by `36*21³ = 333396`. -/
theorem common_profile_divisible_333396 {n d : ℕ}
    (h : CubeProfile n d 36 1 2 3) : 333396 ∣ n := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have heq : b^3=e^3+24*a^3 := by nlinarith only [h0,h1,h3]
  have heq9 : (b:ZMod 9)^3=(e:ZMod 9)^3+24*(a:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) heq
  have ha9 := cube_difference_twenty_four_residue (a:ZMod 9) b e heq9
  have ha3 : 3 ∣ a := (ZMod.natCast_eq_zero_iff a 3).mp (by simpa [red3_9] using ha9)
  have heq7 : (b:ZMod 7)^3=(e:ZMod 7)^3+24*(a:ZMod 7)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 7)) heq
  have ha7 : 7 ∣ a := (ZMod.natCast_eq_zero_iff a 7).mp
    (cube_difference_twenty_four_seven (a:ZMod 7) b e heq7)
  have ha21 : 21 ∣ a := by
    have hc : Nat.Coprime 3 7 := by decide
    simpa using hc.mul_dvd_of_dvd_of_dvd ha3 ha7
  obtain ⟨u,hu⟩ := ha21
  rw [hu] at h0
  refine ⟨u^3, ?_⟩
  calc
    n = 36*(21*u)^3 := h0
    _ = 333396*u^3 := by ring

/-- Reflection of the common-profile divisibility. -/
theorem reversed_common_profile_divisible_333396 {n d : ℕ}
    (h : CubeProfile n d 3 2 1 36) : 333396 ∣ n+3*d := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have heq : c^3=a^3+24*e^3 := by nlinarith only [h0,h2,h3]
  have heq9 : (c:ZMod 9)^3=(a:ZMod 9)^3+24*(e:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) heq
  have he9 := cube_difference_twenty_four_residue (e:ZMod 9) c a heq9
  have he3 : 3 ∣ e := (ZMod.natCast_eq_zero_iff e 3).mp (by simpa [red3_9] using he9)
  have heq7 : (c:ZMod 7)^3=(a:ZMod 7)^3+24*(e:ZMod 7)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 7)) heq
  have he7 : 7 ∣ e := (ZMod.natCast_eq_zero_iff e 7).mp
    (cube_difference_twenty_four_seven (e:ZMod 7) c a heq7)
  have he21 : 21 ∣ e := by
    have hc : Nat.Coprime 3 7 := by decide
    simpa using hc.mul_dvd_of_dvd_of_dvd he3 he7
  obtain ⟨u,hu⟩ := he21
  rw [hu] at h3
  refine ⟨u^3, ?_⟩
  calc
    n+3*d = 36*(21*u)^3 := h3
    _ = 333396*u^3 := by ring

/-- Weaker commonly useful forms of the preceding divisibilities. -/
theorem common_profile_divisible_972 {n d : ℕ}
    (h : CubeProfile n d 36 1 2 3) : 972 ∣ n :=
  dvd_trans (by decide : 972 ∣ 333396) (common_profile_divisible_333396 h)

theorem reversed_common_profile_divisible_972 {n d : ℕ}
    (h : CubeProfile n d 3 2 1 36) : 972 ∣ n+3*d :=
  dvd_trans (by decide : 972 ∣ 333396) (reversed_common_profile_divisible_333396 h)

set_option maxHeartbeats 0 in
private lemma mixed_leading_root_unit_residue : ∀ a b e : ZMod 9,
    red3_9 b ≠ 0 → 2*b^3=e^3+3*a^3 → red3_9 a ≠ 0 := by
  unfold red3_9
  decide

/-- In a primitive mixed profile the first cubic root is a 3-adic unit;
the high-valuation endpoint therefore has exact valuation two. -/
theorem mixed_profile_exact_three_valuation {n d : ℕ} (hn : 0 < n)
    (hcop : n.Coprime d) (h : CubeProfile n d 9 4 1 6) :
    padicValNat 3 n = 2 := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have hn3 : 3 ∣ n := by rw [h0]; exact ⟨3*a^3,by ring⟩
  have hd3 : ¬ 3 ∣ d := by
    intro hh
    have hh' : 3 ∣ n.gcd d := Nat.dvd_gcd hn3 hh
    rw [hcop.gcd_eq_one] at hh'
    norm_num at hh'
  have hb3 : ¬ 3 ∣ b := by
    intro hh
    have hterm : 3 ∣ n+d := by
      rw [h1]
      exact dvd_mul_of_dvd_right (dvd_pow hh (by decide)) _
    apply hd3
    omega
  have heq : 2*b^3=e^3+3*a^3 := by nlinarith only [h0,h1,h3]
  have heq9 : 2*(b:ZMod 9)^3=(e:ZMod 9)^3+3*(a:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) heq
  have hb9 : red3_9 (b:ZMod 9) ≠ 0 := by
    simpa [red3_9] using mt (ZMod.natCast_eq_zero_iff b 3).mp hb3
  have ha9 := mixed_leading_root_unit_residue (a:ZMod 9) b e hb9 heq9
  have ha3 : ¬ 3 ∣ a := by
    intro hh
    apply ha9
    simpa [red3_9] using (ZMod.natCast_eq_zero_iff a 3).mpr hh
  have ha0 : a ≠ 0 := by
    intro hh
    exact hn.ne' (by simpa [hh] using h0)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [h0, padicValNat.mul (by decide : 9 ≠ 0) (pow_ne_zero 3 ha0),
    padicValNat.pow, padicValNat.eq_zero_of_not_dvd ha3]
  change padicValNat 3 (3^2) = 2
  exact padicValNat.prime_pow (p := 3) 2

/-- The reflected mixed profile has the same exact 3-adic valuation at
its last endpoint. -/
theorem reversed_mixed_profile_exact_three_valuation {n d : ℕ} (hn : 0 < n)
    (hcop : n.Coprime d) (h : CubeProfile n d 6 1 4 9) :
    padicValNat 3 (n+3*d) = 2 := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have hn3 : 3 ∣ n := by rw [h0]; exact ⟨2*a^3,by ring⟩
  have hd3 : ¬ 3 ∣ d := by
    intro hh
    have hh' : 3 ∣ n.gcd d := Nat.dvd_gcd hn3 hh
    rw [hcop.gcd_eq_one] at hh'
    norm_num at hh'
  have hc3 : ¬ 3 ∣ c := by
    intro hh
    have hterm : 3 ∣ n+2*d := by
      rw [h2]
      exact dvd_mul_of_dvd_right (dvd_pow hh (by decide)) _
    apply hd3
    omega
  have heq : 2*c^3=a^3+3*e^3 := by nlinarith only [h0,h2,h3]
  have heq9 : 2*(c:ZMod 9)^3=(a:ZMod 9)^3+3*(e:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) heq
  have hc9 : red3_9 (c:ZMod 9) ≠ 0 := by
    simpa [red3_9] using mt (ZMod.natCast_eq_zero_iff c 3).mp hc3
  have he9 := mixed_leading_root_unit_residue (e:ZMod 9) c a hc9 heq9
  have he3 : ¬ 3 ∣ e := by
    intro hh
    apply he9
    simpa [red3_9] using (ZMod.natCast_eq_zero_iff e 3).mpr hh
  have he0 : e ≠ 0 := by
    intro hh
    have hzero : n+3*d=0 := by simpa [hh] using h3
    exact hn.ne' (by omega)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [h3, padicValNat.mul (by decide : 9 ≠ 0) (pow_ne_zero 3 he0),
    padicValNat.pow, padicValNat.eq_zero_of_not_dvd he3]
  change padicValNat 3 (3^2) = 2
  exact padicValNat.prime_pow (p := 3) 2

/-- A hypothetical primitive perfect-power witness must satisfy the
explicit lower bound `5n+9d ≥ 62244`. -/
theorem product4_multiple_three_lower_bound {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hp : product4 n d=q^l) : 62244 ≤ 5*n+9*d := by
  rcases four_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h | h | h
  · have hb : 333396 ≤ n := Nat.le_of_dvd hn (common_profile_divisible_333396 h)
    omega
  · exact mixed_profile_lower_bound hn h
  · have hb := reversed_mixed_profile_lower_bound hn h
    omega
  · have hb : 333396 ≤ n+3*d := Nat.le_of_dvd (by omega)
      (reversed_common_profile_divisible_333396 h)
    omega

/-- This excludes every primitive positive progression below the bound,
for every exponent divisible by three. -/
theorem product4_not_multiple_three_of_small_linear_form {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hsmall : 5*n+9*d < 62244) : product4 n d ≠ q^l := by
  intro hp
  have hb := product4_multiple_three_lower_bound hn hd hcop hl hp
  omega

/-- Every hypothetical witness either has a common-anchor profile or obeys
the relevant mixed-profile congruence. -/
theorem product4_multiple_three_profile_and_congruence {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hp : product4 n d=q^l) :
    CubeProfile n d 36 1 2 3 ∨
      (CubeProfile n d 9 4 1 6 ∧ 62244 ∣ 5*n+9*d) ∨
      (CubeProfile n d 6 1 4 9 ∧ 62244 ∣ 5*n+6*d) ∨
      CubeProfile n d 3 2 1 36 := by
  rcases four_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h,mixed_profile_divisible_62244 h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h,reversed_mixed_profile_divisible_62244 h⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- In particular, no primitive positive progression ending at or below
12449 has a product whose exponent is divisible by three. -/
theorem product4_not_multiple_three_of_last_le_12449 {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hlast : n+3*d ≤ 12449) : product4 n d ≠ q^l := by
  apply product4_not_multiple_three_of_small_linear_form hn hd hcop hl
  omega

#print axioms mixed_cubes_equal_mod_7
#print axioms mixed_cubes_equal_mod_13
#print axioms mixed_cubes_equal_mod_19
#print axioms mixed_profile_divisibilities
#print axioms mixed_profile_divisible_1729
#print axioms reversed_mixed_profile_divisible_1729
#print axioms mixed_profile_divisible_36
#print axioms reversed_mixed_profile_divisible_36
#print axioms mixed_profile_divisible_62244
#print axioms reversed_mixed_profile_divisible_62244
#print axioms mixed_profile_lower_bound
#print axioms reversed_mixed_profile_lower_bound
#print axioms product4_multiple_three_profile_and_congruence
#print axioms three_divides_z_of_sum_of_cubes
#print axioms seven_divides_z_of_sum_of_cubes
#print axioms common_profile_divisible_333396
#print axioms reversed_common_profile_divisible_333396
#print axioms common_profile_divisible_972
#print axioms reversed_common_profile_divisible_972
#print axioms mixed_profile_exact_three_valuation
#print axioms reversed_mixed_profile_exact_three_valuation
#print axioms product4_multiple_three_lower_bound
#print axioms product4_not_multiple_three_of_small_linear_form
#print axioms product4_not_multiple_three_of_last_le_12449

end Erdos672FourCubicResidues
