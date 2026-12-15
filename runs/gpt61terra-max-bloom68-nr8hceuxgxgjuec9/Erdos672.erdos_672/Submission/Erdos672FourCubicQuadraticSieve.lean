import Submission.Erdos672FourCubicSquareStep
/-!
# Quadratic-character restrictions for the mixed cubic profile

Normalize the mixed equations by the nonzero interior root and enumerate one
parameter in each auxiliary prime field.  This proves quadratic-character
conditions at eleven primes, including cases where one of the two products
vanishes.  These are necessary conditions only: they do not prove the cubic
length-four theorem.  The signed point and positive finite congruence models
survive the restrictions.
-/
namespace Erdos672FourCubicQuadraticSieve
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A cube over a prime field of order `6k+1` is zero or has `(2k)`-th power 1. -/
def CubeFlag {p : ℕ} (k : ℕ) (t : ZMod p) : Prop := t^(2*k)=0 ∨ t^(2*k)=1

lemma cubeFlag_cube {p k : ℕ} [Fact p.Prime] (hpk : p=6*k+1) (hk : 0<k)
    (x : ZMod p) : CubeFlag k (x^3) := by
  unfold CubeFlag
  have he : 3*(2*k)=p-1 := by omega
  rw [←pow_mul,he]
  by_cases hx : x=0
  · left
    simp [hx, show p-1 ≠ 0 by omega]
  · exact Or.inr (ZMod.pow_card_sub_one_eq_one hx)

lemma cube_char {p k : ℕ} [Fact p.Prime] (hpk : p=6*k+1) (hk : 0<k)
    (x : ZMod p) : (x^3)^(3*k)=x^(3*k) := by
  have he : 3*(3*k)=3*k+(p-1) := by omega
  by_cases hx : x=0
  · simp [hx, show 3*k ≠ 0 by omega]
  · calc
      (x^3)^(3*k) = x^(3*k+(p-1)) := by rw [←pow_mul, he]
      _ = x^(3*k)*x^(p-1) := by rw [pow_add]
      _ = x^(3*k) := by rw [ZMod.pow_card_sub_one_eq_one hx,mul_one]

/-- Normalized one-variable tables and their point at infinity control the
quadratic characters of the two products of mixed-profile roots. -/
theorem mixed_character_from_sieves {p k : ℕ} [Fact p.Prime]
    (hpk : p=6*k+1) (hk : 0<k) (P : ZMod p → ZMod p → Prop)
    (hfinite : ∀ t : ZMod p, CubeFlag k t → CubeFlag k (8-9*t) →
      CubeFlag k (2-3*t) → P ((t*(2-3*t))^(3*k)) ((8-9*t)^(3*k)))
    (hinf : CubeFlag k (-3 : ZMod p) → P ((-3:ZMod p)^(3*k)) 0)
    (a b c e : ZMod p) (hcop : a≠0 ∨ b≠0)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    P ((a*e)^(3*k)) ((b*c)^(3*k)) := by
  by_cases hb : b=0
  · have ha : a ≠ 0 := hcop.resolve_right (fun hn => hn hb)
    have he : (e/a)^3=(-3:ZMod p) := by
      rw [div_pow]
      field_simp [ha]
      rw [hb] at h1
      linear_combination -h1
    have hF : CubeFlag k (-3 : ZMod p) := by
      rw [←he]
      exact cubeFlag_cube hpk hk (e/a)
    have hapow : (a^2)^(3*k)=1 := by
      have heq : 2*(3*k)=p-1 := by omega
      rw [←pow_mul,heq]
      exact ZMod.pow_card_sub_one_eq_one ha
    have hchar : (-3:ZMod p)^(3*k)=(a*e)^(3*k) := by
      rw [←he,cube_char hpk hk]
      have heq : e/a=(a*e)/(a^2) := by field_simp [ha]
      rw [heq,div_pow,hapow,div_one]
    have hzero : (b*c)^(3*k)=0 := by
      simp [hb,show 3*k ≠ 0 by omega]
    have h := hinf hF
    simpa [hchar,hzero] using h
  · let t : ZMod p := (a/b)^3
    have he : (e/b)^3=2-3*t := by
      dsimp [t]
      rw [div_pow]
      field_simp [hb]
      linear_combination -h1
    have hc : (c/b)^3=8-9*t := by
      dsimp [t]
      rw [div_pow]
      field_simp [hb]
      linear_combination h2
    have hflags1 : CubeFlag k t := cubeFlag_cube hpk hk (a/b)
    have hflags2 : CubeFlag k (8-9*t) := by
      rw [←hc]
      exact cubeFlag_cube hpk hk (c/b)
    have hflags3 : CubeFlag k (2-3*t) := by
      rw [←he]
      exact cubeFlag_cube hpk hk (e/b)
    have hbpow : (b^2)^(3*k)=1 := by
      have heq : 2*(3*k)=p-1 := by omega
      rw [←pow_mul,heq]
      exact ZMod.pow_card_sub_one_eq_one hb
    have hcharA : (t*(2-3*t))^(3*k)=(a*e)^(3*k) := by
      rw [←he]
      have heq : t*(e/b)^3=((a*e)/(b^2))^3 := by
        dsimp [t]
        field_simp [hb]
      rw [heq,cube_char hpk hk,div_pow,hbpow,div_one]
    have hcharB : (8-9*t)^(3*k)=(b*c)^(3*k) := by
      rw [←hc,cube_char hpk hk]
      have heq : c/b=(b*c)/(b^2) := by field_simp [hb]
      rw [heq,div_pow,hbpow,div_one]
    have hh := hfinite t hflags1 hflags2 hflags3
    simpa [hcharA,hcharB] using hh



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table7 (t : ZMod 7) :
    CubeFlag 1 t → CubeFlag 1 (8-9*t) → CubeFlag 1 (2-3*t) →
      ((t*(2-3*t))^3)= -1 ∧ ((8-9*t)^3)= -1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf7 : CubeFlag 1 (-3 : ZMod 7) →
    (fun (x y : ZMod 7) => x= -1 ∧ y= -1) ((-3:ZMod 7)^3) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table13 (t : ZMod 13) :
    CubeFlag 2 t → CubeFlag 2 (8-9*t) → CubeFlag 2 (2-3*t) →
      ((t*(2-3*t))^6)=1 ∧ ((8-9*t)^6)=1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf13 : CubeFlag 2 (-3 : ZMod 13) →
    (fun (x y : ZMod 13) => x=1 ∧ y=1) ((-3:ZMod 13)^6) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table19 (t : ZMod 19) :
    CubeFlag 3 t → CubeFlag 3 (8-9*t) → CubeFlag 3 (2-3*t) →
      ((t*(2-3*t))^9)= -1 ∧ ((8-9*t)^9)= -1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf19 : CubeFlag 3 (-3 : ZMod 19) →
    (fun (x y : ZMod 19) => x= -1 ∧ y= -1) ((-3:ZMod 19)^9) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table31 (t : ZMod 31) :
    CubeFlag 5 t → CubeFlag 5 (8-9*t) → CubeFlag 5 (2-3*t) →
      ((t*(2-3*t))^15)=0 ∨ ((t*(2-3*t))^15)= -1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf31 : CubeFlag 5 (-3 : ZMod 31) →
    (fun (x _y : ZMod 31) => x=0 ∨ x= -1) ((-3:ZMod 31)^15) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table43 (t : ZMod 43) :
    CubeFlag 7 t → CubeFlag 7 (8-9*t) → CubeFlag 7 (2-3*t) →
      ((t*(2-3*t))^21)=0 ∨ ((t*(2-3*t))^21)= -1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf43 : CubeFlag 7 (-3 : ZMod 43) →
    (fun (x _y : ZMod 43) => x=0 ∨ x= -1) ((-3:ZMod 43)^21) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table61 (t : ZMod 61) :
    CubeFlag 10 t → CubeFlag 10 (8-9*t) → CubeFlag 10 (2-3*t) →
      ((t*(2-3*t))^30)=1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf61 : CubeFlag 10 (-3 : ZMod 61) →
    (fun (x _y : ZMod 61) => x=1) ((-3:ZMod 61)^30) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table67 (t : ZMod 67) :
    CubeFlag 11 t → CubeFlag 11 (8-9*t) → CubeFlag 11 (2-3*t) →
      ((8-9*t)^33)=0 ∨ ((8-9*t)^33)= -1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf67 : CubeFlag 11 (-3 : ZMod 67) →
    (fun (_x y : ZMod 67) => y=0 ∨ y= -1) ((-3:ZMod 67)^33) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table79 (t : ZMod 79) :
    CubeFlag 13 t → CubeFlag 13 (8-9*t) → CubeFlag 13 (2-3*t) →
      ((8-9*t)^39)= -1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf79 : CubeFlag 13 (-3 : ZMod 79) →
    (fun (_x y : ZMod 79) => y= -1) ((-3:ZMod 79)^39) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table97 (t : ZMod 97) :
    CubeFlag 16 t → CubeFlag 16 (8-9*t) → CubeFlag 16 (2-3*t) →
      ((8-9*t)^48)=1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf97 : CubeFlag 16 (-3 : ZMod 97) →
    (fun (_x y : ZMod 97) => y=1) ((-3:ZMod 97)^48) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table109 (t : ZMod 109) :
    CubeFlag 18 t → CubeFlag 18 (8-9*t) → CubeFlag 18 (2-3*t) →
      ((t*(2-3*t))^54)=0 ∨ ((t*(2-3*t))^54)=1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf109 : CubeFlag 18 (-3 : ZMod 109) →
    (fun (x _y : ZMod 109) => x=0 ∨ x=1) ((-3:ZMod 109)^54) 0 := by
  unfold CubeFlag
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table229 (t : ZMod 229) :
    CubeFlag 38 t → CubeFlag 38 (8-9*t) → CubeFlag 38 (2-3*t) →
      ((t*(2-3*t))^114)=0 ∨ ((t*(2-3*t))^114)=1 := by
  revert t
  unfold CubeFlag
  decide

private theorem inf229 : CubeFlag 38 (-3 : ZMod 229) →
    (fun (x _y : ZMod 229) => x=0 ∨ x=1) ((-3:ZMod 229)^114) 0 := by
  unfold CubeFlag
  decide

private theorem coprime_root_disjunction {p : ℕ} (hp : p.Prime) (a b c e : ℕ)
    (hcop : (a*e).Coprime (b*c)) : (a:ZMod p) ≠ 0 ∨ (b:ZMod p) ≠ 0 := by
  by_contra! hh
  have hpa : p∣a := (ZMod.natCast_eq_zero_iff a p).mp hh.1
  have hpb : p∣b := (ZMod.natCast_eq_zero_iff b p).mp hh.2
  have hpae : p∣a*e := dvd_mul_of_dvd_left hpa e
  have hpbc : p∣b*c := dvd_mul_of_dvd_left hpb c
  have hp1 : p∣1 := by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hpae hpbc
  exact hp.not_dvd_one hp1

/-- Every primitive mixed-root solution has the following quadratic-character
restrictions.  Exponent `(p-1)/2` represents the quadratic character, with
zero included where a factor may be divisible by `p`. -/
theorem mixed_quotient_characters (a b c e : ℕ)
    (hcop : (a*e).Coprime (b*c))
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    ((a*e:ZMod 7)^3= -1 ∧ (b*c:ZMod 7)^3= -1) ∧
    ((a*e:ZMod 13)^6=1 ∧ (b*c:ZMod 13)^6=1) ∧
    ((a*e:ZMod 19)^9= -1 ∧ (b*c:ZMod 19)^9= -1) ∧
    ((a*e:ZMod 31)^15=0 ∨ (a*e:ZMod 31)^15= -1) ∧
    ((a*e:ZMod 43)^21=0 ∨ (a*e:ZMod 43)^21= -1) ∧
    ((a*e:ZMod 61)^30=1) ∧
    ((b*c:ZMod 67)^33=0 ∨ (b*c:ZMod 67)^33= -1) ∧
    ((b*c:ZMod 79)^39= -1) ∧
    ((b*c:ZMod 97)^48=1) ∧
    ((a*e:ZMod 109)^54=0 ∨ (a*e:ZMod 109)^54=1) ∧
    ((a*e:ZMod 229)^114=0 ∨ (a*e:ZMod 229)^114=1) := by
  have hrel1 (p : ℕ) : 2*(b:ZMod p)^3=(e:ZMod p)^3+3*(a:ZMod p)^3 := by
    simpa using congrArg (fun n : ℕ => (n:ZMod p)) h1
  have hrel2 (p : ℕ) : 9*(a:ZMod p)^3+(c:ZMod p)^3=8*(b:ZMod p)^3 := by
    simpa using congrArg (fun n : ℕ => (n:ZMod p)) h2
  have h7 : (a*e:ZMod 7)^3= -1 ∧ (b*c:ZMod 7)^3= -1 := by
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=7) (k:=1) (by decide) (by decide)
      (fun (x y : ZMod 7) => x= -1 ∧ y= -1) table7 inf7
      (a:ZMod 7) (b:ZMod 7) (c:ZMod 7) (e:ZMod 7)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 7) (hrel2 7)
    simpa only [Nat.cast_mul] using hh
  have h13 : (a*e:ZMod 13)^6=1 ∧ (b*c:ZMod 13)^6=1 := by
    let : Fact (Nat.Prime 13) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=13) (k:=2) (by decide) (by decide)
      (fun (x y : ZMod 13) => x=1 ∧ y=1) table13 inf13
      (a:ZMod 13) (b:ZMod 13) (c:ZMod 13) (e:ZMod 13)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 13) (hrel2 13)
    simpa only [Nat.cast_mul] using hh
  have h19 : (a*e:ZMod 19)^9= -1 ∧ (b*c:ZMod 19)^9= -1 := by
    let : Fact (Nat.Prime 19) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=19) (k:=3) (by decide) (by decide)
      (fun (x y : ZMod 19) => x= -1 ∧ y= -1) table19 inf19
      (a:ZMod 19) (b:ZMod 19) (c:ZMod 19) (e:ZMod 19)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 19) (hrel2 19)
    simpa only [Nat.cast_mul] using hh
  have h31 : (a*e:ZMod 31)^15=0 ∨ (a*e:ZMod 31)^15= -1 := by
    let : Fact (Nat.Prime 31) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=31) (k:=5) (by decide) (by decide)
      (fun (x _y : ZMod 31) => x=0 ∨ x= -1) table31 inf31
      (a:ZMod 31) (b:ZMod 31) (c:ZMod 31) (e:ZMod 31)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 31) (hrel2 31)
    simpa only [Nat.cast_mul] using hh
  have h43 : (a*e:ZMod 43)^21=0 ∨ (a*e:ZMod 43)^21= -1 := by
    let : Fact (Nat.Prime 43) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=43) (k:=7) (by decide) (by decide)
      (fun (x _y : ZMod 43) => x=0 ∨ x= -1) table43 inf43
      (a:ZMod 43) (b:ZMod 43) (c:ZMod 43) (e:ZMod 43)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 43) (hrel2 43)
    simpa only [Nat.cast_mul] using hh
  have h61 : (a*e:ZMod 61)^30=1 := by
    let : Fact (Nat.Prime 61) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=61) (k:=10) (by decide) (by decide)
      (fun (x _y : ZMod 61) => x=1) table61 inf61
      (a:ZMod 61) (b:ZMod 61) (c:ZMod 61) (e:ZMod 61)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 61) (hrel2 61)
    simpa only [Nat.cast_mul] using hh
  have h67 : (b*c:ZMod 67)^33=0 ∨ (b*c:ZMod 67)^33= -1 := by
    let : Fact (Nat.Prime 67) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=67) (k:=11) (by decide) (by decide)
      (fun (_x y : ZMod 67) => y=0 ∨ y= -1) table67 inf67
      (a:ZMod 67) (b:ZMod 67) (c:ZMod 67) (e:ZMod 67)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 67) (hrel2 67)
    simpa only [Nat.cast_mul] using hh
  have h79 : (b*c:ZMod 79)^39= -1 := by
    let : Fact (Nat.Prime 79) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=79) (k:=13) (by decide) (by decide)
      (fun (_x y : ZMod 79) => y= -1) table79 inf79
      (a:ZMod 79) (b:ZMod 79) (c:ZMod 79) (e:ZMod 79)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 79) (hrel2 79)
    simpa only [Nat.cast_mul] using hh
  have h97 : (b*c:ZMod 97)^48=1 := by
    let : Fact (Nat.Prime 97) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=97) (k:=16) (by decide) (by decide)
      (fun (_x y : ZMod 97) => y=1) table97 inf97
      (a:ZMod 97) (b:ZMod 97) (c:ZMod 97) (e:ZMod 97)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 97) (hrel2 97)
    simpa only [Nat.cast_mul] using hh
  have h109 : (a*e:ZMod 109)^54=0 ∨ (a*e:ZMod 109)^54=1 := by
    let : Fact (Nat.Prime 109) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=109) (k:=18) (by decide) (by decide)
      (fun (x _y : ZMod 109) => x=0 ∨ x=1) table109 inf109
      (a:ZMod 109) (b:ZMod 109) (c:ZMod 109) (e:ZMod 109)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 109) (hrel2 109)
    simpa only [Nat.cast_mul] using hh
  have h229 : (a*e:ZMod 229)^114=0 ∨ (a*e:ZMod 229)^114=1 := by
    let : Fact (Nat.Prime 229) := ⟨by decide⟩
    have hh := mixed_character_from_sieves (p:=229) (k:=38) (by decide) (by decide)
      (fun (x _y : ZMod 229) => x=0 ∨ x=1) table229 inf229
      (a:ZMod 229) (b:ZMod 229) (c:ZMod 229) (e:ZMod 229)
      (coprime_root_disjunction (by decide) a b c e hcop) (hrel1 229) (hrel2 229)
    simpa only [Nat.cast_mul] using hh
  exact ⟨h7,h13,h19,h31,h43,h61,h67,h79,h97,h109,h229⟩

#print axioms cubeFlag_cube
#print axioms cube_char
#print axioms mixed_character_from_sieves
#print axioms mixed_quotient_characters
end Erdos672FourCubicQuadraticSieve
