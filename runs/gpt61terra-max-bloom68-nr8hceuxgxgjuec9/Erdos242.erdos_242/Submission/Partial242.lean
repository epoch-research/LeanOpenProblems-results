import Mathlib

/-!
Independent partial results on Erdős problem 242. This file does not import
`Submission.Spec`, assumes neither admitted declaration there, and does not
claim a proof of the full conjecture.
-/

namespace Erdos242Independent

theorem param_identity (n r d k : ℚ) (hn : n ≠ 0) (hr : r ≠ 0)
    (hx : r * k - d ≠ 0) (h : n = (4 * r - 1) * k - 4 * d) :
    4 / n = 1 / (r * k - d) + 1 / (n * r) + d / (n * r * (r * k - d)) := by
  field_simp
  linear_combination -r * h



theorem prime_no_repeats (p a b : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    (ha : 0 < a) (hb : 0 < b)
    (h : (4 / p : ℚ) = 2 / a + 1 / b) : False := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hnat : 4*a*b = p*(2*b+a) := by
    have hq : (4:ℚ)*(a:ℚ)*(b:ℚ) = (p:ℚ)*(2*(b:ℚ)+(a:ℚ)) := by
      field_simp at h
      linarith
    exact_mod_cast hq
  have hpa : p ≤ 2*a := by
    by_contra hc
    have hle : 2*a ≤ p := by omega
    have hm := Nat.mul_le_mul_right b hle
    have hprod : 0 < p*a := Nat.mul_pos hp.pos ha
    nlinarith
  have hpb : p ≤ 4*b := by
    by_contra hc
    have hle : 4*b ≤ p := by omega
    have hm := Nat.mul_le_mul_left a hle
    have hprod : 0 < p*b := Nat.mul_pos hp.pos hb
    nlinarith
  have hnatZ : (4:ℤ)*(a:ℤ)*(b:ℤ) = (p:ℤ)*(2*(b:ℤ)+(a:ℤ)) := by exact_mod_cast hnat
  have hfactorZ : (2*(a:ℤ)-(p:ℤ))*(4*(b:ℤ)-(p:ℤ)) = (p:ℤ)^2 := by nlinarith [hnatZ]
  let u : ℕ := 2*a-p
  let v : ℕ := 4*b-p
  have hu : (u:ℤ) = 2*(a:ℤ)-(p:ℤ) := by dsimp [u]; rw [Nat.cast_sub hpa]; push_cast; ring
  have hv : (v:ℤ) = 4*(b:ℤ)-(p:ℤ) := by dsimp [v]; rw [Nat.cast_sub hpb]; push_cast; ring
  have hfactor : u*v = p^2 := by
    have hz : (u:ℤ)*(v:ℤ)=(p:ℤ)^2 := by rw [hu,hv]; exact hfactorZ
    exact_mod_cast hz
  have hdiv : v ∣ p^2 := by use u; nlinarith [hfactor]
  obtain ⟨j,hj,hvpow⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hvmod : v%4=3 := by
    have hvp : v+p=4*b := by dsimp [v]; omega
    omega
  have hpows : ∀ j ≤ 2, (p^j)%4=1 := by
    intro j hj
    interval_cases j
    · norm_num
    · simpa using hp4
    · simp [pow_two, Nat.mul_mod, hp4]
  have : v%4=1 := by rw [hvpow]; exact hpows j hj
  omega

/-- A constructive family with two denominators divisible by n. -/
theorem parametric_witness (n r d k : ℕ) (hr : 0 < r) (hd : 0 < d)
    (hdiv : d ∣ r*r) (hnlarge : 4*d < n)
    (h : n + 4*d + k = 4*r*k) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hdx0 : 2*d < r*k := by nlinarith
  let x : ℕ := r*k-d
  have hx_eq : x+d = r*k := by dsimp [x]; omega
  have hx0 : 0 < x := by dsimp [x]; omega
  have hdx : d < x := by dsimp [x]; omega
  have hx_mul : r*x + r*d = r*r*k := by
    calc
      r*x + r*d = r*(x+d) := by ring
      _ = r*(r*k) := by rw [hx_eq]
      _ = r*r*k := by ring
  have hdvd : d ∣ r*x := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left d r)).mpr
    rw [hx_mul]
    exact dvd_mul_of_dvd_left hdiv k
  let s : ℕ := r*x/d
  have hds : d*s = r*x := by dsimp [s]; exact Nat.mul_div_cancel' hdvd
  have hs : 0 < s := by
    dsimp [s]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hr hx0) hdvd) hd
  have hrs : r < s := by
    have hh := Nat.mul_lt_mul_of_pos_left hdx hr
    rw [← hds] at hh
    apply Nat.lt_of_mul_lt_mul_left
    simpa only [Nat.mul_comm] using hh
  have hn_x : n+k=4*x := by nlinarith [hx_eq]
  have hk_le : k ≤ r*k := Nat.le_mul_of_pos_left k hr
  have hk_lt : k < 2*x := by omega
  have hx_lt_n : x<n := by omega
  have hn0 : 0 < n := by omega
  have hx_lt_nr : x < n*r := lt_of_lt_of_le hx_lt_n (Nat.le_mul_of_pos_right n hr)
  refine ⟨x,n*r,n*s, by omega, hx_lt_nr, Nat.mul_lt_mul_of_pos_left hrs hn0, ?_⟩
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn0)
  have hrq : (r:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hxq : (x:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx0)
  have hsq : (s:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  have hxcast : (x:ℚ) = (r:ℚ)*(k:ℚ)-(d:ℚ) := by
    have hh : (x:ℚ)+(d:ℚ)=(r:ℚ)*(k:ℚ) := by exact_mod_cast hx_eq
    linarith
  have hparam : (n:ℚ) = (4*(r:ℚ)-1)*(k:ℚ)-4*(d:ℚ) := by
    have hh : (n:ℚ)+4*(d:ℚ)+(k:ℚ)=4*(r:ℚ)*(k:ℚ) := by exact_mod_cast h
    linarith
  have hsd : (d:ℚ)*(s:ℚ)=(r:ℚ)*(x:ℚ) := by exact_mod_cast hds
  have hterm : (d:ℚ)/((n:ℚ)*(r:ℚ)*(x:ℚ)) = 1/((n:ℚ)*(s:ℚ)) := by
    field_simp
    linear_combination hsd
  have hmain := param_identity (n:ℚ) (r:ℚ) (d:ℚ) (k:ℚ) hnq hrq (by rw [← hxcast]; exact hxq) hparam
  rw [← hxcast, hterm] at hmain
  push_cast
  exact hmain


/-- Divisibility form of the constructive family. -/
theorem parametric_witness_mod (n r d : ℕ) (hr : 0 < r) (hd : 0 < d)
    (hdiv : d ∣ r*r) (hnlarge : 4*d < n)
    (hmod : (4*r-1) ∣ (n+4*d)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨k,hk⟩ := hmod
  have hmr : (4*r-1)+1 = 4*r := by omega
  have hmulk : (4*r-1)*k+k=4*r*k := by
    calc
      (4*r-1)*k+k = ((4*r-1)+1)*k := by ring
      _ = 4*r*k := by rw [hmr]
  apply parametric_witness n r d k hr hd hdiv hnlarge
  omega

#print axioms parametric_witness_mod

#print axioms parametric_witness

/-- Multiplying the numerator parameter and all denominators by a positive integer preserves a witness. -/
theorem scale_witness (n t : ℕ) (ht : 0 < t)
    (h : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / ((n*t : ℕ) : ℚ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨x,y,z,hx,hxy,hyz,heq⟩ := h
  refine ⟨x*t,y*t,z*t, ?_, Nat.mul_lt_mul_of_pos_right hxy ht,
    Nat.mul_lt_mul_of_pos_right hyz ht, ?_⟩
  · have hx' : 0 < x := by omega
    exact Nat.mul_pos hx' ht
  · push_cast
    simpa only [div_mul_eq_div_div, add_div] using
      congrArg (fun q : ℚ => q / (t : ℚ)) heq

#print axioms scale_witness

/-- All even n ≥ 4 satisfy the conjecture, with distinct positive denominators. -/
theorem even_case (k : ℕ) (hk : 2 ≤ k) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / ((2*k : ℕ) : ℚ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨k, k + 1, k * (k + 1), ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · nlinarith
  · have hk0 : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    have hk10 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring


/-- All n congruent to 3 modulo 4 satisfy the statement. -/
theorem three_mod_four_case (k : ℕ) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / ((4*k+3 : ℕ) : ℚ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  let b : ℕ := (4*k+3)*(k+1)
  have hb : 2 ≤ b := by dsimp [b]; nlinarith
  refine ⟨k+1, b+1, b*(b+1), ?_, ?_, ?_, ?_⟩
  · omega
  · dsimp [b]; nlinarith
  · nlinarith
  · dsimp [b]
    push_cast
    have h₁ : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
    have h₂ : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h₃ : ((4 * (k : ℚ) + 3) * ((k : ℚ) + 1) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- All n > 2 congruent to 2 modulo 3 satisfy the statement. -/
theorem two_mod_three_case (k : ℕ) (hk : 1 ≤ k) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / ((3*k+2 : ℕ) : ℚ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨k+1, 3*k+2, (3*k+2)*(k+1), ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · nlinarith
  · push_cast
    have h₁ : (3 * (k : ℚ) + 2) ≠ 0 := by positivity
    have h₂ : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring


/-- All n congruent to 5 modulo 8 satisfy the statement. -/
theorem five_mod_eight_case (k : ℕ) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / ((8*k+5 : ℕ) : ℚ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨2*k+2, (8*k+5)*(k+1), (8*k+5)*(2*k+2), ?_, ?_, ?_, ?_⟩
  · omega
  · nlinarith
  · nlinarith
  · push_cast
    have h₁ : (8 * (k : ℚ) + 5) ≠ 0 := by positivity
    have h₂ : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h₃ : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
    field_simp
    ring


def HasWitness (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

theorem witness_of_dvd (n p : ℕ) (hn : 0 < n) (hd : p ∣ n)
    (hp : HasWitness p) : HasWitness n := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := by
    by_contra hc
    have : k = 0 := by omega
    simp [this] at hn
  exact scale_witness p k hk hp

theorem even_witness (n : ℕ) (hn : 2 < n) (hmod : n%2=0) : HasWitness n := by
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk : 2 ≤ k := by omega
  exact even_case k hk

set_option maxHeartbeats 4000000 in
/-- All n > 2 outside the six quadratic-residue classes modulo 840 are covered. -/
theorem reduction_mod_840 (n : ℕ) (hn : 2 < n) :
    HasWitness n ∨ n%840=1 ∨ n%840=121 ∨ n%840=169 ∨
      n%840=289 ∨ n%840=361 ∨ n%840=529 := by
  by_cases heven : n%2=0
  · exact Or.inl (even_witness n hn heven)
  by_cases h3 : n%3=0
  · left
    apply witness_of_dvd n 3 (by omega) (Nat.dvd_of_mod_eq_zero h3)
    simpa [HasWitness] using three_mod_four_case 0
  by_cases h5 : n%5=0
  · left
    apply witness_of_dvd n 5 (by omega) (Nat.dvd_of_mod_eq_zero h5)
    simpa [HasWitness] using five_mod_eight_case 0
  by_cases h7 : n%7=0
  · left
    apply witness_of_dvd n 7 (by omega) (Nat.dvd_of_mod_eq_zero h7)
    simpa [HasWitness] using three_mod_four_case 1
  by_cases h4 : n%4=3
  · left
    have heq : n = 4*(n/4)+3 := by omega
    simpa only [HasWitness, ← heq] using three_mod_four_case (n/4)
  by_cases h8 : n%8=5
  · left
    have heq : n = 8*(n/8)+5 := by omega
    simpa only [HasWitness, ← heq] using five_mod_eight_case (n/8)
  by_cases h32 : n%3=2
  · left
    have heq : n = 3*(n/3)+2 := by omega
    have hk : 1 ≤ n/3 := by omega
    simpa only [HasWitness, ← heq] using two_mod_three_case (n/3) hk
  have h8one : n%8=1 := by omega
  have h3one : n%3=1 := by omega
  have hn33 : 32<n := by omega
  by_cases h52 : n%5=2
  · left
    apply parametric_witness_mod n 4 2 (by norm_num) (by norm_num) (by norm_num) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    omega
  by_cases h53 : n%5=3
  · left
    apply parametric_witness_mod n 4 8 (by norm_num) (by norm_num) (by norm_num) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    omega
  by_cases h73 : n%7=3
  · left
    apply parametric_witness_mod n 2 1 (by norm_num) (by norm_num) (by norm_num) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    omega
  by_cases h75 : n%7=5
  · left
    apply parametric_witness_mod n 2 4 (by norm_num) (by norm_num) (by norm_num) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    omega
  by_cases h76 : n%7=6
  · left
    apply parametric_witness_mod n 2 2 (by norm_num) (by norm_num) (by norm_num) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    omega
  have h5res : n%5=1 ∨ n%5=4 := by
    clear * - h5 h52 h53
    omega
  have h7res : n%7=1 ∨ n%7=2 ∨ n%7=4 := by
    clear * - h7 h73 h75 h76
    omega
  right
  clear * - h8one h3one h5res h7res
  rcases h5res with h5res|h5res <;>
    rcases h7res with h7res|h7res|h7res <;> omega



def Exceptional (n : ℕ) : Prop :=
  n%840=1 ∨ n%840=121 ∨ n%840=169 ∨ n%840=289 ∨ n%840=361 ∨ n%840=529


def Survives11 (n : ℕ) : Prop :=
  n%11=1 ∨ n%11=2 ∨ n%11=3 ∨ n%11=4 ∨ n%11=5 ∨ n%11=6 ∨ n%11=9

/-- The same parameter family also removes n ≡ 0,7,8,10 modulo 11. -/
theorem reduction_mod_11 (n : ℕ) (hn : 2 < n) : HasWitness n ∨ Survives11 n := by
  by_cases hsmall : n ≤ 36
  · rcases reduction_mod_840 n hn with hw | he
    · exact Or.inl hw
    · have hmod : n%840=n := Nat.mod_eq_of_lt (by omega)
      rcases he with he|he|he|he|he|he <;> omega
  by_cases h0 : n%11=0
  · left
    have hbase : HasWitness 11 := by
      simpa [HasWitness] using two_mod_three_case 3 (by norm_num)
    exact witness_of_dvd n 11 (by omega) (Nat.dvd_of_mod_eq_zero h0) hbase
  by_cases h7 : n%11=7
  · left
    apply parametric_witness_mod n 3 1 (by norm_num) (by norm_num) (by norm_num) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    omega
  by_cases h8 : n%11=8
  · left
    apply parametric_witness_mod n 3 9 (by norm_num) (by norm_num) (by norm_num) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    omega
  by_cases h10 : n%11=10
  · left
    apply parametric_witness_mod n 3 3 (by norm_num) (by norm_num) (by norm_num) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    omega
  right
  dsimp [Survives11]
  clear * - h0 h7 h8 h10
  omega

/-- An unconditional reduction to 42 coprime residue classes modulo 9240. -/
theorem reduction_mod_9240 (n : ℕ) (hn : 2 < n) :
    HasWitness n ∨ (Exceptional n ∧ Survives11 n) := by
  rcases reduction_mod_840 n hn with hw | he
  · exact Or.inl hw
  · rcases reduction_mod_11 n hn with hw | h11
    · exact Or.inl hw
    · exact Or.inr ⟨he,h11⟩

#print axioms reduction_mod_11
#print axioms reduction_mod_9240

/-- To settle the full conjecture, it suffices to settle the six classes for primes. -/
theorem reduction_to_exceptional_primes
    (h : ∀ p : ℕ, Nat.Prime p → 2 < p → Exceptional p → HasWitness p) :
    ∀ n : ℕ, 2 < n → HasWitness n := by
  intro n hn
  by_cases heven : n%2=0
  · exact even_witness n hn heven
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hpgt : 2 < p := by
    by_contra hc
    have hp2 : p = 2 := by have := hp.two_le; omega
    have hn2 : 2 ∣ n := by simpa [hp2] using hpn
    exact heven (Nat.mod_eq_zero_of_dvd hn2)
  apply witness_of_dvd n p (by omega) hpn
  rcases reduction_mod_840 p hpgt with hpw | hpex
  · exact hpw
  · exact h p hp hpgt hpex

#print axioms reduction_to_exceptional_primes



/-- It suffices to settle prime inputs in the 42 residual classes. -/
theorem reduction_to_42_prime_classes
    (h : ∀ p : ℕ, Nat.Prime p → 2 < p → Exceptional p → Survives11 p → HasWitness p) :
    ∀ n : ℕ, 2 < n → HasWitness n := by
  apply reduction_to_exceptional_primes
  intro p hp hpgt hexc
  rcases reduction_mod_11 p hpgt with hw | h11
  · exact hw
  · exact h p hp hpgt hexc h11

#print axioms reduction_to_42_prime_classes

def OrdinaryWitness (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- An ordinary prime solution in the 1 mod 4 classes is automatically distinct. -/
theorem ordinary_prime_one_mod_four (p : ℕ) (hp : Nat.Prime p) (hp4 : p%4=1)
    (h : OrdinaryWitness p) : HasWitness p := by
  obtain ⟨a,b,c,ha,hb,hc,heq⟩ := h
  have hab : a ≠ b := by
    intro he
    subst b
    apply prime_no_repeats p a c hp hp4 (by omega) (by omega)
    simp only [div_eq_mul_inv, one_mul] at *
    linarith [heq]
  have hac : a ≠ c := by
    intro he
    subst c
    apply prime_no_repeats p a b hp hp4 (by omega) (by omega)
    simp only [div_eq_mul_inv, one_mul] at *
    linarith [heq]
  have hbc : b ≠ c := by
    intro he
    subst c
    apply prime_no_repeats p b a hp hp4 (by omega) (by omega)
    simp only [div_eq_mul_inv, one_mul] at *
    linarith [heq]
  by_cases hab' : a < b
  · by_cases hbc' : b < c
    · exact ⟨a,b,c,ha,hab',hbc',heq⟩
    · by_cases hac' : a < c
      · refine ⟨a,c,b,by omega,by omega,by omega,?_⟩
        linarith [heq]
      · refine ⟨c,a,b,by omega,by omega,by omega,?_⟩
        linarith [heq]
  · by_cases hac' : a < c
    · refine ⟨b,a,c,by omega,by omega,by omega,?_⟩
      linarith [heq]
    · by_cases hbc' : b < c
      · refine ⟨b,c,a,by omega,by omega,by omega,?_⟩
        linarith [heq]
      · refine ⟨c,b,a,by omega,by omega,by omega,?_⟩
        linarith [heq]

/-- The formal conjecture is equivalent to the usual (not-necessarily-distinct) one. -/
theorem equivalent_to_standard :
    (∀ n : ℕ, 2 < n → HasWitness n) ↔
    (∀ n : ℕ, 2 ≤ n → OrdinaryWitness n) := by
  constructor
  · intro h n hn
    by_cases h2 : n=2
    · subst n
      refine ⟨1,2,2,by omega,by omega,by omega,?_⟩
      norm_num
    · have hn3 : 2<n := by omega
      obtain ⟨x,y,z,hx,hxy,hyz,heq⟩ := h n hn3
      refine ⟨x,y,z,by omega,by omega,by omega,heq⟩
  · intro h
    apply reduction_to_exceptional_primes
    intro p hp hpgt hexc
    have hp4 : p%4=1 := by
      rcases hexc with h1|h121|h169|h289|h361|h529 <;> omega
    exact ordinary_prime_one_mod_four p hp hp4 (h p (by omega))

#print axioms prime_no_repeats
#print axioms ordinary_prime_one_mod_four
#print axioms equivalent_to_standard


/-- The first allowed denominator fails for a prime in the class 1 modulo 840. -/
theorem prime_2521 : Nat.Prime 2521 := by norm_num
theorem prime_631 : Nat.Prime 631 := by norm_num
theorem prime_2031121 : Nat.Prime 2031121 := by norm_num
theorem prime_507781 : Nat.Prime 507781 := by norm_num

theorem greedy_fails_2521 (y z : ℕ) (hy : 0 < y) (hz : 0 < z) :
    (4 / 2521 : ℚ) ≠ 1 / 631 + 1 / y + 1 / z := by
  intro h
  have hyq : (y:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hy)
  have hzq : (z:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hz)
  have heq : 3*y*z = 1590751*(y+z) := by
    have heqQ : (3:ℚ)*(y:ℚ)*(z:ℚ) = 1590751*((y:ℚ)+(z:ℚ)) := by
      field_simp at h
      nlinarith [h]
    exact_mod_cast heqQ
  have hyb : 1590751 ≤ 3*y := by
    by_contra hc
    have hle : 3*y ≤ 1590751 := by omega
    have hm := Nat.mul_le_mul_right z hle
    nlinarith
  have hzb : 1590751 ≤ 3*z := by
    by_contra hc
    have hle : 3*z ≤ 1590751 := by omega
    have hm := Nat.mul_le_mul_right y hle
    nlinarith
  let u : ℕ := 3*y-1590751
  let v : ℕ := 3*z-1590751
  have hu : (u:ℤ) = 3*(y:ℤ)-1590751 := by dsimp [u]; rw [Nat.cast_sub hyb]; push_cast; ring
  have hv : (v:ℤ) = 3*(z:ℤ)-1590751 := by dsimp [v]; rw [Nat.cast_sub hzb]; push_cast; ring
  have heqZ : (3:ℤ)*(y:ℤ)*(z:ℤ) = 1590751*((y:ℤ)+(z:ℤ)) := by exact_mod_cast heq
  have hfactor : u*v=1590751^2 := by
    have hz : (u:ℤ)*(v:ℤ)=(1590751:ℤ)^2 := by rw [hu,hv]; nlinarith [heqZ]
    exact_mod_cast hz
  have hdiv : u ∣ (2521:ℕ)^2*(631:ℕ)^2 := by
    have hd : u ∣ (1590751:ℕ)^2 := ⟨v,hfactor.symm⟩
    convert hd using 1
    norm_num
  obtain ⟨u1,u2,hd1,hd2,hu12⟩ := Nat.dvd_mul.mp hdiv
  have h1 : u1%3=1 := by
    obtain ⟨e,he,ee⟩ := (Nat.dvd_prime_pow prime_2521).mp hd1
    rw [ee]
    interval_cases e <;> norm_num
  have h2 : u2%3=1 := by
    obtain ⟨e,he,ee⟩ := (Nat.dvd_prime_pow prime_631).mp hd2
    rw [ee]
    interval_cases e <;> norm_num
  have huone : u%3=1 := by
    rw [←hu12, Nat.mul_mod, h1,h2]
  have hutwo : u%3=2 := by
    have he : u+1590751=3*y := by dsimp [u]; omega
    omega
  omega


#print axioms greedy_fails_2521

/-- Concrete difficult residues, verified without the conjecture. -/
theorem witness_2521 : HasWitness 2521 := by
  refine ⟨644, 30252, 1217643, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

theorem witness_2031121 : HasWitness 2031121 := by
  refine ⟨507984, 1267419504, 1117758384236,
    by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

#print axioms witness_2521
#print axioms witness_2031121

#print axioms reduction_mod_840

#print axioms five_mod_eight_case

#print axioms three_mod_four_case
#print axioms two_mod_three_case

#print axioms param_identity
#print axioms even_case

/-- If an inert prime divides the least possible first denominator, then a
three-unit fraction exists.  In fact primality is not needed for the
constructive direction. -/
theorem greedy_factor_witness (n ell : ℕ) (hmod : n % 4 = 1)
    (hell : ell % 3 = 2) (hd : ell ∣ (n+3)/4) : HasWitness n := by
  let x := (n+3)/4
  have hnx : n+3=4*x := by dsimp [x]; omega
  obtain ⟨v,hv⟩ := hd
  have hxpos : 0 < x := by omega
  have hveq : x=ell*v := by simpa [x] using hv
  have hvpos : 0 < v := by
    by_contra hc
    have hvz : v=0 := by omega
    rw [hvz] at hveq
    simp at hveq
    omega
  have hellpos : 2 ≤ ell := by omega
  have htv : 3 ∣ ell+1 := by omega
  let t := (ell+1)/3
  have ht : 3*t=ell+1 := by
    dsimp [t]
    exact Nat.mul_div_cancel' htv
  have htpos : 0<t := by omega
  let r := v*t
  have hr : 0<r := Nat.mul_pos hvpos htpos
  have hdiv : v ∣ r*r := by
    have hvdr : v ∣ r := by dsimp [r]; exact dvd_mul_right v t
    exact dvd_mul_of_dvd_left hvdr r
  have hlarge : 4*v < n := by nlinarith [hnx, hveq]
  have hfour : 1 ≤ 4*r := by nlinarith
  have hsub := Nat.sub_add_cancel hfour
  have hq : (4*(v*t)-1)+1 = 4*(v*t) := by omega
  have htv_eq : 3*(v*t) = ell*v+v := by
    have hmul := congrArg (fun u : ℕ => v*u) ht
    nlinarith
  have hcert : n+4*v = 3*(4*r-1) := by
    dsimp [r]
    nlinarith [hnx, hveq, hq, htv_eq]
  have hmodd : (4*r-1) ∣ (n+4*v) := by
    use 3
    nlinarith [hcert]
  exact parametric_witness_mod n r v hr hvpos hdiv hlarge hmodd

/-- A Type-I identity used by the dual factor test. -/
theorem typeI_factor_identity (n c d v e : ℚ)
    (hn : n ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hv : v ≠ 0)
    (hvdef : v+1=c*e) (hdet : e*n+1=4*d*v) :
    4/n = 1/(c*d) + 1/(v*c*d) + 1/(n*v*d) := by
  have hid : 4*c*d*v = n*v+n+c := by
    calc
      4*c*d*v = c*(4*d*v) := by ring
      _ = c*(e*n+1) := by rw [← hdet]
      _ = n*(c*e)+c := by ring
      _ = n*(v+1)+c := by rw [← hvdef]
      _ = n*v+n+c := by ring
  field_simp
  nlinarith [hid]

/-- A dual variable-factor Type-I criterion. -/
theorem dual_factor_witness (n ell : ℕ) (hmod : n % 4 = 1)
    (hell : ell % 3 = 2) (hd : ell ∣ (3*n+1)/4) : HasWitness n := by
  let N := (3*n+1)/4
  have hnN : 3*n+1=4*N := by dsimp [N]; omega
  have hNmod : N%3=1 := by dsimp [N]; omega
  have hNpos : 0<N := by omega
  obtain ⟨v,hv⟩ := hd
  have hveq : N=ell*v := by simpa [N] using hv
  have hvpos : 0<v := by
    by_contra hc
    have hvz : v=0 := by omega
    rw [hvz] at hveq
    simp at hveq
    omega
  have hellpos : 2 ≤ ell := by omega
  have hvmod : v%3=2 := by
    have H : (ell%3*(v%3))%3=1 := by
      rw [← Nat.mul_mod, ← hveq]
      exact hNmod
    rw [hell] at H
    have hb : v%3<3 := Nat.mod_lt v (by decide)
    omega
  let c := (v+1)/3
  have hc : 3*c=v+1 := by
    dsimp [c]
    exact Nat.mul_div_cancel' (by omega : 3 ∣ v+1)
  have hcpos : 0<c := by omega
  have hnc : c<n := by nlinarith [hnN,hveq,hc]
  have hnpos : 0<n := by omega
  refine ⟨c*ell, v*c*ell, n*v*ell, by exact Nat.mul_pos hcpos (by omega), ?_, ?_, ?_⟩
  · have hv2 : 2 ≤ v := by omega
    nlinarith [show 0<c*ell by positivity]
  · have hvell : 0 < v*ell := by positivity
    nlinarith
  · have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
    have hcq : (c:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcpos)
    have heq : (ell:ℚ) ≠ 0 := by exact_mod_cast (by omega : ell ≠ 0)
    have hvq : (v:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hvpos)
    have hcqeq : (v:ℚ)+1=(c:ℚ)*3 := by exact_mod_cast (by omega : v+1=c*3)
    have hnqeq : (3:ℚ)*(n:ℚ)+1=4*(ell:ℚ)*(v:ℚ) := by
      have hnat : 3*n+1=4*ell*v := by nlinarith [hnN,hveq]
      exact_mod_cast hnat
    simpa only [Nat.cast_mul] using
      typeI_factor_identity (n:ℚ) (c:ℚ) (ell:ℚ) (v:ℚ) 3
        hnq hcq heq hvq hcqeq hnqeq

/-- Inputs left after both adaptive factor tests. -/
def AvoidsGreedyFactorTests (n : ℕ) : Prop :=
  ∀ ell : ℕ, ell % 3 = 2 →
    ¬ ell ∣ (n+3)/4 ∧ ¬ ell ∣ (3*n+1)/4

/-- After the explicit constructions above, it is enough to settle those
prime inputs for which both variable-factor tests fail. -/
theorem reduction_to_greedy_obstructed_primes
    (h : ∀ p : ℕ, Nat.Prime p → 2 < p → Exceptional p → Survives11 p →
      AvoidsGreedyFactorTests p → HasWitness p) :
    ∀ n : ℕ, 2 < n → HasWitness n := by
  apply reduction_to_42_prime_classes
  intro p hp hpgt hexc h11
  have hpmod : p % 4 = 1 := by
    rcases hexc with h1|h121|h169|h289|h361|h529 <;> omega
  by_cases h1 : ∃ ell : ℕ, ell%3=2 ∧ ell ∣ (p+3)/4
  · obtain ⟨ell,he,hd⟩ := h1
    exact greedy_factor_witness p ell hpmod he hd
  by_cases h2 : ∃ ell : ℕ, ell%3=2 ∧ ell ∣ (3*p+1)/4
  · obtain ⟨ell,he,hd⟩ := h2
    exact dual_factor_witness p ell hpmod he hd
  apply h p hp hpgt hexc h11
  intro ell hell
  constructor
  · intro hd
    exact h1 ⟨ell,hell,hd⟩
  · intro hd
    exact h2 ⟨ell,hell,hd⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no_631_divisor :
    ∀ ell : Fin 632, ell.val % 3 = 2 → ¬ ell.val ∣ 631 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no_1891_divisor :
    ∀ ell : Fin 1892, ell.val % 3 = 2 → ¬ ell.val ∣ 1891 := by decide

/-- The two adaptive tests do not already solve all residual prime inputs. -/
theorem residual_2521 : Nat.Prime 2521 ∧ Exceptional 2521 ∧ Survives11 2521 ∧
    AvoidsGreedyFactorTests 2521 := by
  refine ⟨by norm_num, by norm_num [Exceptional], by norm_num [Survives11], ?_⟩
  intro ell hell
  constructor
  · intro hd
    have hd' : ell ∣ 631 := by simpa using hd
    have hb : ell ≤ 631 := Nat.le_of_dvd (by norm_num) hd'
    exact no_631_divisor ⟨ell,by omega⟩ hell hd'
  · intro hd
    have hd' : ell ∣ 1891 := by simpa using hd
    have hb : ell ≤ 1891 := Nat.le_of_dvd (by norm_num) hd'
    exact no_1891_divisor ⟨ell,by omega⟩ hell hd'

#print axioms greedy_factor_witness
#print axioms typeI_factor_identity
#print axioms dual_factor_witness
#print axioms reduction_to_greedy_obstructed_primes
#print axioms residual_2521

end Erdos242Independent


namespace ReplacementObstruction

/-- The greedy smaller input cannot reach a prime by keeping two unit
fractions and replacing only the third one. -/
theorem no_single_replacement (p k a b : ℕ)
    (hp : Nat.Prime p) (hk : 2 ≤ k) (hpk : p+3=4*k)
    (ha : 0<a) (hb : 0<b) :
    (4 / k : ℚ) - 4 / p ≠ 1 / a - 1 / b := by
  intro heq
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hk0 : (k:ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have ha0 : (a:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hb0 : (b:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hcross : 4*p*a*b + k*p*a = 4*k*a*b + k*p*b := by
    have hq : (4:ℚ)*(p:ℚ)*(a:ℚ)*(b:ℚ) + (k:ℚ)*(p:ℚ)*(a:ℚ) =
        4*(k:ℚ)*(a:ℚ)*(b:ℚ) + (k:ℚ)*(p:ℚ)*(b:ℚ) := by
      field_simp at heq
      nlinarith [heq]
    exact_mod_cast hq
  have hkp : k<p := by omega
  have hsub : p-k+k=p := Nat.sub_add_cancel (by omega)
  have hc2 : 4*(p-k)*a*b + k*p*a = k*p*b := by
    have hcrossZ : (4:ℤ)*p*a*b + k*p*a = 4*k*a*b + k*p*b := by exact_mod_cast hcross
    have hsubZ : ((p-k:ℕ):ℤ)+(k:ℤ)=p := by exact_mod_cast hsub
    have hcZ : (4:ℤ)*(p-k:ℕ)*a*b + k*p*a = k*p*b := by
      linear_combination hcrossZ + 4*(a:ℤ)*(b:ℤ)*hsubZ
    exact_mod_cast hcZ
  have hppos : 0 < p := hp.pos
  have hpka : 0 < k*p*a := by positivity
  have hbmul : (4*(p-k)*a)*b < (k*p)*b := by nlinarith [hc2,hpka]
  have hineq : 4*(p-k)*a < k*p := Nat.lt_of_mul_lt_mul_right hbmul
  have h3a : 3*a≤k := by
    by_contra hc
    have hgt : k+1≤3*a := by omega
    have hmult := Nat.mul_le_mul_left (4*(k-1)) hgt
    have hk1 : k-1+1=k := by omega
    have hpk' : p-k=3*(k-1) := by omega
    rw [hpk'] at hineq
    nlinarith [hineq,hmult]
  have hpap : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt ha (by omega)
  have hpkp : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) hkp
  have hp4 : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpdiv : p ∣ 4*k*a*b := by
    have hleft : p ∣ 4*p*a*b+k*p*a := by
      apply dvd_add
      · exact ⟨4*a*b, by ring⟩
      · exact ⟨k*a, by ring⟩
    rw [hcross] at hleft
    have hterm : p ∣ k*p*b := ⟨k*b, by ring⟩
    exact (Nat.dvd_add_iff_left hterm).mpr hleft
  have hpb : p ∣ b := by
    rcases hp.dvd_mul.mp hpdiv with h1 | h2
    · rcases hp.dvd_mul.mp h1 with h3 | h4
      · rcases hp.dvd_mul.mp h3 with h5 | h6
        · exact False.elim (hp4 h5)
        · exact False.elim (hpkp h6)
      · exact False.elim (hpap h4)
    · exact h2
  obtain ⟨h,hh⟩ := hpb
  have hhpos : 0<h := by
    have : p*h=b := hh.symm
    nlinarith [hp.pos,hb]
  have hcs : 4*(p-k)*a*h + k*a = k*p*h := by
    rw [hh] at hc2
    have hpgt := hp.pos
    nlinarith [hc2]
  have h3h : 3*h≤k := by
    have hmul := Nat.mul_le_mul_right (k + 4*(p-k)*h) h3a
    have hcs' : a*(k+4*(p-k)*h) = k*p*h := by nlinarith [hcs]
    have hfactor : k*(3*p*h) ≤ k*(k+4*(p-k)*h) := by
      calc
        k*(3*p*h) = 3*(k*p*h) := by ring
        _ = 3*(a*(k+4*(p-k)*h)) := by rw [hcs']
        _ = (3*a)*(k+4*(p-k)*h) := by ring
        _ ≤ k*(k+4*(p-k)*h) := hmul
    have hcancel : 3*p*h ≤ k+4*(p-k)*h :=
      Nat.le_of_mul_le_mul_left hfactor (by omega)
    have hsubmul : (p-k)*h+k*h=p*h := by
      rw [← Nat.add_mul, hsub]
    have hpkmul := congrArg (fun z : ℕ => z*h) hpk
    nlinarith [hcancel,hsubmul,hpkmul]
  have hfactorZ : (p:ℤ)*(h:ℤ)*(4*(a:ℤ)-k) =
      (k:ℤ)*(a:ℤ)*(4*(h:ℤ)-1) := by
    have hcZ : (4:ℤ)*(p-k:ℕ)*a*h+k*a=k*p*h := by exact_mod_cast hcs
    have hsubZ : ((p-k:ℕ):ℤ)+(k:ℤ)=p := by exact_mod_cast hsub
    linear_combination hcZ - 4*(a:ℤ)*(h:ℤ)*hsubZ
  have hmuldivZ : (p:ℤ) ∣ (k:ℤ)*(a:ℤ)*(4*(h:ℤ)-1) := by
    rw [←hfactorZ]
    exact ⟨(h:ℤ)*(4*(a:ℤ)-k), by ring⟩
  have htmp : 1≤4*h := by omega
  have hcast : ((4*h-1:ℕ):ℤ)=4*(h:ℤ)-1 := by rw [Nat.cast_sub htmp]; push_cast; ring
  have hmuldiv : p ∣ k*a*(4*h-1) := by
    have : (p:ℤ) ∣ ((k*a*(4*h-1):ℕ):ℤ) := by simpa only [Nat.cast_mul,hcast] using hmuldivZ
    exact_mod_cast this
  have hpdiv2 : p ∣ 4*h-1 := by
    rcases hp.dvd_mul.mp hmuldiv with hab | hv
    · rcases hp.dvd_mul.mp hab with hkdiv | hadiv
      · exact False.elim (hpkp hkdiv)
      · exact False.elim (hpap hadiv)
    · exact hv
  have hlt : 4*h-1<p := by omega
  have hpos : 0<4*h-1 := by omega
  exact (Nat.not_dvd_of_pos_of_lt hpos hlt) hpdiv2

/-- In particular, replacing one denominator in a witness for the greedy
input `(p+3)/4` can never yield a witness for a prime `p = 1 mod 4`. -/
theorem no_greedy_single_replacement (p a b : ℕ)
    (hp : Nat.Prime p) (hp4 : p%4=1) (ha : 0<a) (hb : 0<b) :
    (4 / ((p+3)/4 : ℕ) : ℚ) - 4 / p ≠ 1 / a - 1 / b := by
  have hp2 := hp.two_le
  apply no_single_replacement p ((p+3)/4) a b hp (by omega) (by omega) ha hb

#print axioms no_single_replacement
#print axioms no_greedy_single_replacement
end ReplacementObstruction

namespace Erdos242Independent

/-- A prime that defeats the restricted two-denominator search nevertheless
has this explicit Erdős–Straus witness. -/
theorem witness_5374009 : Nat.Prime 5374009 ∧ HasWitness 5374009 := by
  constructor
  · norm_num
  · refine ⟨1343507, 380029764048, 5017895263542576,
      by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num

#print axioms witness_5374009
end Erdos242Independent
