import Submission.Erdos672FourCubicPartial

/-!
# Cubic classes in a hypothetical four-term primitive cube product

The conclusions below are necessary conditions, not assertions that a
witness exists. All valuation and residue calculations are kernel checked.
-/

open scoped BigOperators

namespace Erdos672FourCubicRows

open Erdos672FourCubicPartial

/-- If all large-prime valuations are multiples of three, multiplying by
    the square of the prescribed 2/3 class gives a cube. -/
lemma cube_twisted (T e f : ℕ) (hT : 0 < T)
    (h2 : (padicValNat 2 T : ZMod 3) = e)
    (h3 : (padicValNat 3 T : ZMod 3) = f)
    (hlarge : ∀ p, p.Prime → 4 ≤ p → (padicValNat p T : ZMod 3) = 0) :
    ∃ z : ℕ, T*(2^e*3^f)^2=z^3 := by
  let k : ℕ := 2^e*3^f
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have h2k : padicValNat 2 k = e := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    dsimp [k]
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.pow, h]
    simp
  have h3k : padicValNat 3 k = f := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    dsimp [k]
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.pow,
      padicValNat.prime_pow, h]
    simp
  change ∃ z : ℕ, T*k^2=z^3
  apply Erdos672ZeroSum.power_of_valuation_congruences (mul_ne_zero hT.ne' (pow_ne_zero _ hk))
  intro p hp
  have hzero : (3:ZMod 3)=0 := by decide
  let : Fact p.Prime := ⟨hp⟩
  rw [padicValNat.mul hT.ne' (pow_ne_zero _ hk), padicValNat.pow]
  simp only [Nat.cast_add, Nat.cast_mul]
  by_cases hlargep : 4 ≤ p
  · have hpk : ¬ p ∣ k := by
      intro hdiv
      rcases (hp.dvd_mul).mp hdiv with ha | hb
      · have hd := hp.dvd_of_dvd_pow ha
        have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd
        omega
      · have hd := hp.dvd_of_dvd_pow hb
        have hle := Nat.le_of_dvd (by norm_num : 0 < 3) hd
        omega
    have hv : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hpk
    simp [hlarge p hp hlargep, hv]
  · have hp23 : p=2 ∨ p=3 := by have hh := hp.two_le; omega
    rcases hp23 with rfl | rfl
    · rw [h2, h2k]; norm_num only [Nat.cast_ofNat]
      have he : (e:ZMod 3) + 2*(e:ZMod 3) = 3*(e:ZMod 3) := by ring
      rw [he, hzero, zero_mul]
    · rw [h3, h3k]; norm_num only [Nat.cast_ofNat]
      have he : (f:ZMod 3) + 2*(f:ZMod 3) = 3*(f:ZMod 3) := by ring
      rw [he, hzero, zero_mul]

/-- A cubic class supported on 2 and 3 has an integral root when each
    exponent is 0, 1 or 2. -/
theorem cube_class_of_valuation_residues (T e f : ℕ) (hT : 0 < T)
    (he : e < 3) (hf : f < 3)
    (h2 : (padicValNat 2 T : ZMod 3) = e)
    (h3 : (padicValNat 3 T : ZMod 3) = f)
    (hlarge : ∀ p, p.Prime → 4 ≤ p → (padicValNat p T : ZMod 3) = 0) :
    ∃ z : ℕ, T=(2^e*3^f)*z^3 := by
  obtain ⟨z,hz⟩ := cube_twisted T e f hT h2 h3 hlarge
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    have hk : 0 < (2^e*3^f)^2 := by positivity
    have ht : 0 < T*(2^e*3^f)^2 := mul_pos hT hk
    simp at hz
    omega
  have h2dvd : 2^e ∣ z := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : 2^(2*e) ∣ z^3 := by
      rw [← hz, Nat.mul_comm 2 e, pow_mul]
      refine ⟨T*(3^f)^2, ?_⟩
      ring
    have hv : 2*e ≤ 3*padicValNat 2 z := by
      have hh := (padicValNat_dvd_iff_le (pow_ne_zero 3 hz0)).mp hp
      simpa only [padicValNat.pow] using hh
    apply (padicValNat_dvd_iff_le hz0).mpr
    omega
  have h3dvd : 3^f ∣ z := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hp : 3^(2*f) ∣ z^3 := by
      rw [← hz, Nat.mul_comm 2 f, pow_mul]
      refine ⟨T*(2^e)^2, ?_⟩
      ring
    have hv : 2*f ≤ 3*padicValNat 3 z := by
      have hh := (padicValNat_dvd_iff_le (pow_ne_zero 3 hz0)).mp hp
      simpa only [padicValNat.pow] using hh
    apply (padicValNat_dvd_iff_le hz0).mpr
    omega
  have hcop : (2^e).Coprime (3^f) := (show Nat.Coprime 2 3 by decide).pow e f
  obtain ⟨u,hu⟩ := hcop.mul_dvd_of_dvd_of_dvd h2dvd h3dvd
  refine ⟨u, ?_⟩
  have hk : (2^e*3^f)^2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  calc
    (2^e*3^f)^2*T = T*(2^e*3^f)^2 := by ring
    _ = z^3 := hz
    _ = ((2^e*3^f)*u)^3 := by rw [hu]
    _ = (2^e*3^f)^2*((2^e*3^f)*u^3) := by ring

private lemma v2one : padicValNat 2 1=0 := padicValNat.eq_zero_of_not_dvd (by decide)
private lemma v2two : padicValNat 2 2=1 := padicValNat.self (by decide)
private lemma v2three : padicValNat 2 3=0 := padicValNat.eq_zero_of_not_dvd (by decide)
private lemma v3one : padicValNat 3 1=0 := padicValNat.eq_zero_of_not_dvd (by decide)
private lemma v3two : padicValNat 3 2=0 := padicValNat.eq_zero_of_not_dvd (by decide)
private lemma v3three : padicValNat 3 3=1 := padicValNat.self (by decide)

/-- The possible 2-adic residue rows, indexed by their maximal center. -/
def exp2 : Fin 4 → Fin 4 → ℕ :=
  ![![2,0,1,0], ![0,2,0,1], ![1,0,2,0], ![0,1,0,2]]

/-- The possible 3-adic residue rows, indexed by their maximal center. -/
def exp3 : Fin 4 → Fin 4 → ℕ :=
  ![![2,0,0,1], ![0,0,0,0], ![0,0,0,0], ![1,0,0,2]]

lemma distance_row_two (j i : Fin 4) :
    Erdos672PrimeRows.distanceRow 2 4 3 j i = (exp2 j i : ZMod 3) := by
  fin_cases j <;> fin_cases i <;>
    norm_num [Erdos672PrimeRows.distanceRow, Nat.dist, Finset.sum_range_succ,
      exp2, v2one, v2two, v2three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> decide

lemma distance_row_three (j i : Fin 4) :
    Erdos672PrimeRows.distanceRow 3 4 3 j i = (exp3 j i : ZMod 3) := by
  fin_cases j <;> fin_cases i <;>
    norm_num [Erdos672PrimeRows.distanceRow, Nat.dist, Finset.sum_range_succ,
      exp3, v3one, v3two, v3three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> decide

lemma exp2_lt (j i : Fin 4) : exp2 j i < 3 := by
  fin_cases j <;> fin_cases i <;> norm_num [exp2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

lemma exp3_lt (j i : Fin 4) : exp3 j i < 3 := by
  fin_cases j <;> fin_cases i <;> norm_num [exp3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private lemma three_valuation_one {T : ℕ} (hT : T ≠ 0)
    (h3 : 3 ∣ T) (h9 : ¬ 9 ∣ T) : padicValNat 3 T = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hl : 1 ≤ padicValNat 3 T := by
    apply (padicValNat_dvd_iff_le hT).mp
    simpa using h3
  have hu : padicValNat 3 T < 2 := by
    by_contra! hh
    have hd : 3^2 ∣ T := (padicValNat_dvd_iff_le hT).mpr hh
    exact h9 (by norm_num at hd ⊢; exact hd)
  omega

/-- A hypothetical primitive cube product supplies actual integral roots
for one of the enumerated 2/3-adic coefficient profiles. -/
theorem integral_profile_of_product4_cube {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) :
    ∃ j₂ j₃ : Fin 4, ∃ x : Fin 4 → ℕ,
      ((j₃=0 ∧ 9 ∣ n) ∨ (j₃=3 ∧ 9 ∣ n+3*d)) ∧
      ∀ i : Fin 4, n+i.val*d=(2^(exp2 j₂ i)*3^(exp3 j₃ i))*(x i)^3 := by
  have hrange : (∏ i ∈ Finset.range 4, (n+i*d))=q^3 := by
    rw [range_product4]; exact hp
  have hd2 := two_not_dvd_step_of_product4_cube hn hd hcop hp
  have hd3 := three_not_dvd_step_of_product4_cube hn hd hcop hp
  obtain ⟨j₂,hj₂,_,hrow₂⟩ := Erdos672PrimeRows.prime_row_exists_center_of_power
    hn (by decide : 0 < 4) Nat.prime_two hd2 hrange
  obtain ⟨j₃,hj₃,_,hrow₃⟩ := Erdos672PrimeRows.prime_row_exists_center_of_power
    hn (by decide : 0 < 4) Nat.prime_three hd3 hrange
  let J₂ : Fin 4 := ⟨j₂,hj₂⟩
  let J₃ : Fin 4 := ⟨j₃,hj₃⟩
  have hprofile₃ : (J₃=0 ∧ 9 ∣ n) ∨ (J₃=3 ∧ 9 ∣ n+3*d) := by
    have hn3 := three_dvd_start_of_product4_cube hn hd hcop hp
    have hlast3 : 3 ∣ n+3*d := by omega
    rcases exactly_one_endpoint_divisible_nine hn hd hcop hp with hfirst | hlast
    · have hv := three_valuation_one (by omega : n+3*d ≠ 0) hlast3 hfirst.2
      have hh := hrow₃ 3 (by decide)
      change (padicValNat 3 (n+3*d) : ZMod 3) =
        Erdos672PrimeRows.distanceRow 3 4 3 J₃ 3 at hh
      rw [hv] at hh
      have hh' : (1 : ZMod 3) = (exp3 J₃ (3:Fin 4) : ZMod 3) :=
        hh.trans (distance_row_three J₃ (3:Fin 4))
      have hsel : ∀ j : Fin 4, (1 : ZMod 3) = (exp3 j (3:Fin 4) : ZMod 3) → j=0 := by
        decide
      have hJ : J₃=0 := hsel J₃ hh'
      exact Or.inl ⟨hJ,hfirst.1⟩
    · have hv := three_valuation_one (by omega : n ≠ 0) hn3 hlast.1
      have hh := hrow₃ 0 (by decide)
      change (padicValNat 3 (n+0*d) : ZMod 3) =
        Erdos672PrimeRows.distanceRow 3 4 3 J₃ 0 at hh
      simp only [zero_mul, add_zero, hv] at hh
      have hh' : (1 : ZMod 3) = (exp3 J₃ (0:Fin 4) : ZMod 3) :=
        hh.trans (distance_row_three J₃ (0:Fin 4))
      have hsel : ∀ j : Fin 4, (1 : ZMod 3) = (exp3 j (0:Fin 4) : ZMod 3) → j=3 := by
        decide
      have hJ : J₃=3 := hsel J₃ hh'
      exact Or.inr ⟨hJ,hlast.2⟩
  have hroots (i : Fin 4) : ∃ z : ℕ,
      n+i.val*d=(2^(exp2 J₂ i)*3^(exp3 J₃ i))*z^3 := by
    apply cube_class_of_valuation_residues (n+i.val*d) (exp2 J₂ i) (exp3 J₃ i)
      (by omega) (exp2_lt J₂ i) (exp3_lt J₃ i)
    · have hh := hrow₂ i.val i.isLt
      change (padicValNat 2 (n+i.val*d) : ZMod 3) =
        Erdos672PrimeRows.distanceRow 2 4 3 J₂ i at hh
      exact hh.trans (distance_row_two J₂ i)
    · have hh := hrow₃ i.val i.isLt
      change (padicValNat 3 (n+i.val*d) : ZMod 3) =
        Erdos672PrimeRows.distanceRow 3 4 3 J₃ i at hh
      exact hh.trans (distance_row_three J₃ i)
    · intro p hp' hge
      exact Erdos672PrimeRows.large_prime_row_eq_zero_of_power
        hn (by decide) hcop hp' hge hrange i.val i.isLt
  choose x hx using hroots
  exact ⟨J₂,J₃,x,hprofile₃,hx⟩

private def red3_9 : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)

set_option maxHeartbeats 0 in
private lemma local_profile_first : ∀ j : Fin 4, ∀ d b c : ZMod 9,
    red3_9 d ≠ 0 →
    d = (2^(exp2 j (1:Fin 4)):ZMod 9)*b^3 →
    2*d = (2^(exp2 j (2:Fin 4)):ZMod 9)*c^3 →
    j=0 ∨ j=1 := by
  unfold red3_9 exp2
  decide

set_option maxHeartbeats 0 in
private lemma local_profile_last : ∀ j : Fin 4, ∀ d b c : ZMod 9,
    red3_9 d ≠ 0 →
    -2*d = (2^(exp2 j (1:Fin 4)):ZMod 9)*b^3 →
    -d = (2^(exp2 j (2:Fin 4)):ZMod 9)*c^3 →
    j=2 ∨ j=3 := by
  unfold red3_9 exp2
  decide

/-- A four-term AP has the given integral cube coefficients. -/
def CubeProfile (n d c₀ c₁ c₂ c₃ : ℕ) : Prop :=
  ∃ a b c e : ℕ,
    n=c₀*a^3 ∧ n+d=c₁*b^3 ∧ n+2*d=c₂*c^3 ∧ n+3*d=c₃*e^3

/-- Every hypothetical positive primitive four-term cube product has one
of four profiles. The first and last are common-anchor profiles; the two
middle alternatives are the mixed profile and its reversal. -/
theorem four_profiles_of_product4_cube {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) :
    CubeProfile n d 36 1 2 3 ∨ CubeProfile n d 9 4 1 6 ∨
      CubeProfile n d 6 1 4 9 ∨ CubeProfile n d 3 2 1 36 := by
  obtain ⟨j₂,j₃,x,h₃,hx⟩ := integral_profile_of_product4_cube hn hd hcop hp
  have hd3 := three_not_dvd_step_of_product4_cube hn hd hcop hp
  have hunit : red3_9 (d : ZMod 9) ≠ 0 := by
    simpa [red3_9] using (mt (ZMod.natCast_eq_zero_iff d 3).mp hd3)
  rcases h₃ with ⟨rfl,hn9⟩ | ⟨rfl,hlast9⟩
  · have hn9' : (n:ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff n 9).mpr hn9
    have h1 : (n:ZMod 9)+(d:ZMod 9) =
        (2^(exp2 j₂ (1:Fin 4)):ZMod 9)*(x 1:ZMod 9)^3 := by
      simpa [exp3] using congrArg (fun t : ℕ => (t:ZMod 9)) (hx 1)
    have h2 : (n:ZMod 9)+2*(d:ZMod 9) =
        (2^(exp2 j₂ (2:Fin 4)):ZMod 9)*(x 2:ZMod 9)^3 := by
      simpa [exp3] using congrArg (fun t : ℕ => (t:ZMod 9)) (hx 2)
    have hcases := local_profile_first j₂ (d:ZMod 9) (x 1:ZMod 9) (x 2:ZMod 9)
      hunit (by simpa [hn9'] using h1) (by simpa [hn9'] using h2)
    rcases hcases with rfl | rfl
    · left
      refine ⟨x 0,x 1,x 2,x 3, ?_,?_,?_,?_⟩
      · simpa [exp2,exp3] using hx 0
      · simpa [exp2,exp3] using hx 1
      · simpa [exp2,exp3] using hx 2
      · simpa [exp2,exp3] using hx 3
    · right; left
      refine ⟨x 0,x 1,x 2,x 3, ?_,?_,?_,?_⟩
      · simpa [exp2,exp3] using hx 0
      · simpa [exp2,exp3] using hx 1
      · simpa [exp2,exp3] using hx 2
      · simpa [exp2,exp3] using hx 3
  · have hlast9' : (n:ZMod 9)+3*(d:ZMod 9) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (n+3*d) 9).mpr hlast9
    have h1 : (n:ZMod 9)+(d:ZMod 9) =
        (2^(exp2 j₂ (1:Fin 4)):ZMod 9)*(x 1:ZMod 9)^3 := by
      simpa [exp3] using congrArg (fun t : ℕ => (t:ZMod 9)) (hx 1)
    have h2 : (n:ZMod 9)+2*(d:ZMod 9) =
        (2^(exp2 j₂ (2:Fin 4)):ZMod 9)*(x 2:ZMod 9)^3 := by
      simpa [exp3] using congrArg (fun t : ℕ => (t:ZMod 9)) (hx 2)
    have hcases := local_profile_last j₂ (d:ZMod 9) (x 1:ZMod 9) (x 2:ZMod 9)
      hunit (by linear_combination h1 - hlast9') (by linear_combination h2 - hlast9')
    rcases hcases with rfl | rfl
    · right; right; left
      refine ⟨x 0,x 1,x 2,x 3, ?_,?_,?_,?_⟩
      · simpa [exp2,exp3] using hx 0
      · simpa [exp2,exp3] using hx 1
      · simpa [exp2,exp3] using hx 2
      · simpa [exp2,exp3] using hx 3
    · right; right; right
      refine ⟨x 0,x 1,x 2,x 3, ?_,?_,?_,?_⟩
      · simpa [exp2,exp3] using hx 0
      · simpa [exp2,exp3] using hx 1
      · simpa [exp2,exp3] using hx 2
      · simpa [exp2,exp3] using hx 3

/-- The same profile reduction holds for every exponent divisible by three. -/
theorem four_profiles_of_product4_multiple_three {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hp : product4 n d=q^l) :
    CubeProfile n d 36 1 2 3 ∨ CubeProfile n d 9 4 1 6 ∨
      CubeProfile n d 6 1 4 9 ∨ CubeProfile n d 3 2 1 36 := by
  obtain ⟨t,rfl⟩ := hl
  have hp3 : product4 n d=(q^t)^3 := by
    simpa only [pow_mul, Nat.mul_comm 3 t] using hp
  exact four_profiles_of_product4_cube hn hd hcop hp3

#print axioms cube_twisted
#print axioms cube_class_of_valuation_residues
#print axioms distance_row_two
#print axioms distance_row_three
#print axioms integral_profile_of_product4_cube
#print axioms four_profiles_of_product4_cube
#print axioms four_profiles_of_product4_multiple_three

end Erdos672FourCubicRows
