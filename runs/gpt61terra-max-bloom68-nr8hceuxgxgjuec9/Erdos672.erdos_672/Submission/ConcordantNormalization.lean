import Submission.EulerFourPartial

/-!
# Normalization of a four-square arithmetic progression

This file provides the input to the descent on the two concordant forms
`4*A^2 + D^2` and `16*A^2 + D^2`.  It is independent of any proof of the
nonexistence of an admissible pair.  In particular, it does not use the
placeholder theorems in `Submission.Spec`.
-/

namespace ConcordantNormalization

/-- Coprime natural factors of a square are themselves squares. -/
theorem square_factors {u v t : ℕ} (huv : u.Coprime v) (h : u*v=t^2) :
    ∃ r s : ℕ, u=r^2 ∧ v=s^2 := by
  have huvZ : Int.gcd (u : ℤ) (v : ℤ) = 1 := by
    simpa only [Int.gcd_natCast_natCast] using huv.gcd_eq_one
  have hZ : (u : ℤ) * (v : ℤ) = (t : ℤ)^2 := by exact_mod_cast h
  obtain ⟨r, hr⟩ := Int.sq_of_gcd_eq_one huvZ hZ
  have hvuZ : Int.gcd (v : ℤ) (u : ℤ) = 1 := by
    rw [Int.gcd_comm]
    exact huvZ
  have hZ' : (v : ℤ) * (u : ℤ) = (t : ℤ)^2 := by simpa [mul_comm] using hZ
  obtain ⟨s, hs⟩ := Int.sq_of_gcd_eq_one hvuZ hZ'
  have hrZ : (u : ℤ) = r^2 := by
    rcases hr with hr | hr
    · exact hr
    · have hu : (0 : ℤ) ≤ u := by positivity
      nlinarith [sq_nonneg r]
  have hsZ : (v : ℤ) = s^2 := by
    rcases hs with hs | hs
    · exact hs
    · have hv : (0 : ℤ) ≤ v := by positivity
      nlinarith [sq_nonneg s]
  refine ⟨r.natAbs, s.natAbs, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    simpa only [Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hrZ
  · apply Int.ofNat_inj.mp
    simpa only [Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hsZ

/-- Primitive Pythagorean triples with odd first leg and a strictly positive
second leg.  The even parameter can be chosen first; the sign of the difference
of squares is irrelevant here. -/
theorem primitive_triangle_parameters {p t z : ℕ}
    (hp : 0 < p) (ht : 0 < t) (hpodd : p % 2 = 1)
    (hcop : p.Coprime (2*t)) (htri : p^2 + (2*t)^2 = z^2) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ 2 ∣ u ∧ v % 2 = 1 ∧
      t = u*v ∧ z = u^2+v^2 := by
  have hz : 0 < z := by nlinarith [htri]
  have htriZ : (p : ℤ)^2 + (2*(t : ℤ))^2 = (z : ℤ)^2 := by
    exact_mod_cast htri
  have htr : PythagoreanTriple (p : ℤ) (2*(t : ℤ)) (z : ℤ) := by
    dsimp [PythagoreanTriple]
    nlinarith [htriZ]
  have hcopZ : Int.gcd (p : ℤ) (2*(t : ℤ)) = 1 := by
    have hc : (2 : ℤ) * t = ((2*t : ℕ) : ℤ) := by push_cast; rfl
    rw [hc, Int.gcd_natCast_natCast]
    exact hcop.gcd_eq_one
  have hpoddZ : (p : ℤ) % 2 = 1 := by exact_mod_cast hpodd
  have hzZ : (0 : ℤ) < z := by exact_mod_cast hz
  obtain ⟨m,n,_,hmnprod,hmnsum,hmncoprime,hmnparity,hmnonneg⟩ :=
    htr.coprime_classification' hcopZ hpoddZ hzZ
  have hmnpos : 0 < m*n := by
    have htZ : (0 : ℤ) < t := by exact_mod_cast ht
    nlinarith [hmnprod]
  have hmpos : 0 < m := by
    by_contra hm
    have hmzero : m=0 := by omega
    simp [hmzero] at hmnpos
  have hnpos : 0 < n := (mul_pos_iff_of_pos_left hmpos).mp hmnpos
  let M : ℕ := m.natAbs
  let N : ℕ := n.natAbs
  have hM : (M : ℤ) = m := Int.natAbs_of_nonneg hmpos.le
  have hN : (N : ℤ) = n := Int.natAbs_of_nonneg hnpos.le
  have hMpos : 0 < M := Int.natAbs_pos.mpr (ne_of_gt hmpos)
  have hNpos : 0 < N := Int.natAbs_pos.mpr (ne_of_gt hnpos)
  have hMN : M.Coprime N := hmncoprime
  have hprodN : t = M*N := by
    have hh : (t : ℤ) = (M : ℤ)*(N : ℤ) := by rw [hM,hN]; nlinarith [hmnprod]
    exact_mod_cast hh
  have hsumN : z = M^2+N^2 := by
    have hh : (z : ℤ) = (M : ℤ)^2+(N : ℤ)^2 := by simpa only [hM,hN] using hmnsum
    exact_mod_cast hh
  have hparN : M % 2 = 0 ∧ N % 2 = 1 ∨ M % 2 = 1 ∧ N % 2 = 0 := by
    rcases hmnparity with ⟨hm,hn⟩ | ⟨hm,hn⟩
    · left
      constructor
      · have hh : (M : ℤ) % 2 = 0 := by rw [hM]; exact hm
        exact_mod_cast hh
      · have hh : (N : ℤ) % 2 = 1 := by rw [hN]; exact hn
        exact_mod_cast hh
    · right
      constructor
      · have hh : (M : ℤ) % 2 = 1 := by rw [hM]; exact hm
        exact_mod_cast hh
      · have hh : (N : ℤ) % 2 = 0 := by rw [hN]; exact hn
        exact_mod_cast hh
  rcases hparN with ⟨hMe,hNo⟩ | ⟨hMo,hNe⟩
  · exact ⟨M,N,hMpos,hNpos,hMN,Nat.dvd_of_mod_eq_zero hMe,hNo,hprodN,hsumN⟩
  · refine ⟨N,M,hNpos,hMpos,hMN.symm,Nat.dvd_of_mod_eq_zero hNe,hMo,?_,?_⟩
    · simpa [Nat.mul_comm] using hprodN
    · simpa [Nat.add_comm] using hsumN

/-- Exactly the hypotheses needed by the concordant descent. -/
def Concordant (A D : ℕ) : Prop :=
  0 < A ∧ 0 < D ∧ A.Coprime D ∧ 2 ∣ A ∧ D % 2 = 1 ∧
    IsSquare (4*A^2 + D^2) ∧ IsSquare (16*A^2 + D^2)


private lemma first_concordant_form_mod_three : ∀ A D R : Fin 3,
    (4*A.1^2+D.1^2)%3 = R.1^2%3 → A.1=0 ∨ D.1=0 := by decide

/-- The first concordant form alone forces `3 ∣ A*D`, even without
primitivity or the second square condition. -/
theorem three_dvd_of_first_square {A D : ℕ} (h : IsSquare (4*A^2+D^2)) :
    3 ∣ A*D := by
  obtain ⟨R,hR⟩ := h
  have hs : 4*A^2+D^2=R^2 := by simpa [pow_two] using hR
  have hm : (4*(A%3)^2+(D%3)^2)%3=(R%3)^2%3 := by
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using
      congrArg (fun n : ℕ => n%3) hs
  have hh := first_concordant_form_mod_three ⟨A%3,Nat.mod_lt _ (by decide)⟩
    ⟨D%3,Nat.mod_lt _ (by decide)⟩ ⟨R%3,Nat.mod_lt _ (by decide)⟩ hm
  apply Nat.prime_three.dvd_mul.mpr
  rcases hh with hh | hh
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hh)
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hh)

/-- Thus every admissible product is in fact a multiple of six. -/
theorem six_dvd_product {A D : ℕ} (h : Concordant A D) : 6 ∣ A*D := by
  have h2 : 2 ∣ A*D := dvd_mul_of_dvd_left h.2.2.2.1 D
  have h3 : 3 ∣ A*D := three_dvd_of_first_square h.2.2.2.2.2.1
  have hh := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  norm_num at hh ⊢
  exact hh

/-- The primitive auxiliary triangle yields the two concordant squares.
The extra equality tracks the geometric scale `m = A*D`. -/
theorem from_auxiliary_triangle {m x p z : ℕ}
    (hm : 0 < m) (hmeven : 2 ∣ m) (hpodd : p % 2 = 1)
    (hcop : p.Coprime (16*m^2))
    (htri : p^2 + (16*m^2)^2 = z^2)
    (hx : z + 20*m^2 = x^2) :
    ∃ A D : ℕ, Concordant A D ∧ m = A*D := by
  have hp : 0 < p := by omega
  have ht : 0 < 8*m^2 := by positivity
  have hcop' : p.Coprime (2*(8*m^2)) := by convert hcop using 1; ring
  have htri' : p^2 + (2*(8*m^2))^2 = z^2 := by convert htri using 1; ring
  obtain ⟨u,v,hu,hv,huv,hueven,hvodd,hprod,hz⟩ :=
    primitive_triangle_parameters hp ht hpodd hcop' htri'
  obtain ⟨w,huw⟩ := hueven
  have hwv : w.Coprime v := by
    apply huv.of_dvd_left
    rw [huw]
    exact ⟨2, by ring⟩
  have hwsquare : w*v=(2*m)^2 := by
    rw [huw] at hprod
    nlinarith only [hprod]
  obtain ⟨t,D,hwt,hvD⟩ := square_factors hwv hwsquare
  have hDodd : D % 2 = 1 := by
    rw [hvD] at hvodd
    rcases Nat.mod_two_eq_zero_or_one D with hh | hh
    · simp [Nat.pow_mod, hh] at hvodd
    · exact hh
  have htDsq : (t*D)^2 = (2*m)^2 := by
    rw [hwt,hvD] at hwsquare
    nlinarith only [hwsquare]
  have htD : t*D = 2*m := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp htDsq
  have hteven : 2 ∣ t := by
    have hp : 2 ∣ t*D := by rw [htD]; exact dvd_mul_right 2 m
    rcases Nat.prime_two.dvd_mul.mp hp with hh | hh
    · exact hh
    · have : D % 2 = 0 := Nat.mod_eq_zero_of_dvd hh
      omega
  obtain ⟨A,htA⟩ := hteven
  have hmAD : m=A*D := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    calc
      2*m = t*D := htD.symm
      _ = 2*(A*D) := by rw [htA]; ring
  have hA : 0 < A := by rw [hmAD] at hm; exact Nat.pos_of_mul_pos_right hm
  have hD : 0 < D := by rw [hmAD] at hm; exact Nat.pos_of_mul_pos_left hm
  have hAeven : 2 ∣ A := by
    have hp : 2 ∣ A*D := by rw [← hmAD]; exact hmeven
    rcases Nat.prime_two.dvd_mul.mp hp with hh | hh
    · exact hh
    · have : D % 2 = 0 := Nat.mod_eq_zero_of_dvd hh
      omega
  have hAD : A.Coprime D := by
    apply hwv.of_dvd
    · rw [hwt,htA]
      exact ⟨4*A, by ring⟩
    · rw [hvD]
      exact dvd_pow_self D (by decide)
  have hforms : (4*A^2+D^2)*(16*A^2+D^2)=x^2 := by
    rw [huw,hwt,htA,hvD] at hz
    rw [hmAD] at hx
    calc
      (4*A^2+D^2)*(16*A^2+D^2) =
          (2*(2*A)^2)^2+(D^2)^2+20*(A*D)^2 := by ring
      _ = z+20*(A*D)^2 := by rw [hz]
      _ = x^2 := hx
  have hformcop := EulerFourPartial.coprime_concordant_forms A D hAD hDodd
  obtain ⟨r,s,hr,hs⟩ := square_factors hformcop hforms
  refine ⟨A,D,⟨hA,hD,hAD,hAeven,hDodd,?_,?_⟩,hmAD⟩
  · exact ⟨r, by simpa [pow_two] using hr⟩
  · exact ⟨s, by simpa [pow_two] using hs⟩

/-- An odd, primitive four-square progression, with common difference `4*m`,
produces the needed primitive auxiliary Pythagorean triangle. -/
theorem from_primitive_odd_progression {a b c e m : ℕ}
    (hm : 0 < m) (hmeven : 2 ∣ m) (hab : a.Coprime b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (hcodd : c % 2 = 1) (heodd : e % 2 = 1)
    (hb : b^2 = a^2+4*m) (hc : c^2 = a^2+8*m)
    (he : e^2 = a^2+12*m) :
    ∃ A D : ℕ, Concordant A D ∧ m = A*D := by
  have habsq : (a^2).Coprime (b^2) := hab.pow 2 2
  rw [hb, Nat.coprime_self_add_right] at habsq
  have hasqm : (a^2).Coprime m := habsq.of_dvd_right (dvd_mul_left m 4)
  have ham : a.Coprime m := hasqm.of_dvd_left (dvd_pow_self a (by decide))
  have hbsqm : (b^2).Coprime m := by
    rw [hb]
    exact (Nat.coprime_add_mul_right_left (a^2) m 4).mpr hasqm
  have hcsqm : (c^2).Coprime m := by
    rw [hc]
    exact (Nat.coprime_add_mul_right_left (a^2) m 8).mpr hasqm
  have hesqm : (e^2).Coprime m := by
    rw [he]
    exact (Nat.coprime_add_mul_right_left (a^2) m 12).mpr hasqm
  have hbm : b.Coprime m := hbsqm.of_dvd_left (dvd_pow_self b (by decide))
  have hcm : c.Coprime m := hcsqm.of_dvd_left (dvd_pow_self c (by decide))
  have hem : e.Coprime m := hesqm.of_dvd_left (dvd_pow_self e (by decide))
  let p := a*b*c*e
  have hpm : p.Coprime m := ((ham.mul_left hbm).mul_left hcm).mul_left hem
  have hpodd : p % 2 = 1 := by
    dsimp [p]
    simp [Nat.mul_mod,haodd,hbodd,hcodd,heodd]
  have hp2 : p.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hpodd)
  have hp16 : p.Coprime 16 := by simpa using hp2.pow_right 4
  have hpcop : p.Coprime (16*m^2) := hp16.mul_right (hpm.pow_right 2)
  let x := a^2+6*m
  let z := a^4+12*a^2*m+16*m^2
  have hzx : z+20*m^2 = x^2 := by dsimp [z,x]; ring
  have hpsq : p^2 = a^2*b^2*c^2*e^2 := by dsimp [p]; ring
  have htri : p^2+(16*m^2)^2=z^2 := by
    rw [hpsq,hb,hc,he]
    dsimp [z]
    ring
  exact from_auxiliary_triangle hm hmeven hpodd hpcop htri hzx


private lemma parity_check : ∀ a b c : Fin 4,
    (a.1^2+c.1^2)%4 = (2*b.1^2)%4 →
    a.1%2 = b.1%2 ∧ c.1%2 = b.1%2 := by decide

/-- Three squares in arithmetic progression have square roots of the same parity. -/
theorem three_square_same_parity {a b c : ℕ} (h : a^2+c^2 = 2*b^2) :
    a%2 = b%2 ∧ c%2 = b%2 := by
  have heq : ((a%4)^2+(c%4)^2)%4 = (2*(b%4)^2)%4 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using
      congrArg (fun n : ℕ => n%4) h
  have hh := parity_check ⟨a%4,Nat.mod_lt _ (by decide)⟩
    ⟨b%4,Nat.mod_lt _ (by decide)⟩ ⟨c%4,Nat.mod_lt _ (by decide)⟩ heq
  dsimp at hh
  omega

/-- A primitive four-square progression has all its roots odd. -/
theorem primitive_progression_odd {a b c e : ℕ}
    (hab : a.Coprime b) (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) :
    a%2=1 ∧ b%2=1 ∧ c%2=1 ∧ e%2=1 := by
  obtain ⟨habpar,hcbpar⟩ := three_square_same_parity h1
  obtain ⟨hbcpar,hecpar⟩ := three_square_same_parity h2
  have hbodd : b%2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · have ha : a%2=0 := by omega
      have h2 : 2 ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero h)
      rw [hab.gcd_eq_one] at h2
      norm_num at h2
    · exact h
  exact ⟨by omega, hbodd, by omega, by omega⟩

private lemma mod_three_check : ∀ a b c e : Fin 3,
    (a.1^2+c.1^2)%3 = (2*b.1^2)%3 →
    (b.1^2+e.1^2)%3 = (2*c.1^2)%3 →
    a.1^2%3 = b.1^2%3 := by decide

/-- In any four-square progression the common difference is divisible by three.
This is the modulo-three statement without any primitiveness hypothesis. -/
theorem four_square_same_residue_mod_three {a b c e : ℕ}
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) :
    a^2 % 3 = b^2 % 3 := by
  have hmod1 : ((a%3)^2+(c%3)^2)%3=(2*(b%3)^2)%3 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using
      congrArg (fun n : ℕ => n%3) h1
  have hmod2 : ((b%3)^2+(e%3)^2)%3=(2*(c%3)^2)%3 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using
      congrArg (fun n : ℕ => n%3) h2
  have hh := mod_three_check ⟨a%3,Nat.mod_lt _ (by decide)⟩
    ⟨b%3,Nat.mod_lt _ (by decide)⟩ ⟨c%3,Nat.mod_lt _ (by decide)⟩
    ⟨e%3,Nat.mod_lt _ (by decide)⟩ hmod1 hmod2
  simpa only [Nat.pow_mod, Nat.mod_mod] using hh

/-- The square of an odd natural number is `1` modulo `8`. -/
theorem odd_square_mod_eight {n : ℕ} (h : n%2=1) : n^2%8=1 := by
  have hh : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  rcases hh with hh | hh | hh | hh <;> simp [Nat.pow_mod, hh]


/-- For a primitive four-square AP, even when its common difference is zero,
that common difference is a multiple of `24`. -/
theorem primitive_gap_divisible_24 {a b c e t : ℕ}
    (hab : a.Coprime b) (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2)
    (hgap : b^2=a^2+t) : 24 ∣ t := by
  obtain ⟨haodd,hbodd,_,_⟩ := primitive_progression_odd hab h1 h2
  have ha8 := odd_square_mod_eight haodd
  have hb8 := odd_square_mod_eight hbodd
  have hab3 := four_square_same_residue_mod_three h1 h2
  have ht8 : t % 8 = 0 := by
    have hh : 1 = (1+t%8)%8 := by
      simpa [Nat.add_mod,ha8,hb8] using congrArg (fun n : ℕ => n%8) hgap
    omega
  have ht3 : t % 3 = 0 := by
    have hh : b^2%3 = (a^2%3+t%3)%3 := by
      simpa [Nat.add_mod] using congrArg (fun n : ℕ => n%3) hgap
    omega
  have hh := (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero ht8) (Nat.dvd_of_mod_eq_zero ht3)
  norm_num at hh ⊢
  exact hh

/-- A primitive increasing four-square progression has common difference
`24*k`, and in the auxiliary construction `m = 6*k`.  The factor `3`
is not needed by the subsequent triangle, but is retained for completeness. -/
theorem from_coprime_ascending_progression {a b c e : ℕ}
    (hab : a.Coprime b) (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2)
    (hlt : a^2 < b^2) :
    ∃ A D : ℕ, Concordant A D ∧ 3 ∣ A*D ∧ b^2=a^2+4*(A*D) := by
  obtain ⟨haodd,hbodd,hcodd,heodd⟩ := primitive_progression_odd hab h1 h2
  let t := b^2-a^2
  have ht : 0 < t := by dsimp [t]; omega
  have hba : b^2 = a^2+t := by dsimp [t]; omega
  have h24 : 24 ∣ t := primitive_gap_divisible_24 hab h1 h2 hba
  obtain ⟨k,hk⟩ := h24
  have hkpos : 0 < k := by rw [hk] at ht; exact Nat.pos_of_mul_pos_left ht
  let m := 6*k
  have hm : 0 < m := by dsimp [m]; positivity
  have hmeven : 2 ∣ m := by dsimp [m]; exact ⟨3*k, by ring⟩
  have hm3 : 3 ∣ m := by dsimp [m]; exact ⟨2*k, by ring⟩
  have hb : b^2 = a^2+4*m := by dsimp [m]; rw [hk] at hba; omega
  have hc : c^2 = a^2+8*m := by omega
  have he : e^2 = a^2+12*m := by omega
  obtain ⟨A,D,hAD,hmAD⟩ :=
    from_primitive_odd_progression hm hmeven hab haodd hbodd hcodd heodd hb hc he
  refine ⟨A,D,hAD,?_,?_⟩
  · rw [←hmAD]; exact hm3
  · simpa [hmAD] using hb



/-- The gcd of the first two roots of a three-square progression divides the
third root, even if the common difference is negative or zero. -/
theorem gcd_dvd_third {a b c : ℕ} (h : a^2+c^2=2*b^2) :
    a.gcd b ∣ c := by
  let g := a.gcd b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgc2 : g^2 ∣ c^2 := by
    have hc : c^2 = 2*b^2-a^2 := by omega
    rw [hc]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgb 2) 2)
      (pow_dvd_pow_of_dvd hga 2)
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hgc2

/-- Consecutive pairs of roots of a three-square AP have the same gcd. -/
theorem gcd_adjacent_eq {a b c : ℕ} (h : a^2+c^2=2*b^2) :
    a.gcd b = b.gcd c := by
  have hac : a.gcd b ∣ c := gcd_dvd_third h
  have hca : c.gcd b ∣ a := gcd_dvd_third (by omega : c^2+a^2=2*b^2)
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_right a b) hac
  · exact Nat.dvd_gcd (by simpa [Nat.gcd_comm] using hca) (Nat.gcd_dvd_left b c)

/-- All consecutive pairs in a four-square AP have the same gcd. -/
theorem gcd_invariant {a b c e : ℕ}
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) :
    a.gcd b = b.gcd c ∧ b.gcd c = c.gcd e :=
  ⟨gcd_adjacent_eq h1, gcd_adjacent_eq h2⟩


/-- If the increment of two squares is coprime to the first root, then the
roots themselves are coprime. -/
theorem coprime_roots_of_square_add {r s t : ℕ}
    (hcop : r.Coprime t) (heq : s^2 = r^2+t) : r.Coprime s := by
  have hsqs : (r^2).Coprime (s^2) := by
    rw [heq, Nat.coprime_self_add_right]
    exact hcop.pow_left 2
  exact hsqs.of_dvd (dvd_pow_self r (by decide)) (dvd_pow_self s (by decide))

/-- In an ordered primitive four-square AP, all four roots are pairwise
coprime.  This also covers the constant case. -/
theorem primitive_roots_pairwise_of_ascending {a b c e t : ℕ}
    (hab : a.Coprime b) (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2)
    (hgap : b^2=a^2+t) :
    a.Coprime b ∧ a.Coprime c ∧ a.Coprime e ∧
      b.Coprime c ∧ b.Coprime e ∧ c.Coprime e := by
  have ht24 : 24 ∣ t := primitive_gap_divisible_24 hab h1 h2 hgap
  have h2t : 2 ∣ t := dvd_trans (by decide : 2∣24) ht24
  have h3t : 3 ∣ t := dvd_trans (by decide : 3∣24) ht24
  have hc : c^2=a^2+2*t := by omega
  have he : e^2=a^2+3*t := by omega
  have hbc : c^2=b^2+t := by omega
  have hbe : e^2=b^2+2*t := by omega
  have hce : e^2=c^2+t := by omega
  have hasqt : (a^2).Coprime t := by
    have hh := hab.pow 2 2
    rw [hgap, Nat.coprime_self_add_right] at hh
    exact hh
  have hat : a.Coprime t := hasqt.of_dvd_left (dvd_pow_self a (by decide))
  have hbsqt : (b^2).Coprime t := by
    rw [hgap, Nat.coprime_add_self_left]
    exact hasqt
  have hbt : b.Coprime t := hbsqt.of_dvd_left (dvd_pow_self b (by decide))
  have hcsqt : (c^2).Coprime t := by
    rw [hc, Nat.coprime_add_mul_right_left]
    exact hasqt
  have hct : c.Coprime t := hcsqt.of_dvd_left (dvd_pow_self c (by decide))
  have hac : a.Coprime c :=
    coprime_roots_of_square_add ((hat.of_dvd_right h2t).mul_right hat) hc
  have hae : a.Coprime e :=
    coprime_roots_of_square_add ((hat.of_dvd_right h3t).mul_right hat) he
  have hbc' : b.Coprime c := coprime_roots_of_square_add hbt hbc
  have hbe' : b.Coprime e :=
    coprime_roots_of_square_add ((hbt.of_dvd_right h2t).mul_right hbt) hbe
  have hce' : c.Coprime e := coprime_roots_of_square_add hct hce
  exact ⟨hab,hac,hae,hbc',hbe',hce'⟩

/-- Primitive four-square progressions have pairwise coprime roots, regardless
of the direction of the progression or whether it is constant. -/
theorem primitive_roots_pairwise {a b c e : ℕ}
    (hab : a.Coprime b) (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) :
    a.Coprime b ∧ a.Coprime c ∧ a.Coprime e ∧
      b.Coprime c ∧ b.Coprime e ∧ c.Coprime e := by
  by_cases hle : a^2 ≤ b^2
  · have hgap : b^2=a^2+(b^2-a^2) := by omega
    exact primitive_roots_pairwise_of_ascending hab h1 h2 hgap
  · have h1rev : e^2+b^2=2*c^2 := by omega
    have h2rev : c^2+a^2=2*b^2 := by omega
    have hltrev : e^2 ≤ c^2 := by omega
    have hec : e.Coprime c := by
      change e.gcd c = 1
      rw [Nat.gcd_comm e c]
      calc
        c.gcd e = a.gcd b := ((gcd_invariant h1 h2).1.trans (gcd_invariant h1 h2).2).symm
        _ = 1 := hab.gcd_eq_one
    have hgap : c^2=e^2+(c^2-e^2) := by omega
    obtain ⟨_,heb,hea,hcb,hca,hba⟩ :=
      primitive_roots_pairwise_of_ascending hec h1rev h2rev hgap
    exact ⟨hba.symm,hca.symm,hea.symm,hcb.symm,heb.symm,hec.symm⟩

/-- Dividing all four roots by the gcd of the first two preserves the AP and
makes the first two roots coprime.  The strict inequality ensures a nonzero
scale, even if the first root is zero. -/
theorem normalize_ascending_progression {a b c e : ℕ}
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) (hlt : a^2<b^2) :
    ∃ a' b' c' e' : ℕ,
      0 < a.gcd b ∧ a'.Coprime b' ∧
      a = a'*(a.gcd b) ∧ b = b'*(a.gcd b) ∧
      c = c'*(a.gcd b) ∧ e = e'*(a.gcd b) ∧
      a'^2+c'^2=2*b'^2 ∧ b'^2+e'^2=2*c'^2 ∧ a'^2<b'^2 := by
  let g := a.gcd b
  have hb : 0 < b := by nlinarith [hlt]
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have hgc : g ∣ c := gcd_dvd_third h1
  have hge : g ∣ e := by
    have hh := gcd_dvd_third h2
    rw [← gcd_adjacent_eq h1] at hh
    exact hh
  obtain ⟨a',b',hcop,ha,hb'⟩ := Nat.exists_coprime a b
  change a = a'*g at ha
  change b = b'*g at hb'
  obtain ⟨c',hc'⟩ := hgc
  obtain ⟨e',he'⟩ := hge
  have hg2 : 0 < g^2 := pow_pos hg 2
  have h1' : a'^2+c'^2=2*b'^2 := by
    apply Nat.mul_left_cancel hg2
    calc
      g^2*(a'^2+c'^2) = a^2+c^2 := by rw [ha,hc']; ring
      _ = 2*b^2 := h1
      _ = g^2*(2*b'^2) := by rw [hb']; ring
  have h2' : b'^2+e'^2=2*c'^2 := by
    apply Nat.mul_left_cancel hg2
    calc
      g^2*(b'^2+e'^2) = b^2+e^2 := by rw [hb',he']; ring
      _ = 2*c^2 := h2
      _ = g^2*(2*c'^2) := by rw [hc']; ring
  have hlt' : a'^2<b'^2 := by
    apply (Nat.mul_lt_mul_left hg2).mp
    calc
      g^2*a'^2 = a^2 := by rw [ha]; ring
      _ < b^2 := hlt
      _ = g^2*b'^2 := by rw [hb']; ring
  refine ⟨a',b',c',e',hg,hcop,ha,hb',?_,?_,h1',h2',hlt'⟩
  · simpa [Nat.mul_comm] using hc'
  · simpa [Nat.mul_comm] using he'

/-- Fully unnormalized, but ordered, input: the positive gcd is tracked in the
original common difference.  This is stronger than mere existence of a pair. -/
theorem from_ascending_progression {a b c e : ℕ}
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) (hlt : a^2<b^2) :
    ∃ A D : ℕ, Concordant A D ∧ 3 ∣ A*D ∧
      b^2 = a^2 + 4*(a.gcd b)^2*(A*D) := by
  obtain ⟨a',b',c',e',hg,hcop,ha,hb,hc,he,h1',h2',hlt'⟩ :=
    normalize_ascending_progression h1 h2 hlt
  obtain ⟨A,D,hAD,h3,hgap⟩ := from_coprime_ascending_progression hcop h1' h2' hlt'
  refine ⟨A,D,hAD,h3,?_⟩
  have ha2 : a^2 = (a.gcd b)^2*a'^2 := by
    conv_lhs => rw [ha]
    ring
  have hb2 : b^2 = (a.gcd b)^2*b'^2 := by
    conv_lhs => rw [hb]
    ring
  calc
    b^2 = (a.gcd b)^2*b'^2 := hb2
    _ = (a.gcd b)^2*(a'^2+4*(A*D)) := by rw [hgap]
    _ = a^2+4*(a.gcd b)^2*(A*D) := by rw [ha2]; ring


/-- Both orientations, with the exact common difference and the same positive
gcd scale.  The squared gcd is necessary when the original roots are not
primitive. -/
theorem from_nonconstant_progression_with_gap {a b c e : ℕ}
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) (hne : a^2 ≠ b^2) :
    ∃ A D : ℕ, Concordant A D ∧ 3 ∣ A*D ∧
      (b^2 = a^2 + 4*(a.gcd b)^2*(A*D) ∨
       a^2 = b^2 + 4*(a.gcd b)^2*(A*D)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨A,D,hAD,h3,hgap⟩ := from_ascending_progression h1 h2 hlt
    exact ⟨A,D,hAD,h3,Or.inl hgap⟩
  · have h1rev : e^2+b^2=2*c^2 := by omega
    have h2rev : c^2+a^2=2*b^2 := by omega
    have hltrev : e^2<c^2 := by omega
    obtain ⟨A,D,hAD,h3,hgap⟩ := from_ascending_progression h1rev h2rev hltrev
    have hgcd : e.gcd c = a.gcd b := by
      rw [Nat.gcd_comm e c]
      exact ((gcd_invariant h1 h2).1.trans (gcd_invariant h1 h2).2).symm
    rw [hgcd] at hgap
    refine ⟨A,D,hAD,h3,Or.inr ?_⟩
    omega

/-- **Normalization implication.** A nonconstant four-square progression,
in either orientation and without any gcd assumption on its roots, produces
positive coprime `A,D` with `A` even, `D` odd, and the two indicated forms
both squares.  In fact `3` divides `A*D`. -/
theorem from_nonconstant_progression {a b c e : ℕ}
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) (hne : a^2 ≠ b^2) :
    ∃ A D : ℕ, Concordant A D ∧ 3 ∣ A*D := by
  obtain ⟨A,D,hAD,h3,_⟩ := from_nonconstant_progression_with_gap h1 h2 hne
  exact ⟨A,D,hAD,h3⟩

/-- The exact requested form of the implication, without an auxiliary definition. -/
theorem four_squares_imply_concordant_forms {a b c e : ℕ}
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) (hne : a^2 ≠ b^2) :
    ∃ A D : ℕ, 0<A ∧ 0<D ∧ A.Coprime D ∧ 2∣A ∧ D%2=1 ∧
      IsSquare (4*A^2+D^2) ∧ IsSquare (16*A^2+D^2) ∧ 3∣A*D := by
  obtain ⟨A,D,hAD,h3⟩ := from_nonconstant_progression h1 h2 hne
  exact ⟨A,D,hAD.1,hAD.2.1,hAD.2.2.1,hAD.2.2.2.1,
    hAD.2.2.2.2.1,hAD.2.2.2.2.2.1,hAD.2.2.2.2.2.2,h3⟩


/-- The exclusion of concordant pairs is a sufficient remaining input
for Fermat's four-square AP theorem in this independent development. -/
theorem fermat_four_squares_of_no_concordant
    (h : ∀ A D : ℕ, ¬ Concordant A D) (a b c e : ℕ)
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) : a^2=b^2 := by
  by_contra hne
  obtain ⟨A,D,hAD,_⟩ := from_nonconstant_progression h1 h2 hne
  exact h A D hAD

/-- The same remaining input implies the four-term square-product instance of
Erdős 672, using the independent equivalence in `EulerFourPartial`. -/
theorem erdos672_four_two_of_no_concordant (h : ∀ A D : ℕ, ¬ Concordant A D) :
    Erdos672.Erdos672With 4 2 :=
  EulerFourPartial.erdos672_four_two_iff_four_squares.mpr
    (fermat_four_squares_of_no_concordant h)

/-- In fact the input excludes all even exponents at length four. -/
theorem erdos672_four_even_of_no_concordant (h : ∀ A D : ℕ, ¬ Concordant A D)
    (l : ℕ) (hl : 2 ∣ l) : Erdos672.Erdos672With 4 l :=
  EulerFourPartial.erdos672_four_even_of_four_squares
    (fermat_four_squares_of_no_concordant h) l hl

#print axioms primitive_triangle_parameters
#print axioms from_auxiliary_triangle
#print axioms normalize_ascending_progression
#print axioms primitive_gap_divisible_24
#print axioms gcd_invariant
#print axioms primitive_roots_pairwise
#print axioms from_nonconstant_progression_with_gap
#print axioms four_squares_imply_concordant_forms
#print axioms erdos672_four_even_of_no_concordant

end ConcordantNormalization
