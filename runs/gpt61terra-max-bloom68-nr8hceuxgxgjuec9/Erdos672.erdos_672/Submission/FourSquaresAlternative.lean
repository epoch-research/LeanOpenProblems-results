import Submission.ConcordantNormalization

/-!
# Alternative descent for Fermat's four squares theorem

The normalization of a nonconstant progression to concordant square forms is
in `ConcordantNormalization`.  The descent below is independent of
`ConcordantDescent`: factor the difference of the concordant square roots,
then split a quartic into four pairwise coprime linear factors.  A mod-3 sign
obstruction ensures those factors are positive and hence are themselves four
squares in a smaller progression.
-/

namespace FourSquaresAlternative

open ConcordantNormalization

/-- Coprimality of two linear forms, given coprimality with their coefficient
    difference. -/
private theorem linear_coprime (r s k l : ℤ) (hrs : IsCoprime r s)
    (hd : IsCoprime (r+k*s) (l-k)) : IsCoprime (r+k*s) (r+l*s) := by
  have h := (hd.mul_right (hrs.add_mul_right_left k)).add_mul_right_right 1
  convert h using 1 <;> first | rfl | ring

/-- The four linear factors of the quartic are pairwise coprime. -/
private theorem linear_factors_coprime (r s : ℤ) (hrs : IsCoprime r s)
    (hodd : (r+s)%2=1) (h3 : IsCoprime r 3) :
    IsCoprime (r-3*s) (r-s) ∧ IsCoprime (r-3*s) (r+s) ∧
    IsCoprime (r-3*s) (r+3*s) ∧ IsCoprime (r-s) (r+s) ∧
    IsCoprime (r-s) (r+3*s) ∧ IsCoprime (r+s) (r+3*s) := by
  have hm3 : IsCoprime (r-3*s) 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr (by omega))
  have hm1 : IsCoprime (r-s) 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr (by omega))
  have hp1 : IsCoprime (r+s) 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr hodd)
  have hm33 : IsCoprime (r-3*s) 3 := by
    convert h3.add_mul_right_left (-s) using 1 <;> first | rfl | ring
  have hm34 : IsCoprime (r-3*s) (4:ℤ) := by
    convert hm3.mul_right hm3 using 1; ring
  have hm36 : IsCoprime (r-3*s) (6:ℤ) := by
    convert hm3.mul_right hm33 using 1; ring
  have hm14 : IsCoprime (r-s) (4:ℤ) := by
    convert hm1.mul_right hm1 using 1; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h := linear_coprime r s (-3) (-1) hrs (by convert hm3 using 1 <;> ring)
    convert h using 1 <;> ring
  · have h := linear_coprime r s (-3) 1 hrs (by convert hm34 using 1 <;> ring)
    convert h using 1 <;> ring
  · have h := linear_coprime r s (-3) 3 hrs (by convert hm36 using 1 <;> ring)
    convert h using 1 ; ring
  · have h := linear_coprime r s (-1) 1 hrs (by convert hm1 using 1 <;> ring)
    convert h using 1 <;> ring
  · have h := linear_coprime r s (-1) 3 hrs (by convert hm14 using 1 <;> ring)
    convert h using 1 ; ring
  · have h := linear_coprime r s 1 3 hrs (by convert hp1 using 1 <;> ring)
    convert h using 1 ; ring

/-- Coprime quartic factors are all signed squares. -/
private theorem quartic_signed_squares (r s z : ℤ) (hrs : IsCoprime r s)
    (hodd : (r+s)%2=1) (h3 : IsCoprime r 3)
    (h : z^2=(r^2-s^2)*(r^2-9*s^2)) :
    ∃ a b c e : ℤ,
      ((r-3*s=a^2 ∨ r-3*s= -a^2) ∧
       (r-s=b^2 ∨ r-s= -b^2) ∧
       (r+s=c^2 ∨ r+s= -c^2) ∧
       (r+3*s=e^2 ∨ r+3*s= -e^2)) := by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := linear_factors_coprime r s hrs hodd h3
  have hp : (r-3*s)*(r-s)*(r+s)*(r+3*s)=z^2 := by
    calc
      _ = (r^2-s^2)*(r^2-9*s^2) := by ring
      _ = z^2 := h.symm
  have ha := Int.sq_of_isCoprime ((h01.mul_right h02).mul_right h03)
    (show (r-3*s)*((r-s)*(r+s)*(r+3*s))=z^2 by nlinarith only [hp])
  have hb := Int.sq_of_isCoprime ((h01.symm.mul_right h12).mul_right h13)
    (show (r-s)*((r-3*s)*(r+s)*(r+3*s))=z^2 by nlinarith only [hp])
  have hc := Int.sq_of_isCoprime ((h02.symm.mul_right h12.symm).mul_right h23)
    (show (r+s)*((r-3*s)*(r-s)*(r+3*s))=z^2 by nlinarith only [hp])
  have he := Int.sq_of_isCoprime ((h03.symm.mul_right h13.symm).mul_right h23.symm)
    (show (r+3*s)*((r-3*s)*(r-s)*(r+s))=z^2 by nlinarith only [hp])
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨e,he⟩ := he
  exact ⟨a,b,c,e,ha,hb,hc,he⟩

/-- Over `ZMod 3`, a sum of two squares can vanish only when each vanishes. -/
private theorem square_sum_three_dvd (a b : ℤ) (h : (3:ℤ) ∣ a^2+b^2) :
    (3:ℤ) ∣ b := by
  have hc : ((a^2+b^2 : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) 3).mpr h
  have hc' : (a : ZMod 3)^2 + (b : ZMod 3)^2 = 0 := by
    simpa only [Int.cast_add, Int.cast_pow] using hc
  have hcheck : ∀ x y : ZMod 3, x^2+y^2=0 → y=0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp (hcheck _ _ hc')

/-- A primitive quartic point gives four natural squares in AP with common
    difference `2*s`. The sign of the outer factors is forced by mod 3. -/
private theorem quartic_produces_smaller_progression {r s z : ℕ}
    (hs : 0<s) (hrs : r.Coprime s) (hodd : (r+s)%2=1)
    (h3 : ¬3 ∣ r)
    (h : (z : ℤ)^2=((r : ℤ)^2-(s : ℤ)^2)*((r : ℤ)^2-9*(s : ℤ)^2)) :
    ∃ a b c e : ℕ, a^2+c^2=2*b^2 ∧ b^2+e^2=2*c^2 ∧ b^2=a^2+2*s := by
  have hrsZ : IsCoprime (r:ℤ) (s:ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using hrs
  have h3Z : IsCoprime (r:ℤ) 3 := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hoddZ : ((r:ℤ)+(s:ℤ))%2=1 := by exact_mod_cast hodd
  obtain ⟨a,b,c,e,ha,hb,hc,he⟩ :=
    quartic_signed_squares (r:ℤ) (s:ℤ) (z:ℤ) hrsZ hoddZ h3Z h
  have hsZ : 0 < (s:ℤ) := by exact_mod_cast hs
  have hrZ : 0 ≤ (r:ℤ) := by positivity
  have hepos : (r:ℤ)+3*s=e^2 := by
    rcases he with he | he
    · exact he
    · nlinarith [sq_nonneg e]
  have hapos : (r:ℤ)-3*s=a^2 := by
    rcases ha with ha | ha
    · exact ha
    · exfalso
      have hsum : (3:ℤ) ∣ a^2+e^2 := by
        refine ⟨2*(s:ℤ), ?_⟩
        nlinarith [ha,hepos]
      have h3e : (3:ℤ) ∣ e := square_sum_three_dvd a e hsum
      have h3ep : (3:ℤ) ∣ e^2 := dvd_pow h3e (by decide)
      have h3rp : (3:ℤ) ∣ (r:ℤ)+3*s := by simpa [hepos] using h3ep
      have h3r : (3:ℤ) ∣ (r:ℤ) := by
        have hh := dvd_sub h3rp (dvd_mul_right (3:ℤ) (s:ℤ))
        simpa using hh
      have hu : IsUnit (3:ℤ) := h3Z.symm.isUnit_of_dvd h3r
      norm_num [Int.isUnit_iff] at hu
  have hbpos : (r:ℤ)-s=b^2 := by
    rcases hb with hb | hb
    · exact hb
    · nlinarith [sq_nonneg a, sq_nonneg b]
  have hcpos : (r:ℤ)+s=c^2 := by
    rcases hc with hc | hc
    · exact hc
    · nlinarith [sq_nonneg c]
  have h1z : a^2+c^2=2*b^2 := by nlinarith only [hapos,hbpos,hcpos]
  have h2z : b^2+e^2=2*c^2 := by nlinarith only [hbpos,hcpos,hepos]
  have hgapz : b^2=a^2+2*(s:ℤ) := by nlinarith only [hapos,hbpos]
  have h1 : a.natAbs^2+c.natAbs^2=2*b.natAbs^2 := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Int.natCast_natAbs,sq_abs] using h1z
  have h2 : b.natAbs^2+e.natAbs^2=2*c.natAbs^2 := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Int.natCast_natAbs,sq_abs] using h2z
  have hgap : b.natAbs^2=a.natAbs^2+2*s := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Int.natCast_natAbs,sq_abs] using hgapz
  exact ⟨a.natAbs,b.natAbs,c.natAbs,e.natAbs,h1,h2,hgap⟩

/-- If a coprime product is three times a square and the second factor is
    divisible by three, the first is a square and the second three times one. -/
private theorem separate_three_square {u v A : ℕ}
    (huv : u.Coprime v) (h : u*v=3*A^2) (h3v : 3∣v) :
    ∃ r s : ℕ, u=r^2 ∧ v=3*s^2 ∧ A=r*s ∧ r.Coprime s ∧ ¬3∣r := by
  obtain ⟨w,hw⟩ := h3v
  have huw : u.Coprime w := by
    apply huv.of_dvd_right
    rw [hw]
    exact ⟨3, by ring⟩
  have hprod : u*w=A^2 := by
    rw [hw] at h
    nlinarith only [h]
  obtain ⟨r,s,hu,hs⟩ := square_factors huw hprod
  have hrsa : r*s=A := by
    apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    rw [hu,hs] at hprod
    nlinarith only [hprod]
  have hrs : r.Coprime s := by
    apply huw.of_dvd
    · rw [hu]; exact dvd_pow_self r (by decide)
    · rw [hs]; exact dvd_pow_self s (by decide)
  have hr3 : ¬3∣r := by
    intro hr3
    have hu3 : 3∣u := by rw [hu]; exact dvd_pow hr3 (by decide)
    have hg := Nat.dvd_gcd hu3 (show 3∣v by rw [hw]; exact dvd_mul_right 3 w)
    rw [huv.gcd_eq_one] at hg
    norm_num at hg
  refine ⟨r,s,hu,?_,hrsa.symm,hrs,hr3⟩
  rw [hw,hs]

/-- Splitting a product of coprime factors equal to three times a square. -/
private theorem split_three_square {u v A : ℕ} (huv : u.Coprime v)
    (h : u*v=3*A^2) :
    ∃ r s : ℕ, (u=r^2 ∧ v=3*s^2 ∨ v=r^2 ∧ u=3*s^2) ∧
      A=r*s ∧ r.Coprime s ∧ ¬3∣r := by
  have h3 : 3∣u*v := by rw [h]; exact dvd_mul_right 3 _
  rcases Nat.prime_three.dvd_mul.mp h3 with h3u | h3v
  · have h' : v*u=3*A^2 := by simpa [Nat.mul_comm] using h
    obtain ⟨r,s,hv,hu,hA,hrs,h3r⟩ := separate_three_square huv.symm h' h3u
    exact ⟨r,s,Or.inr ⟨hv,hu⟩,hA,hrs,h3r⟩
  · obtain ⟨r,s,hu,hv,hA,hrs,h3r⟩ := separate_three_square huv h h3v
    exact ⟨r,s,Or.inl ⟨hu,hv⟩,hA,hrs,h3r⟩

private theorem odd_square_sum_imp_odd_sum (r s : ℕ)
    (h : (r^2+3*s^2)%2=1) : (r+s)%2=1 := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
  simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hr,hs] at h ⊢

/-- The single descent step. It uses the normalization bridge only after
    producing a new four-square progression with smaller difference. -/
theorem concordant_descent_quartic {A D : ℕ} (h : Concordant A D) :
    ∃ A' D' : ℕ, Concordant A' D' ∧ A'*D' < A*D := by
  obtain ⟨hA,hD,hAD,hAeven,hDodd,⟨C,hC⟩,⟨E,hE⟩⟩ := h
  have hCeq : C^2=4*A^2+D^2 := by nlinarith [hC]
  have hEeq : E^2=16*A^2+D^2 := by nlinarith [hE]
  have hCE : C.Coprime E := by
    have hsquare : (C^2).Coprime (E^2) := by
      rw [hCeq,hEeq]
      exact EulerFourPartial.coprime_concordant_forms A D hAD hDodd
    exact hsquare.of_dvd (dvd_pow_self C (by decide)) (dvd_pow_self E (by decide))
  have hCodd : C%2=1 := by
    have hsquare : C^2%2=1 := by
      rw [hCeq]
      simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hDodd]
    rcases Nat.mod_two_eq_zero_or_one C with hh | hh
    · simp [Nat.pow_mod,hh] at hsquare
    · exact hh
  have hEodd : E%2=1 := by
    have hsquare : E^2%2=1 := by
      rw [hEeq]
      simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hDodd]
    rcases Nat.mod_two_eq_zero_or_one E with hh | hh
    · simp [Nat.pow_mod,hh] at hsquare
    · exact hh
  have hAsq : 0 < A^2 := pow_pos hA 2
  have hCltE : C<E := by nlinarith only [hCeq,hEeq,hAsq]
  have h2sum : 2∣E+C := Nat.dvd_of_mod_eq_zero (by omega)
  have h2diff : 2∣E-C := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u,hu⟩ := h2sum
  obtain ⟨v,hv⟩ := h2diff
  have hEu : E=u+v := by omega
  have hCu : C+v=u := by omega
  have huv : u.Coprime v := by
    let g := u.gcd v
    have hgu : g∣u := Nat.gcd_dvd_left u v
    have hgv : g∣v := Nat.gcd_dvd_right u v
    have hgE : g∣E := by rw [hEu]; exact dvd_add hgu hgv
    have hgC : g∣C := by
      have hCsub : C=u-v := by omega
      rw [hCsub]
      exact Nat.dvd_sub hgu hgv
    have hg : g∣E.gcd C := Nat.dvd_gcd hgE hgC
    rw [hCE.symm.gcd_eq_one] at hg
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hg)
  have hEuZ : (E:ℤ)=(u:ℤ)+(v:ℤ) := by exact_mod_cast hEu
  have hCuZ : (C:ℤ)=(u:ℤ)-(v:ℤ) := by
    have hh : (C:ℤ)+(v:ℤ)=(u:ℤ) := by exact_mod_cast hCu
    linarith
  have hCeqZ : (C:ℤ)^2=4*(A:ℤ)^2+(D:ℤ)^2 := by exact_mod_cast hCeq
  have hEeqZ : (E:ℤ)^2=16*(A:ℤ)^2+(D:ℤ)^2 := by exact_mod_cast hEeq
  have huvZ : (u:ℤ)*(v:ℤ)=3*(A:ℤ)^2 := by
    rw [hEuZ] at hEeqZ
    rw [hCuZ] at hCeqZ
    nlinarith only [hEeqZ,hCeqZ]
  have hprod : u*v=3*A^2 := by exact_mod_cast huvZ
  obtain ⟨r,s,hor,hArs,hrs,hr3⟩ := split_three_square huv hprod
  have hrsprod : 0<r*s := by rw [← hArs]; exact hA
  have hrpos : 0<r := Nat.pos_of_mul_pos_right hrsprod
  have hspos : 0<s := Nat.pos_of_mul_pos_left hrsprod
  have hsumeven : (r^2+3*s^2)%2=1 := by
    have hh : (u+v)%2=1 := by rw [←hEu]; exact hEodd
    rcases hor with ⟨hu',hv'⟩ | ⟨hv',hu'⟩
    · simpa [hu',hv'] using hh
    · simpa [hu',hv',Nat.add_comm] using hh
  have hodd : (r+s)%2=1 := odd_square_sum_imp_odd_sum r s hsumeven
  have hdiff : ((r:ℤ)^2-3*(s:ℤ)^2)^2=(C:ℤ)^2 := by
    have hh : ((u:ℤ)-(v:ℤ))^2=(C:ℤ)^2 := by rw [hCuZ]
    rcases hor with ⟨hu',hv'⟩ | ⟨hv',hu'⟩
    · have huZ : (u:ℤ)=(r:ℤ)^2 := by exact_mod_cast hu'
      have hvZ : (v:ℤ)=3*(s:ℤ)^2 := by exact_mod_cast hv'
      rw [huZ,hvZ] at hh
      exact hh
    · have hvZ : (v:ℤ)=(r:ℤ)^2 := by exact_mod_cast hv'
      have huZ : (u:ℤ)=3*(s:ℤ)^2 := by exact_mod_cast hu'
      rw [huZ,hvZ] at hh
      nlinarith only [hh]
  have hquartic : (D:ℤ)^2=((r:ℤ)^2-(s:ℤ)^2)*((r:ℤ)^2-9*(s:ℤ)^2) := by
    rw [hArs] at hCeqZ
    push_cast at hCeqZ
    nlinarith only [hdiff,hCeqZ]
  obtain ⟨a,b,c,e,h1,h2,hgap⟩ :=
    quartic_produces_smaller_progression hspos hrs hodd hr3 hquartic
  have hlt : a^2<b^2 := by rw [hgap]; omega
  obtain ⟨A',D',hAD',_,hgap'⟩ := from_ascending_progression h1 h2 hlt
  have hb : 0<b := by nlinarith only [hlt]
  have hg : 0<a.gcd b := Nat.gcd_pos_of_pos_right a hb
  have hg2 : 1 ≤ (a.gcd b)^2 := by have hh := pow_pos hg 2; omega
  have hmul : A'*D' ≤ (a.gcd b)^2*(A'*D') := by
    simpa using Nat.mul_le_mul_right (A'*D') hg2
  have hsle : s ≤ A*D := by
    rw [hArs]
    have hr : 1 ≤ r := by omega
    have hd : 1 ≤ D := by omega
    have h1 := Nat.mul_le_mul_right s hr
    have h2 := Nat.mul_le_mul_left (r*s) hd
    nlinarith only [h1,h2]
  refine ⟨A',D',hAD',?_⟩
  nlinarith only [hgap,hgap',hmul,hsle,hspos]

/-- Infinite descent on the product of the concordant parameters. -/
theorem no_concordant (A D : ℕ) : ¬ Concordant A D := by
  have hnone : ∀ n : ℕ, ∀ A D : ℕ, A*D=n → ¬ Concordant A D := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A D hAD h
      obtain ⟨a,d,ha,hs⟩ := concordant_descent_quartic h
      apply ih (a*d) (by omega) a d rfl ha
  exact hnone (A*D) A D rfl

/-- **Fermat's four-square arithmetic progression theorem**, for naturals. -/
theorem fermat_four_squares_nat (a b c e : ℕ)
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) : a^2=b^2 :=
  fermat_four_squares_of_no_concordant no_concordant a b c e h1 h2

/-- **Fermat's four-square arithmetic progression theorem**, for integers. -/
theorem fermat_four_squares_int (a b c e : ℤ)
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) : a^2=b^2 := by
  have hn1 : a.natAbs^2+c.natAbs^2=2*b.natAbs^2 := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
      Int.natCast_natAbs,sq_abs] using h1
  have hn2 : b.natAbs^2+e.natAbs^2=2*c.natAbs^2 := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
      Int.natCast_natAbs,sq_abs] using h2
  have hn := fermat_four_squares_nat a.natAbs b.natAbs c.natAbs e.natAbs hn1 hn2
  have hz : (a.natAbs:ℤ)^2=(b.natAbs:ℤ)^2 := by exact_mod_cast hn
  simpa only [Int.natCast_natAbs,sq_abs] using hz

/-- The entire progression is constant, including both remaining squares. -/
theorem fermat_four_squares_all_equal (a b c e : ℤ)
    (h1 : a^2+c^2=2*b^2) (h2 : b^2+e^2=2*c^2) :
    a^2=b^2 ∧ b^2=c^2 ∧ c^2=e^2 := by
  have hab := fermat_four_squares_int a b c e h1 h2
  constructor
  · exact hab
  · constructor <;> nlinarith

/-- Equivalently, any common difference for four integer squares is zero. -/
theorem four_integer_squares_difference_zero (a b c e δ : ℤ)
    (h0 : b^2=a^2+δ) (h1 : c^2=b^2+δ) (h2 : e^2=c^2+δ) : δ=0 := by
  have hfirst : a^2+c^2=2*b^2 := by linarith
  have hsecond : b^2+e^2=2*c^2 := by linarith
  have heq := fermat_four_squares_int a b c e hfirst hsecond
  linarith

/-- Euler's four-factor theorem, with no coprimality hypothesis. -/
theorem euler_four_square_product (n d q : ℕ) (hn : 0<n) (hd : 0<d) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^2 :=
  EulerFourPartial.euler_iff_four_squares.mpr fermat_four_squares_nat n d q hn hd

/-- The `(4,2)` instance of the specification, without placeholder axioms. -/
theorem erdos672_four_two : Erdos672.Erdos672With 4 2 :=
  erdos672_four_two_of_no_concordant no_concordant

/-- In fact all even exponents are excluded for four terms. -/
theorem erdos672_four_even (l : ℕ) (hl : 2 ∣ l) : Erdos672.Erdos672With 4 l :=
  erdos672_four_even_of_no_concordant no_concordant l hl

#print axioms concordant_descent_quartic
#print axioms no_concordant
#print axioms fermat_four_squares_nat
#print axioms fermat_four_squares_int
#print axioms fermat_four_squares_all_equal
#print axioms four_integer_squares_difference_zero
#print axioms euler_four_square_product
#print axioms erdos672_four_two
#print axioms erdos672_four_even

end FourSquaresAlternative
