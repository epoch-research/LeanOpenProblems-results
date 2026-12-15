import Submission.Erdos672FourCubicGlobalReduction

/-!
# An exact primitive square-system reduction for cubic length four

The mixed profile yields a reduced quotient `A/B` with `A` odd, `3 ∤ B`,
and `A.Coprime B`.  Its genus-two equation splits into the two *positive
integer* square identities

```
2*B^3 = 3*A^3 + S^2 = 27*A^3 + T^2,    0 < T < S.
```

Conversely, the shorter primitive square system reconstructs an actual
positive primitive four-term AP with cube product, via
`R=(S-T)/2`, `n=3*R`, `d=T` and `q=6*A*B`.  Thus nonexistence of
this system is **exactly** the missing `(k,l)=(4,3)` case.  This file
proves the equivalence, not the system's nonexistence.  All stronger local
congruences are unconditional necessary conditions, not hypotheses of the
inverse construction.  The placeholder declarations in `Spec` are not used.
-/
namespace Erdos672FourCubicSquareSystem
open Erdos672FourCubicPartial Erdos672FourCubicRows
  Erdos672FourCubicQuotient Erdos672FourCubicReduction
  Erdos672FourCubicPythagorean Erdos672FourCubicLocalSharp
  Erdos672FourCubicRefinedReduction Erdos672FourCubicGlobalReduction

private lemma prime_dvd_distance (p n d i j : ℕ)
    (hp : p.Prime) (hcop : n.Coprime d)
    (hi : p ∣ n+i*d) (hj : p ∣ n+j*d) : p ∣ j-i := by
  have hpd : ¬ p ∣ d := by
    intro hpd
    have hid : p ∣ i*d := dvd_mul_of_dvd_right hpd i
    have hpn : p ∣ n := by
      have hh := Nat.dvd_sub hi hid
      simpa using hh
    have hh := Nat.dvd_gcd hpn hpd
    rw [hcop.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hsub := Nat.dvd_sub hj hi
  have hgap : p ∣ (j-i)*d := by
    rw [Nat.add_sub_add_left, ←Nat.sub_mul] at hsub
    exact hsub
  exact (hp.dvd_mul.mp hgap).resolve_right hpd

/-- Roots attached to endpoints, if odd, are collectively coprime to roots
attached to the two interior terms. -/
theorem endpoints_coprime_interiors {n d a b c e : ℕ}
    (hcop : n.Coprime d)
    (ha : a ∣ n) (hb : b ∣ n+d) (hc : c ∣ n+2*d) (he : e ∣ n+3*d)
    (ha2 : ¬ 2 ∣ a) (he2 : ¬ 2 ∣ e) : (a*e).Coprime (b*c) := by
  by_contra h
  obtain ⟨p,hp,hpA,hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    exact (Nat.prime_two.not_dvd_mul ha2 he2) hpA
  have hpn : ¬ p ∣ 1 := hp.not_dvd_one
  have hpt : ¬ p ∣ 2 := by
    intro h
    have : p = 2 := (Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one
    exact hp2 this
  rcases hp.dvd_mul.mp hpA with hpa | hpe <;>
    rcases hp.dvd_mul.mp hpB with hpb | hpc
  · have h0 : p ∣ n+0*d := by simpa using dvd_trans hpa ha
    have h1 : p ∣ n+1*d := by simpa using dvd_trans hpb hb
    exact hpn (by simpa using prime_dvd_distance p n d 0 1 hp hcop h0 h1)
  · have h0 : p ∣ n+0*d := by simpa using dvd_trans hpa ha
    exact hpt (by simpa using prime_dvd_distance p n d 0 2 hp hcop h0 (dvd_trans hpc hc))
  · have h1 : p ∣ n+1*d := by simpa using dvd_trans hpb hb
    exact hpt (by simpa using prime_dvd_distance p n d 1 3 hp hcop h1 (dvd_trans hpe he))
  · have hh := prime_dvd_distance p n d 2 3 hp hcop (dvd_trans hpc hc) (dvd_trans hpe he)
    exact hpn (by simpa using hh)

private lemma two_dvd_six_cube_of_two_dvd (e : ℕ) (he : 2 ∣ e) : 4 ∣ 6*e^3 := by
  have hh : 2 ∣ e^3 := dvd_pow he (by decide)
  obtain ⟨x,hx⟩ := hh
  refine ⟨3*x,?_⟩
  rw [hx]
  ring

/-- Both endpoint roots are odd in the increasing mixed profile. -/
theorem increasing_endpoints_odd {n d a b e : ℕ}
    (hcop : n.Coprime d) (h0 : n=9*a^3) (h1 : n+d=4*b^3)
    (h3 : n+3*d=6*e^3) : ¬ 2 ∣ a ∧ ¬ 2 ∣ e := by
  have hnd2 : 2 ∣ n+d := by rw [h1]; exact ⟨2*b^3,by ring⟩
  have hn2 : ¬ 2 ∣ n := by
    intro hn2
    have hd2 : 2 ∣ d := by
      have hh := Nat.dvd_sub hnd2 hn2
      simpa using hh
    have hh := Nat.dvd_gcd hn2 hd2
    rw [hcop.gcd_eq_one] at hh
    norm_num at hh
  have hd2 : ¬ 2 ∣ d := by
    intro hd2
    apply hn2
    have hh := Nat.dvd_sub hnd2 hd2
    simpa using hh
  have ha2 : ¬ 2 ∣ a := by
    intro ha2
    apply hn2
    rw [h0]
    exact dvd_mul_of_dvd_right (dvd_pow ha2 (by decide)) _
  have he2 : ¬ 2 ∣ e := by
    intro he2
    have hfirst : 4 ∣ n+d := by rw [h1]; exact dvd_mul_right 4 (b^3)
    have hlast : 4 ∣ n+3*d := by rw [h3]; exact two_dvd_six_cube_of_two_dvd e he2
    have hd4 : 4 ∣ 2*d := by
      have hh := Nat.dvd_sub hlast hfirst
      convert hh using 1; omega
    obtain ⟨x,hx⟩ := hd4
    apply hd2
    exact ⟨x,by omega⟩
  exact ⟨ha2,he2⟩

/-- Both endpoint roots are odd in the reflected mixed profile. -/
theorem decreasing_endpoints_odd {n d a c e : ℕ}
    (hcop : n.Coprime d) (h0 : n=6*a^3) (h2 : n+2*d=4*c^3)
    (h3 : n+3*d=9*e^3) : ¬ 2 ∣ a ∧ ¬ 2 ∣ e := by
  have hn2 : 2 ∣ n := by rw [h0]; exact ⟨3*a^3,by ring⟩
  have hd2 : ¬ 2 ∣ d := by
    intro hd2
    have hh := Nat.dvd_gcd hn2 hd2
    rw [hcop.gcd_eq_one] at hh
    norm_num at hh
  have he2 : ¬ 2 ∣ e := by
    intro he2
    have hlast2 : 2 ∣ n+3*d := by
      rw [h3]
      exact dvd_mul_of_dvd_right (dvd_pow he2 (by decide)) _
    have h3d : 2 ∣ 3*d := by
      have hh := Nat.dvd_sub hlast2 hn2
      simpa using hh
    exact hd2 ((Nat.prime_two.dvd_mul.mp h3d).resolve_left (by decide))
  have ha2 : ¬ 2 ∣ a := by
    intro ha2
    have hfirst : 4 ∣ n := by rw [h0]; exact two_dvd_six_cube_of_two_dvd a ha2
    have hlast : 4 ∣ n+2*d := by rw [h2]; exact dvd_mul_right 4 (c^3)
    have hd4 : 4 ∣ 2*d := by
      have hh := Nat.dvd_sub hlast hfirst
      simpa using hh
    obtain ⟨x,hx⟩ := hd4
    apply hd2
    exact ⟨x,by omega⟩
  exact ⟨ha2,he2⟩

private lemma cube_mod_three (x : ZMod 3) : x^3=x := by
  revert x
  decide

private lemma middle_product_mod_three (a b c : ZMod 3)
    (hb : b ≠ 0) (h : 9*a^3+c^3=8*b^3) : b*c=2 := by
  revert a b c
  decide

/-- Unit and congruence restrictions for the mixed quotient. -/
theorem mixed_root_arithmetic (a b c e : ℕ) (hb : ¬ 3 ∣ b)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    ¬ 3 ∣ b*c ∧ ((a*e:ℕ):ZMod 15561)^3=((b*c:ℕ):ZMod 15561)^3 ∧
      ((a*e:ℕ):ZMod 3)=2 ∧ ((b*c:ℕ):ZMod 3)=2 := by
  obtain ⟨hB,hAB⟩ := mixed_root_quotient_mod_15561 a b c e hb h1 h2
  obtain ⟨_,h9⟩ := mixed_root_quotient_mod_nine a b c e hb h1 h2
  have hmod9 : (a*e)^3 ≡ (b*c)^3 [MOD 9] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 9).mp
    simpa only [Nat.cast_pow] using h9
  have hmod3 : (a*e)^3 ≡ (b*c)^3 [MOD 3] := hmod9.of_dvd (by decide)
  have h3 : ((a*e:ℕ):ZMod 3)^3=((b*c:ℕ):ZMod 3)^3 := by
    have hh := (ZMod.natCast_eq_natCast_iff ((a*e)^3) ((b*c)^3) 3).mpr hmod3
    simpa only [Nat.cast_pow] using hh
  rw [cube_mod_three, cube_mod_three] at h3
  have hb3 : (b:ZMod 3) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff b 3).mp hb
  have h23 : 9*(a:ZMod 3)^3+(c:ZMod 3)^3=8*(b:ZMod 3)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 3)) h2
  have hB2 : ((b*c:ℕ):ZMod 3)=2 := by
    simpa using middle_product_mod_three a b c hb3 h23
  exact ⟨hB,hAB,h3.trans hB2,hB2⟩


/-- A mixed profile carries a primitive quotient with odd numerator. -/
theorem increasing_root_structure {n d a b c e : ℕ}
    (hcop : n.Coprime d) (h0 : n=9*a^3) (h1 : n+d=4*b^3)
    (h2 : n+2*d=c^3) (h3 : n+3*d=6*e^3) :
    ¬ 2 ∣ a*e ∧ (a*e).Coprime (b*c) ∧ ¬ 3 ∣ b*c ∧
    ((a*e:ℕ):ZMod 15561)^3=((b*c:ℕ):ZMod 15561)^3 ∧
    ((a*e:ℕ):ZMod 3)=2 ∧ ((b*c:ℕ):ZMod 3)=2 := by
  obtain ⟨ha2,he2⟩ := increasing_endpoints_odd hcop h0 h1 h3
  have ha : a ∣ n := by rw [h0]; exact ⟨9*a^2,by ring⟩
  have hb : b ∣ n+d := by rw [h1]; exact ⟨4*b^2,by ring⟩
  have hc : c ∣ n+2*d := by rw [h2]; exact ⟨c^2,by ring⟩
  have he : e ∣ n+3*d := by rw [h3]; exact ⟨6*e^2,by ring⟩
  have hcopAB := endpoints_coprime_interiors hcop ha hb hc he ha2 he2
  have hn3 : 3 ∣ n := by rw [h0]; exact ⟨3*a^3,by ring⟩
  have hd3 : ¬ 3 ∣ d := by
    intro hd3
    have hh := Nat.dvd_gcd hn3 hd3
    rw [hcop.gcd_eq_one] at hh
    norm_num at hh
  have hb3 : ¬ 3 ∣ b := by
    intro hb3
    have hh : 3 ∣ n+d := by
      rw [h1]
      exact dvd_mul_of_dvd_right (dvd_pow hb3 (by decide)) _
    apply hd3
    have hh' := Nat.dvd_sub hh hn3
    simpa using hh'
  have heq1 : 2*b^3=e^3+3*a^3 := by nlinarith only [h0,h1,h3]
  have heq2 : 9*a^3+c^3=8*b^3 := by nlinarith only [h0,h1,h2]
  have hh := mixed_root_arithmetic a b c e hb3 heq1 heq2
  exact ⟨Nat.prime_two.not_dvd_mul ha2 he2, hcopAB, hh⟩

/-- The same primitive quotient arithmetic holds after reflecting the AP. -/
theorem decreasing_root_structure {n d a b c e : ℕ}
    (hcop : n.Coprime d) (h0 : n=6*a^3) (h1 : n+d=b^3)
    (h2 : n+2*d=4*c^3) (h3 : n+3*d=9*e^3) :
    ¬ 2 ∣ e*a ∧ (e*a).Coprime (c*b) ∧ ¬ 3 ∣ c*b ∧
    ((e*a:ℕ):ZMod 15561)^3=((c*b:ℕ):ZMod 15561)^3 ∧
    ((e*a:ℕ):ZMod 3)=2 ∧ ((c*b:ℕ):ZMod 3)=2 := by
  obtain ⟨ha2,he2⟩ := decreasing_endpoints_odd hcop h0 h2 h3
  have ha : a ∣ n := by rw [h0]; exact ⟨6*a^2,by ring⟩
  have hb : b ∣ n+d := by rw [h1]; exact ⟨b^2,by ring⟩
  have hc : c ∣ n+2*d := by rw [h2]; exact ⟨4*c^2,by ring⟩
  have he : e ∣ n+3*d := by rw [h3]; exact ⟨9*e^2,by ring⟩
  have hcopAB := endpoints_coprime_interiors hcop ha hb hc he ha2 he2
  have hn3 : 3 ∣ n := by rw [h0]; exact ⟨2*a^3,by ring⟩
  have hd3 : ¬ 3 ∣ d := by
    intro hd3
    have hh := Nat.dvd_gcd hn3 hd3
    rw [hcop.gcd_eq_one] at hh
    norm_num at hh
  have hc3 : ¬ 3 ∣ c := by
    intro hc3
    have hh : 3 ∣ n+2*d := by
      rw [h2]
      exact dvd_mul_of_dvd_right (dvd_pow hc3 (by decide)) _
    have hh' : 3 ∣ 2*d := by
      have hh' := Nat.dvd_sub hh hn3
      simpa using hh'
    exact hd3 ((Nat.prime_three.dvd_mul.mp hh').resolve_left (by decide))
  have heq1 : 2*c^3=a^3+3*e^3 := by nlinarith only [h0,h2,h3]
  have heq2 : 9*e^3+b^3=8*c^3 := by nlinarith only [h1,h2,h3]
  have hh := mixed_root_arithmetic e c b a hc3 heq1 heq2
  refine ⟨Nat.prime_two.not_dvd_mul he2 ha2, ?_, hh⟩
  simpa [Nat.mul_comm] using hcopAB

/-- Two explicit square factors of the genus-two quotient. -/
theorem mixed_square_identities (a b c e t : ℕ)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3)
    (hstep : t+3*a^3=2*e^3 ∨ t+2*e^3=3*a^3) :
    2*(b*c)^3=3*(a*e)^3+(3*a^3+2*e^3)^2 ∧
      2*(b*c)^3=27*(a*e)^3+t^2 := by
  have hc : c^3=3*a^3+4*e^3 := by nlinarith only [h1,h2]
  have hs : 2*(b*c)^3=3*(a*e)^3+(3*a^3+2*e^3)^2 := by
    calc
      2*(b*c)^3=(2*b^3)*c^3 := by ring
      _=(e^3+3*a^3)*(3*a^3+4*e^3) := by rw [h1,hc]
      _=3*(a*e)^3+(3*a^3+2*e^3)^2 := by ring
  refine ⟨hs,?_⟩
  rcases hstep with h | h
  · have hsq := congrArg (fun z : ℕ => z^2) h
    have hmul := congrArg (fun z : ℕ => 6*a^3*z) h
    nlinarith only [hs,hsq,hmul]
  · have hsq := congrArg (fun z : ℕ => z^2) h
    have hmul := congrArg (fun z : ℕ => 4*e^3*z) h
    nlinarith only [hs,hsq,hmul]


/-- A fully integral, primitive strengthening of the positive genus-two
obstruction.  Its nonexistence is not proved here. -/
def PrimitivePositiveSquareQuotient : Prop :=
  ∃ A B S T : ℕ,
    0 < A ∧ 0 < B ∧ 0 < T ∧ T < S ∧
    ¬ 2 ∣ A ∧ A.Coprime B ∧ ¬ 3 ∣ B ∧
    (A:ZMod 3)=2 ∧ (B:ZMod 3)=2 ∧
    (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
    2*B^3=3*A^3+S^2 ∧ 2*B^3=27*A^3+T^2


/-- The congruences in `PrimitivePositiveSquareQuotient` are not needed
for the inverse construction.  This shorter system is therefore already an
exact formulation of the outstanding cubic case. -/
def PrimitivePositiveSquareSystem : Prop :=
  ∃ A B S T : ℕ,
    0 < A ∧ 0 < B ∧ 0 < T ∧ T < S ∧
    ¬ 2 ∣ A ∧ A.Coprime B ∧ ¬ 3 ∣ B ∧
    2*B^3=3*A^3+S^2 ∧ 2*B^3=27*A^3+T^2

theorem square_quotient_gives_square_system
    (h : PrimitivePositiveSquareQuotient) : PrimitivePositiveSquareSystem := by
  obtain ⟨A,B,S,T,hA,hB,hTpos,hTS,hodd,hAB,hB3,_,_,_,hS,hT⟩ := h
  exact ⟨A,B,S,T,hA,hB,hTpos,hTS,hodd,hAB,hB3,hS,hT⟩

private lemma root_positive {m k a : ℕ} (hm : 0 < m) (h : m=k*a^3) : 0 < a := by
  by_contra hh
  have ha : a=0 := by omega
  simp [ha] at h
  omega

/-- An increasing mixed profile yields the primitive square certificate. -/
theorem increasing_profile_gives_square_quotient {n d : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d)
    (h : CubeProfile n d 9 4 1 6) : PrimitivePositiveSquareQuotient := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have h2' : n+2*d=c^3 := by simpa using h2
  have ha := root_positive hn h0
  have hb := root_positive (show 0<n+d by omega) h1
  have hc := root_positive (show 0<n+2*d by omega) h2
  have he := root_positive (show 0<n+3*d by omega) h3
  obtain ⟨hodd,hcopAB,hB3,hAB,hA3,hB3'⟩ :=
    increasing_root_structure hcop h0 h1 h2' h3
  have heq1 : 2*b^3=e^3+3*a^3 := by nlinarith only [h0,h1,h3]
  have heq2 : 9*a^3+c^3=8*b^3 := by nlinarith only [h0,h1,h2']
  have hstep : d+3*a^3=2*e^3 := by nlinarith only [h0,h3]
  obtain ⟨hS,hT⟩ := mixed_square_identities a b c e d heq1 heq2 (Or.inl hstep)
  have hlt : d<3*a^3+2*e^3 := by
    have hh : 0 < a^3 := pow_pos ha _
    omega
  exact ⟨a*e,b*c,3*a^3+2*e^3,d, Nat.mul_pos ha he, Nat.mul_pos hb hc,
    hd,hlt,hodd,hcopAB,hB3,hA3,hB3',hAB,hS,hT⟩

/-- Reflection gives exactly the same primitive square certificate. -/
theorem decreasing_profile_gives_square_quotient {n d : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d)
    (h : CubeProfile n d 6 1 4 9) : PrimitivePositiveSquareQuotient := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have h1' : n+d=b^3 := by simpa using h1
  have ha := root_positive hn h0
  have hb := root_positive (show 0<n+d by omega) h1
  have hc := root_positive (show 0<n+2*d by omega) h2
  have he := root_positive (show 0<n+3*d by omega) h3
  obtain ⟨hodd,hcopAB,hB3,hAB,hA3,hB3'⟩ :=
    decreasing_root_structure hcop h0 h1' h2 h3
  have heq1 : 2*c^3=a^3+3*e^3 := by nlinarith only [h0,h2,h3]
  have heq2 : 9*e^3+b^3=8*c^3 := by nlinarith only [h1',h2,h3]
  have hstep : d+2*a^3=3*e^3 := by nlinarith only [h0,h3]
  obtain ⟨hS,hT⟩ := mixed_square_identities e c b a d heq1 heq2 (Or.inr hstep)
  have hlt : d<3*e^3+2*a^3 := by
    have hh : 0 < a^3 := pow_pos ha _
    omega
  exact ⟨e*a,c*b,3*e^3+2*a^3,d, Nat.mul_pos he ha, Nat.mul_pos hc hb,
    hd,hlt,hodd,hcopAB,hB3,hA3,hB3',hAB,hS,hT⟩

/-- Any primitive four-term perfect power with exponent divisible by three
has the primitive positive square-quotient certificate. -/
theorem product4_power_gives_square_quotient {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hp : product4 n d=q^l) : PrimitivePositiveSquareQuotient := by
  rcases mixed_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h
  · exact increasing_profile_gives_square_quotient hn hd hcop h
  · exact decreasing_profile_gives_square_quotient hn hd hcop h

/-- Failure of the exact specification implies the integral certificate. -/
theorem failure_of_erdos672_four_gives_square_quotient (l : ℕ) (hl : 3 ∣ l)
    (hfailure : ¬ Erdos672.Erdos672With 4 l) : PrimitivePositiveSquareQuotient := by
  have hh : ¬ ∀ n > 0, ∀ d > 0, n.gcd d = 1 →
      ∀ q : ℕ, (∏ i ∈ Finset.range 4, (n + i * d)) ≠ q ^ l := by
    intro h
    exact hfailure ((ExploreAP.erdos_formula_iff 4 l).2 h)
  push Not at hh
  obtain ⟨n,hn,d,hd,hcop,q,hprod⟩ := hh
  rw [range_product4] at hprod
  exact product4_power_gives_square_quotient hn hd hcop hl hprod


private lemma square_parities_mod_two (a b s t : ZMod 2)
    (ha : a ≠ 0) (hs : 2*b^3=3*a^3+s^2)
    (ht : 2*b^3=27*a^3+t^2) : s ≠ 0 ∧ t ≠ 0 := by
  revert a b s t
  decide

/-- The two square identities and coprimality of `A,B` force the square
roots themselves to be coprime. -/
theorem square_roots_coprime (A B S T : ℕ)
    (hodd : ¬ 2 ∣ A) (hAB : A.Coprime B) (hB3 : ¬ 3 ∣ B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    S.Coprime T ∧ ¬ 2 ∣ S ∧ ¬ 2 ∣ T ∧ ¬ 3 ∣ T := by
  have ha2 : (A:ZMod 2) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff A 2).mp hodd
  have hs2 : 2*(B:ZMod 2)^3=3*(A:ZMod 2)^3+(S:ZMod 2)^2 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod 2)) hS
  have ht2 : 2*(B:ZMod 2)^3=27*(A:ZMod 2)^3+(T:ZMod 2)^2 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod 2)) hT
  obtain ⟨hs2,ht2⟩ := square_parities_mod_two A B S T ha2 hs2 ht2
  have hsodd : ¬ 2 ∣ S := by
    intro hh
    exact hs2 ((ZMod.natCast_eq_zero_iff S 2).mpr hh)
  have htodd : ¬ 2 ∣ T := by
    intro hh
    exact ht2 ((ZMod.natCast_eq_zero_iff T 2).mpr hh)
  have ht3 : ¬ 3 ∣ T := by
    intro ht3
    have hh : 3 ∣ 2*B^3 := by
      rw [hT]
      exact dvd_add ⟨9*A^3,by ring⟩ (dvd_pow ht3 (by decide))
    have hBpow : 3 ∣ B^3 := (Nat.prime_three.dvd_mul.mp hh).resolve_left (by decide)
    exact hB3 (Nat.prime_three.dvd_of_dvd_pow hBpow)
  have hST : S.Coprime T := by
    by_contra h
    obtain ⟨p,hp,hpS,hpT⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hp2 : ¬ p ∣ 2 := by
      intro h
      have heq : p=2 := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
      subst p
      exact htodd hpT
    have hp3 : ¬ p ∣ 3 := by
      intro h
      have heq : p=3 := ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one
      subst p
      exact ht3 hpT
    have hp24 : ¬ p ∣ 24 := by
      intro h
      have hh : p ∣ (2:ℕ)^3*3 := by norm_num at h ⊢; exact h
      rcases hp.dvd_mul.mp hh with h | h
      · exact hp2 (hp.dvd_of_dvd_pow h)
      · exact hp3 h
    have hdiff : T^2+24*A^3=S^2 := by nlinarith only [hS,hT]
    have hpA : p ∣ A := by
      have hpS2 : p ∣ S^2 := dvd_pow hpS (by decide)
      have hpT2 : p ∣ T^2 := dvd_pow hpT (by decide)
      rw [←hdiff] at hpS2
      have hh : p ∣ 24*A^3 := by
        have hh := Nat.dvd_sub hpS2 hpT2
        simpa using hh
      exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hh).resolve_left hp24)
    have hpB : p ∣ B := by
      have hh : p ∣ 2*B^3 := by
        rw [hS]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hpA (by decide)) _) (dvd_pow hpS (by decide))
      exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hh).resolve_left hp2)
    have hh := Nat.dvd_gcd hpA hpB
    rw [hAB.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  exact ⟨hST,hsodd,htodd,ht3⟩

/-- Reconstruct a positive primitive four-term cube-product witness from
any primitive positive square-quotient certificate. -/
theorem square_system_gives_primitive_cube_product
    (h : PrimitivePositiveSquareSystem) :
    ∃ n d q : ℕ, 0<n ∧ 0<d ∧ n.Coprime d ∧ product4 n d=q^3 := by
  obtain ⟨A,B,S,T,hA,hB,hTpos,hTS,hodd,hAB,hB3,hS,hT⟩ := h
  obtain ⟨hST,hsodd,htodd,ht3⟩ := square_roots_coprime A B S T hodd hAB hB3 hS hT
  have hsmod : S%2=1 := by
    have hh : S%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hsodd
    omega
  have htmod : T%2=1 := by
    have hh : T%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using htodd
    omega
  let R : ℕ := (S-T)/2
  have hSrepr : S=2*R+T := by
    dsimp [R]
    omega
  have hR : 0<R := by
    dsimp [R]
    omega
  have h2RT : (2*R).Coprime T := by
    apply Nat.coprime_add_self_left.mp
    simpa [←hSrepr] using hST
  have hRT : R.Coprime T := h2RT.of_dvd_left (dvd_mul_left R 2)
  have h3T : (3:ℕ).Coprime T := Nat.prime_three.coprime_iff_not_dvd.mpr ht3
  have hcopn : (3*R).Coprime T := h3T.mul_left hRT
  rw [hSrepr] at hS
  have hRS : R*(R+T)=6*A^3 := by nlinarith only [hS,hT]
  have hFG : (3*R+T)*(3*R+2*T)=4*B^3 := by nlinarith only [hS,hRS]
  refine ⟨3*R,T,6*A*B,by omega,hTpos,hcopn,?_⟩
  unfold product4
  calc
    (3*R)*((3*R)+T)*((3*R)+2*T)*((3*R)+3*T) =
        9*(R*(R+T))*((3*R+T)*(3*R+2*T)) := by ring
    _ = (6*A*B)^3 := by rw [hRS,hFG]; ring

/-- The primitive positive square certificate is an exact reformulation of
failure of the length-four cubic specification. -/
theorem square_quotient_iff_failure_of_erdos672_four_cubed :
    PrimitivePositiveSquareQuotient ↔ ¬ Erdos672.Erdos672With 4 3 := by
  constructor
  · intro hcert hgood
    obtain ⟨n,d,q,hn,hd,hcop,hprod⟩ := square_system_gives_primitive_cube_product
      (square_quotient_gives_square_system hcert)
    have hh := (ExploreAP.erdos_formula_iff 4 3).mp hgood n hn d hd hcop.gcd_eq_one q
    rw [range_product4] at hh
    exact hh hprod
  · intro h
    exact failure_of_erdos672_four_gives_square_quotient 3 (by decide) h

#print axioms square_roots_coprime

/-- Even without the four-prime congruences, the primitive square system is
necessary and sufficient for failure of the length-four cubic statement. -/
theorem square_system_iff_failure_of_erdos672_four_cubed :
    PrimitivePositiveSquareSystem ↔ ¬ Erdos672.Erdos672With 4 3 := by
  constructor
  · intro hcert hgood
    obtain ⟨n,d,q,hn,hd,hcop,hprod⟩ := square_system_gives_primitive_cube_product hcert
    have hh := (ExploreAP.erdos_formula_iff 4 3).mp hgood n hn d hd hcop.gcd_eq_one q
    rw [range_product4] at hh
    exact hh hprod
  · intro h
    exact square_quotient_gives_square_system
      (failure_of_erdos672_four_gives_square_quotient 3 (by decide) h)

/-- Solving the remaining primitive square system is exactly the cubic case. -/
theorem erdos672_four_cubed_iff_no_square_system :
    Erdos672.Erdos672With 4 3 ↔ ¬ PrimitivePositiveSquareSystem := by
  rw [square_system_iff_failure_of_erdos672_four_cubed]
  exact not_not.symm

/-- The cubic case is equivalent to all length-four cases with exponent
multiple of three. -/
theorem erdos672_four_cubed_iff_all_multiples_three :
    Erdos672.Erdos672With 4 3 ↔ ∀ l : ℕ, 3 ∣ l → Erdos672.Erdos672With 4 l := by
  constructor
  · intro hc l hl
    by_contra hf
    exact (square_quotient_iff_failure_of_erdos672_four_cubed.mp
      (failure_of_erdos672_four_gives_square_quotient l hl hf)) hc
  · intro h
    exact h 3 (by decide)

#print axioms square_system_gives_primitive_cube_product
#print axioms square_system_iff_failure_of_erdos672_four_cubed
#print axioms erdos672_four_cubed_iff_no_square_system
#print axioms erdos672_four_cubed_iff_all_multiples_three
#print axioms square_quotient_iff_failure_of_erdos672_four_cubed
#print axioms increasing_profile_gives_square_quotient
#print axioms decreasing_profile_gives_square_quotient
#print axioms product4_power_gives_square_quotient
#print axioms failure_of_erdos672_four_gives_square_quotient
#print axioms increasing_root_structure
#print axioms decreasing_root_structure
#print axioms mixed_square_identities
#print axioms mixed_root_arithmetic
#print axioms endpoints_coprime_interiors
#print axioms increasing_endpoints_odd
#print axioms decreasing_endpoints_odd
end Erdos672FourCubicSquareSystem
