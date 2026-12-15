import Submission.Erdos672CubicDescent
import Submission.ExploreAP

/-!
# Consequences for cubic arithmetic progressions and Erdős 672

The cube-progression theorem is proved independently in
`Erdos672CubicDescent`.  Importing the specification below is only to state
specific instances; the admitted declarations in that file are not used.
-/

open scoped BigOperators

namespace Erdos672CubicApplications

open Erdos672CubicDescent

/-- Any arithmetic progression of powers with exponent divisible by 3 is
constant, unless its middle term is zero. -/
theorem powers_multiple_three_AP (l : ℕ) (hl : 3 ∣ l) (a b c : ℚ)
    (h : a^l+c^l=2*b^l) :
    (a^l=b^l ∧ b^l=c^l) ∨ (b^l=0 ∧ a^l= -(c^l)) := by
  obtain ⟨t,rfl⟩ := hl
  have hc : (a^t)^3+(c^t)^3=2*(b^t)^3 := by
    simpa only [← pow_mul, Nat.mul_comm] using h
  rcases rational_cubes_in_arithmetic_progression (a^t) (b^t) (c^t) hc with
    ⟨h1,h2⟩ | ⟨h1,h2⟩
  · left
    have h1' : a^(t*3)=b^(t*3) := by
      simpa only [pow_mul] using congrArg (fun z : ℚ => z^3) h1
    have h2' : b^(t*3)=c^(t*3) := by
      simpa only [pow_mul] using congrArg (fun z : ℚ => z^3) h2
    simpa only [Nat.mul_comm 3 t] using And.intro h1' h2'
  · right
    have h1' : b^(t*3)=0 := by
      rw [pow_mul,h1]
      norm_num
    have h2' : a^(t*3)= -(c^(t*3)) := by
      simp only [pow_mul]
      rw [h2]
      ring
    simpa only [Nat.mul_comm 3 t] using And.intro h1' h2'

/-- Positive nonconstant rational terms cannot all belong to one power
class when the exponent is a multiple of 3. -/
theorem no_common_powerclass_in_positive_AP
    (l : ℕ) (hl : 3 ∣ l) (G₀ G₁ G₂ C x₀ x₁ x₂ : ℚ)
    (hC : C ≠ 0) (hpos : 0 < G₁) (hstep : G₀ < G₁)
    (hAP : G₀+G₂=2*G₁)
    (h₀ : G₀=C*x₀^l) (h₁ : G₁=C*x₁^l) (h₂ : G₂=C*x₂^l) : False := by
  have heq0 : C*(x₀^l+x₂^l)=C*(2*x₁^l) := by
    nlinarith [hAP,h₀,h₁,h₂]
  have heq : x₀^l+x₂^l=2*x₁^l := mul_left_cancel₀ hC heq0
  rcases powers_multiple_three_AP l hl x₀ x₁ x₂ heq with ⟨he,_⟩ | ⟨he,_⟩
  · rw [he] at h₀
    linarith
  · rw [he] at h₁
    simp at h₁
    linarith

/-- A nonconstant progression of three positive cubic powers is impossible. -/
theorem no_nonconstant_positive_cubes (a b c : ℚ)
    (hpos : 0 < b^3) (hne : a^3 ≠ b^3) (h : a^3+c^3=2*b^3) : False := by
  rcases rational_cubes_in_arithmetic_progression a b c h with ⟨h1,_⟩ | ⟨h1,_⟩
  · exact hne (by rw [h1])
  · rw [h1] at hpos
    norm_num at hpos

/-- The exceptional 2-adic split `2a³, b³, 4c³` is incompatible with
positive endpoints in an arithmetic progression. -/
theorem no_positive_two_four_cube_pattern (a b c : ℚ)
    (ha : 0 < a) (hc : 0 < c)
    (h : 2*a^3+4*c^3=2*b^3) : False := by
  have hap : (-a)^3+b^3=2*c^3 := by nlinarith [h]
  rcases rational_cubes_in_arithmetic_progression (-a) c b hap with ⟨h1,_⟩ | ⟨h1,_⟩
  · linarith
  · linarith

/-- In a cube product, three pairwise coprime natural factors are each
cubes. -/
theorem cubes_of_pairwise_coprime_factors (A B C q : ℕ)
    (hAB : A.Coprime B) (hAC : A.Coprime C) (hBC : B.Coprime C)
    (hprod : A*B*C=q^3) :
    ∃ a b c : ℕ, A=a^3 ∧ B=b^3 ∧ C=c^3 := by
  have hA : A.Coprime (B*C) := hAB.mul_right hAC
  have hB : B.Coprime (A*C) := hAB.symm.mul_right hBC
  have hC : C.Coprime (A*B) := hAC.symm.mul_right hBC.symm
  have hgA : IsUnit (gcd A (B*C)) := by simpa [hA.gcd_eq_one]
  have hgB : IsUnit (gcd B (A*C)) := by simpa [hB.gcd_eq_one]
  have hgC : IsUnit (gcd C (A*B)) := by simpa [hC.gcd_eq_one]
  have hAprod : A*(B*C)=q^3 := by simpa [Nat.mul_assoc] using hprod
  have hBprod : B*(A*C)=q^3 := by
    calc
      _ = A*B*C := by ring
      _ = q^3 := hprod
  have hCprod : C*(A*B)=q^3 := by
    calc
      _ = A*B*C := by ring
      _ = q^3 := hprod
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow hgA hAprod
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow hgB hBprod
  obtain ⟨c,hc⟩ := exists_eq_pow_of_mul_eq_pow hgC hCprod
  exact ⟨a,b,c,ha,hb,hc⟩

/-- Three positive consecutive terms, with each adjacent pair coprime,
cannot have a cube product. The even-endpoint case is reduced to the
signed `2a³,b³,4c³` pattern. -/
theorem three_coprime_AP_terms_not_cube (A B C q : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAB : A.Coprime B) (hBC : B.Coprime C)
    (hap : A+C=2*B) (hne : A ≠ B) : A*B*C ≠ q^3 := by
  intro hp
  rcases Nat.mod_two_eq_zero_or_one A with hAeven | hAodd
  · have h2A : 2 ∣ A := Nat.dvd_of_mod_eq_zero hAeven
    have hCeven : C % 2 = 0 := by omega
    have h2C : 2 ∣ C := Nat.dvd_of_mod_eq_zero hCeven
    have hBodd : B % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one B with h0 | h1
      · have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero h0
        have hh : 2 ∣ A.gcd B := Nat.dvd_gcd h2A h2B
        rw [hAB.gcd_eq_one] at hh
        norm_num at hh
      · exact h1
    obtain ⟨a,ha⟩ := h2A
    obtain ⟨c,hc⟩ := h2C
    have hBsum : B=a+c := by omega
    have haA : a ∣ A := by rw [ha]; exact ⟨2,by ring⟩
    have hcC : c ∣ C := by rw [hc]; exact ⟨2,by ring⟩
    have haB : a.Coprime B := hAB.of_dvd_left haA
    have hcB : c.Coprime B := hBC.symm.of_dvd_left hcC
    have hac : a.Coprime c := by
      apply Nat.coprime_add_self_right.mp
      simpa [hBsum, Nat.add_comm] using haB
    have h2q3 : 2 ∣ q^3 := by
      rw [← hp]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (show 2 ∣ A from ⟨a,ha⟩) B) C
    have h2q : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow h2q3
    obtain ⟨r,hr⟩ := h2q
    have hred : a*B*c=2*r^3 := by
      rw [ha,hc,hr] at hp
      nlinarith only [hp]
    have hsplit : a % 2 = 0 ∨ c % 2 = 0 := by omega
    rcases hsplit with hae | hce
    · obtain ⟨a0,ha0⟩ := Nat.dvd_of_mod_eq_zero hae
      have ha0a : a0 ∣ a := by rw [ha0]; exact ⟨2,by ring⟩
      have ha0B : a0.Coprime B := haB.of_dvd_left ha0a
      have ha0c : a0.Coprime c := hac.of_dvd_left ha0a
      have hred' : a0*B*c=r^3 := by rw [ha0] at hred; nlinarith only [hred]
      obtain ⟨u,v,w,hu,hv,hw⟩ :=
        cubes_of_pairwise_coprime_factors a0 B c r ha0B ha0c hcB.symm hred'
      have hu_pos : 0 < u := by
        by_contra hn
        have hu0 : u=0 := by omega
        simp [hu0] at hu
        omega
      have hw_pos : 0 < w := by
        by_contra hn
        have hw0 : w=0 := by omega
        simp [hw0] at hw
        omega
      have hpatt : 2*w^3+4*u^3=2*v^3 := by
        rw [ha,hc,ha0,hu,hv,hw] at hap
        nlinarith only [hap]
      have hpattQ : 2*(w:ℚ)^3+4*(u:ℚ)^3=2*(v:ℚ)^3 := by exact_mod_cast hpatt
      exact no_positive_two_four_cube_pattern w v u (by exact_mod_cast hw_pos)
        (by exact_mod_cast hu_pos) hpattQ
    · obtain ⟨c0,hc0⟩ := Nat.dvd_of_mod_eq_zero hce
      have hc0c : c0 ∣ c := by rw [hc0]; exact ⟨2,by ring⟩
      have hc0B : c0.Coprime B := hcB.of_dvd_left hc0c
      have hac0 : a.Coprime c0 := hac.of_dvd_right hc0c
      have hred' : a*B*c0=r^3 := by rw [hc0] at hred; nlinarith only [hred]
      obtain ⟨u,v,w,hu,hv,hw⟩ :=
        cubes_of_pairwise_coprime_factors a B c0 r haB hac0 hc0B.symm hred'
      have hu_pos : 0 < u := by
        by_contra hn
        have hu0 : u=0 := by omega
        simp [hu0] at hu
        omega
      have hw_pos : 0 < w := by
        by_contra hn
        have hw0 : w=0 := by omega
        simp [hw0] at hw
        omega
      have hpatt : 2*u^3+4*w^3=2*v^3 := by
        rw [ha,hc,hc0,hu,hv,hw] at hap
        nlinarith only [hap]
      have hpattQ : 2*(u:ℚ)^3+4*(w:ℚ)^3=2*(v:ℚ)^3 := by exact_mod_cast hpatt
      exact no_positive_two_four_cube_pattern u v w (by exact_mod_cast hu_pos)
        (by exact_mod_cast hw_pos) hpattQ
  · have h2A : ¬2 ∣ A := by
      intro h
      have hm := Nat.mod_eq_zero_of_dvd h
      omega
    have hA2 : A.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2A).symm
    have hAsum : A.Coprime (2*B) := hA2.mul_right hAB
    have hAC : A.Coprime C := by
      apply Nat.coprime_add_self_right.mp
      rw [Nat.add_comm C A,hap]
      exact hAsum
    obtain ⟨a,b,c,ha,hb,hc⟩ := cubes_of_pairwise_coprime_factors A B C q hAB hAC hBC hp
    have hnat : a^3+c^3=2*b^3 := by rw [← ha,← hb,← hc]; exact hap
    have hQ : (a:ℚ)^3+(c:ℚ)^3=2*(b:ℚ)^3 := by exact_mod_cast hnat
    have hpos : 0 < (b:ℚ)^3 := by rw [← Nat.cast_pow, ← hb]; exact_mod_cast hB
    have hneQ : (a:ℚ)^3 ≠ (b:ℚ)^3 := by
      intro hh
      have hh' : a^3=b^3 := by exact_mod_cast hh
      apply hne
      rw [ha,hb]
      exact hh'
    exact no_nonconstant_positive_cubes a b c hpos hneQ hQ

/-- A primitive positive three-term progression cannot have a cube product. -/
theorem primitive_three_term_product_not_cube (n d q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) :
    n*(n+d)*(n+2*d) ≠ q^3 := by
  have hnd : n.Coprime d := hcop
  have hAB : n.Coprime (n+d) := by
    simpa [Nat.add_comm] using (Nat.coprime_add_self_right.mpr hnd)
  have hBd : (n+d).Coprime d := Nat.coprime_add_self_left.mpr hnd
  have hBC : (n+d).Coprime (n+2*d) := by
    have h := Nat.coprime_add_self_right.mpr hBd
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, two_mul] using h
  apply three_coprime_AP_terms_not_cube n (n+d) (n+2*d) q
  · omega
  · omega
  · omega
  · exact hAB
  · exact hBC
  · omega
  · omega

/-- The length-three product obstruction in fact needs no coprimality
assumption, for any exponent divisible by 3. -/
theorem positive_three_term_nat_product_not_multiple_three
    (n d q l : ℕ) (hn : 0 < n) (hd : 0 < d) (hl : 3 ∣ l) :
    n*(n+d)*(n+2*d) ≠ q^l := by
  intro h
  have hnQ : (0:ℚ) < n := by exact_mod_cast hn
  have hdQ : (0:ℚ) < d := by exact_mod_cast hd
  apply positive_rational_AP_product_not_multiple_three l hl
    (n:ℚ) ((n:ℚ)+d) ((n:ℚ)+2*d) (q:ℚ)
    hnQ (by positivity) (by positivity) (by ring) (by linarith)
  exact_mod_cast h

/-- Every positive primitive three-term progression has product not an `l`th
power when `3 ∣ l`. This includes every odd multiple of three. -/
theorem erdos672_three_multiple_three (l : ℕ) (hl : 3 ∣ l) :
    Erdos672.Erdos672With 3 l := by
  apply (ExploreAP.erdos_formula_iff 3 l).2
  intro n hn d hd hcop q
  obtain ⟨t,rfl⟩ := hl
  intro h
  apply primitive_three_term_product_not_cube n d (q^t) hn hd hcop
  simp only [Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.zero_mul, Nat.add_zero, one_mul] at h
  simpa only [Nat.mul_comm 3 t, pow_mul] using h

/-- The cubic length-three instance of the specification. -/
theorem erdos672_three_three : Erdos672.Erdos672With 3 3 :=
  erdos672_three_multiple_three 3 (dvd_refl 3)

/-- One higher odd-exponent instance of the same theorem. -/
theorem erdos672_three_nine : Erdos672.Erdos672With 3 9 :=
  erdos672_three_multiple_three 9 (by decide)

/-- The six terms at relative indices `0,3,5,9,10,12` have noncube
product, independently of the gcd of start and step. -/
theorem sparse_six_product_not_cube (n d q : ℚ) (hn : 0 < n) (hd : 0 < d) :
    n*(n+3*d)*(n+5*d)*(n+9*d)*(n+10*d)*(n+12*d) ≠ q^3 := by
  let A := n*(n+9*d)
  let B := (n+3*d)*(n+10*d)
  let C := (n+5*d)*(n+12*d)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hap : A+C=2*B := by dsimp [A,B,C]; ring
  have hdiff : B-A=4*n*d+30*d^2 := by dsimp [A,B]; ring
  have hdiffpos : 0 < 4*n*d+30*d^2 := by positivity
  have hne : A ≠ B := by linarith
  intro hprod
  apply positive_rational_AP_product_not_cube A B C q hA hB hC hap hne
  calc
    A*B*C = n*(n+3*d)*(n+5*d)*(n+9*d)*(n+10*d)*(n+12*d) := by
      dsimp [A,B,C]; ring
    _ = q^3 := hprod

/-- A second sparse noncube block, at relative indices `5,6,9,10,15,18`. -/
theorem sparse_six_product_not_cube_second (n d q : ℚ)
    (hn : 0 < n) (hd : 0 < d) :
    (n+5*d)*(n+6*d)*(n+9*d)*(n+10*d)*(n+15*d)*(n+18*d) ≠ q^3 := by
  let A := (n+9*d)*(n+10*d)
  let B := (n+6*d)*(n+15*d)
  let C := (n+5*d)*(n+18*d)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hap : A+C=2*B := by dsimp [A,B,C]; ring
  have hdiff : B-A=2*n*d := by dsimp [A,B]; ring
  have hdiffpos : 0 < 2*n*d := by positivity
  have hne : A ≠ B := by linarith
  intro hprod
  apply positive_rational_AP_product_not_cube A B C q hA hB hC hap hne
  calc
    A*B*C = (n+5*d)*(n+6*d)*(n+9*d)*(n+10*d)*(n+15*d)*(n+18*d) := by
      dsimp [A,B,C]; ring
    _ = q^3 := hprod

/-- The first sparse block is not any `l`th power when `3 ∣ l`. -/
theorem sparse_six_product_not_multiple_three (n d q : ℚ) (l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hl : 3 ∣ l) :
    n*(n+3*d)*(n+5*d)*(n+9*d)*(n+10*d)*(n+12*d) ≠ q^l := by
  obtain ⟨t,rfl⟩ := hl
  intro h
  apply sparse_six_product_not_cube n d (q^t) hn hd
  simpa only [Nat.mul_comm 3 t, pow_mul] using h

/-- The second sparse block is not any `l`th power when `3 ∣ l`. -/
theorem sparse_six_product_not_multiple_three_second (n d q : ℚ) (l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hl : 3 ∣ l) :
    (n+5*d)*(n+6*d)*(n+9*d)*(n+10*d)*(n+15*d)*(n+18*d) ≠ q^l := by
  obtain ⟨t,rfl⟩ := hl
  intro h
  apply sparse_six_product_not_cube_second n d (q^t) hn hd
  simpa only [Nat.mul_comm 3 t, pow_mul] using h

/-- Natural-number form of the first sparse block. -/
theorem sparse_six_nat_product_not_cube (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) :
    n*(n+3*d)*(n+5*d)*(n+9*d)*(n+10*d)*(n+12*d) ≠ q^3 := by
  intro h
  apply sparse_six_product_not_cube (n:ℚ) (d:ℚ) (q:ℚ)
    (by exact_mod_cast hn) (by exact_mod_cast hd)
  exact_mod_cast h

end Erdos672CubicApplications
