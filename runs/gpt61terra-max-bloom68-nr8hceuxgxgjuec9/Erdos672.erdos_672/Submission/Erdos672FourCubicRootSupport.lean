import Submission.Erdos672FourCubicFactorDescent
import Submission.Erdos672FourCubicPrimePowerDescent

/-!
# Prime support of a hypothetical four-term cubic root

The prime-power descent gives two distinct prime divisors in each of the
coprime factors `a*e` and `b*c`; 3 divides neither factor but divides the
original cube root `q=6*a*e*b*c`.  Thus `q` has at least five distinct
prime factors.  This is a global
necessary condition and an infinite-family exclusion, not a proof of the
unrestricted cubic case.
-/
namespace Erdos672FourCubicRootSupport
open Erdos672FourCubicPartial Erdos672FourCubicRows
  Erdos672FourCubicSquareSystem Erdos672FourCubicGlobalReduction
  Erdos672FourCubicFactorDescent Erdos672FourCubicPrimePowerDescent

private theorem distinct_primes_from_coprime {u v p r : ℕ}
    (hcop : u.Coprime v) (hp : p.Prime) (hpu : p∣u) (hrv : r∣v) : p≠r := by
  intro hh
  subst r
  have h := Nat.dvd_gcd hpu hrv
  rw [hcop.gcd_eq_one] at h
  exact hp.not_dvd_one h

/-- The four mixed roots contribute three different primes to their product. -/
theorem mixed_three_distinct_primes (a b c e : ℕ)
    (ha : 0<a) (he : 0<e) (hcop : (a*e).Coprime (b*c))
    (hB3 : ¬3∣b*c)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧
      p≠r ∧ p≠s ∧ r≠s ∧ p∣a*e ∧ r∣b*c ∧ s∣b*c := by
  obtain ⟨hagt,hbgt,hbc⟩ := mixed_positive_factor_structure a b c e ha he h1 h2
  have hcopbc := mixed_middle_coprime a b c e hcop hB3 h2
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (by omega : a≠1)
  obtain ⟨r,hr,hrb⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  obtain ⟨s,hs,hsc⟩ := Nat.exists_prime_and_dvd (by omega : c≠1)
  have hpA : p∣a*e := dvd_mul_of_dvd_left hpa e
  have hrB : r∣b*c := dvd_mul_of_dvd_left hrb c
  have hsB : s∣b*c := dvd_mul_of_dvd_right hsc b
  refine ⟨p,r,s,hp,hr,hs,?_,?_,?_,hpA,hrB,hsB⟩
  · exact distinct_primes_from_coprime hcop hp hpA hrB
  · exact distinct_primes_from_coprime hcop hp hpA hsB
  · exact distinct_primes_from_coprime hcopbc hr hrb hsc

/-- If the outer and middle products are units at 3, the associated cube
root has at least four distinct prime factors. -/
theorem mixed_root_has_four_prime_factors (a b c e : ℕ)
    (ha : 0<a) (he : 0<e) (hcop : (a*e).Coprime (b*c))
    (hA3 : ¬3∣a*e) (hB3 : ¬3∣b*c)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    4 ≤ (6*(a*e)*(b*c)).primeFactors.card := by
  obtain ⟨p,r,s,hp,hr,hs,hpr,hps,hrs,hpA,hrB,hsB⟩ :=
    mixed_three_distinct_primes a b c e ha he hcop hB3 h1 h2
  have hp3 : p≠3 := by intro hh; subst p; exact hA3 hpA
  have hr3 : r≠3 := by intro hh; subst r; exact hB3 hrB
  have hs3 : s≠3 := by intro hh; subst s; exact hB3 hsB
  have hbpos : 0<b := by
    have hh := mixed_positive_factor_structure a b c e ha he h1 h2
    omega
  have hcpos : 0<c := by
    have hh := mixed_positive_factor_structure a b c e ha he h1 h2
    omega
  have hqpos : 0<6*(a*e)*(b*c) := by positivity
  have hqne : 6*(a*e)*(b*c)≠0 := ne_of_gt hqpos
  have h3q : 3∣6*(a*e)*(b*c) := ⟨2*(a*e)*(b*c), by ring⟩
  have hpq : p∣6*(a*e)*(b*c) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpA 6) (b*c)
  have hrq : r∣6*(a*e)*(b*c) := dvd_mul_of_dvd_right hrB _
  have hsq : s∣6*(a*e)*(b*c) := dvd_mul_of_dvd_right hsB _
  have hsubset : ({3,p,r,s} : Finset ℕ) ⊆ (6*(a*e)*(b*c)).primeFactors := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact Nat.prime_three.mem_primeFactors h3q hqne
    · exact hp.mem_primeFactors hpq hqne
    · exact hr.mem_primeFactors hrq hqne
    · exact hs.mem_primeFactors hsq hqne
  have hcard := Finset.card_le_card hsubset
  have hsize : ({3,p,r,s}:Finset ℕ).card=4 := by
    simp [hpr,hps,hrs,Ne.symm hp3,Ne.symm hr3,Ne.symm hs3]
  omega

theorem mixed_middle_product_not_prime_power (a b c e : ℕ)
    (ha : 0<a) (he : 0<e) (hB3 : ¬3∣b*c)
    (hcop : (a*e).Coprime (b*c))
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    ¬IsPrimePow (b*c) := by
  intro hpow
  obtain ⟨_,hb,hbc⟩ := mixed_positive_factor_structure a b c e ha he h1 h2
  have hbcop := mixed_middle_coprime a b c e hcop hB3 h2
  have hdiv : b*c∣b ∨ b*c∣c := (hbcop.isPrimePow_dvd_mul hpow).mp (dvd_refl _)
  rcases hdiv with h | h
  · have hh := Nat.le_of_dvd (by omega : 0<b) h
    nlinarith
  · have hh := Nat.le_of_dvd (by omega : 0<c) h
    nlinarith

/-- Both coprime quotient factors have at least two different prime divisors;
the additional prime 3 gives at least five for the original root. -/
theorem mixed_root_has_five_prime_factors (a b c e : ℕ)
    (ha : 0<a) (he : 0<e) (hodd : ¬2∣a*e) (hA3 : ¬3∣a*e) (hB3 : ¬3∣b*c)
    (hcop : (a*e).Coprime (b*c))
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    5 ≤ (6*(a*e)*(b*c)).primeFactors.card := by
  let A := a*e
  let B := b*c
  have hAeq : A=a*e := rfl
  have hBeq : B=b*c := rfl
  have hApow : ¬IsPrimePow A := mixed_outer_product_not_prime_power a b c e ha he hodd hA3 hcop h1 h2
  have hBpow : ¬IsPrimePow B := mixed_middle_product_not_prime_power a b c e ha he hB3 hcop h1 h2
  obtain ⟨hagt,hbgt,hbc⟩ := mixed_positive_factor_structure a b c e ha he h1 h2
  have hApos : 1<A := by dsimp [A]; nlinarith
  have hBpos : 1<B := by dsimp [B]; nlinarith
  have hAcard : 2≤A.primeFactors.card := by
    have hn := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2≤A)).mp hApow
    have hh := Finset.one_lt_card_iff_nontrivial.mpr hn
    omega
  have hBcard : 2≤B.primeFactors.card := by
    have hn := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2≤B)).mp hBpow
    have hh := Finset.one_lt_card_iff_nontrivial.mpr hn
    omega
  have hABcop : A.Coprime B := hcop
  have hdisj : Disjoint A.primeFactors B.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hpA hpB
    obtain ⟨hp,hpA,_⟩ := Nat.mem_primeFactors.mp hpA
    obtain ⟨_,hpB,_⟩ := Nat.mem_primeFactors.mp hpB
    have hh := Nat.dvd_gcd hpA hpB
    rw [hABcop.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hABcard : 4≤(A*B).primeFactors.card := by
    rw [Nat.primeFactors_mul (by omega : A≠0) (by omega : B≠0),
      Finset.card_union_of_disjoint hdisj]
    omega
  have hAB3 : ¬3∣A*B := Nat.prime_three.not_dvd_mul hA3 hB3
  have h3not : 3∉(A*B).primeFactors := by
    intro hh
    exact hAB3 (Nat.dvd_of_mem_primeFactors hh)
  have hQpos : 0<6*A*B := by positivity
  have hQne : 6*A*B≠0 := ne_of_gt hQpos
  have h3div : 3∣6*A*B := ⟨2*A*B,by ring⟩
  have hABdiv : A*B∣6*A*B := ⟨6,by ring⟩
  have hsubset : insert 3 (A*B).primeFactors ⊆ (6*A*B).primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hp3 | hpAB
    · subst p
      exact Nat.prime_three.mem_primeFactors h3div hQne
    · obtain ⟨hpp,hpdiv,_⟩ := Nat.mem_primeFactors.mp hpAB
      exact hpp.mem_primeFactors (dvd_trans hpdiv hABdiv) hQne
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem h3not] at hcard
  change 5≤(6*A*B).primeFactors.card
  omega

/-- Four distinct prime divisors are forced for any hypothetical primitive
positive cube-product root. -/
theorem product4_cube_root_has_four_prime_factors {n d q : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) : 4 ≤ q.primeFactors.card := by
  rcases mixed_profiles_of_product4_multiple_three hn hd hcop (by decide : 3∣3) hp with h | h
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have ha : 0<a := by
      by_contra! hh
      have ha0 : a=0 := by omega
      simp [ha0] at h0
      omega
    have he : 0<e := by
      by_contra! hh
      have he0 : e=0 := by omega
      simp [he0] at h3
      omega
    have h2' : n+2*d=c^3 := by simpa using h2
    obtain ⟨_,hAEBC,hB3,_,hA3,_⟩ := increasing_root_structure hcop h0 h1 h2' h3
    have hA3not : ¬3∣a*e := by
      intro hh
      have hz : ((a*e:ℕ):ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hh
      rw [hz] at hA3
      exact (by decide : (0:ZMod 3)≠2) hA3
    have heq1 : 2*b^3=e^3+3*a^3 := by nlinarith only [h0,h1,h3]
    have heq2 : 9*a^3+c^3=8*b^3 := by nlinarith only [h0,h1,h2']
    have hprod : product4 n d=(6*(a*e)*(b*c))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(a*e)*(b*c) :=
      Nat.pow_left_injective (by decide : (3:ℕ)≠0) (hp.symm.trans hprod)
    rw [hq]
    exact mixed_root_has_four_prime_factors a b c e ha he hAEBC hA3not hB3 heq1 heq2
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have ha : 0<e := by
      by_contra! hh
      have he0 : e=0 := by omega
      simp [he0] at h3
      omega
    have he : 0<a := by
      by_contra! hh
      have ha0 : a=0 := by omega
      simp [ha0] at h0
      omega
    have h1' : n+d=b^3 := by simpa using h1
    obtain ⟨_,hAEBC,hB3,_,hA3,_⟩ := decreasing_root_structure hcop h0 h1' h2 h3
    have hA3not : ¬3∣e*a := by
      intro hh
      have hz : ((e*a:ℕ):ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hh
      rw [hz] at hA3
      exact (by decide : (0:ZMod 3)≠2) hA3
    have heq1 : 2*c^3=a^3+3*e^3 := by nlinarith only [h0,h2,h3]
    have heq2 : 9*e^3+b^3=8*c^3 := by nlinarith only [h1',h2,h3]
    have hprod : product4 n d=(6*(e*a)*(c*b))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(e*a)*(c*b) :=
      Nat.pow_left_injective (by decide : (3:ℕ)≠0) (hp.symm.trans hprod)
    rw [hq]
    exact mixed_root_has_four_prime_factors e c b a ha he hAEBC hA3not hB3 heq1 heq2


/-- The prime-power descent improves the bound to five distinct primes. -/
theorem product4_cube_root_has_five_prime_factors {n d q : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) : 5 ≤ q.primeFactors.card := by
  rcases mixed_profiles_of_product4_multiple_three hn hd hcop (by decide : 3∣3) hp with h | h
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have ha : 0<a := by
      by_contra! hh
      have ha0 : a=0 := by omega
      simp [ha0] at h0
      omega
    have he : 0<e := by
      by_contra! hh
      have he0 : e=0 := by omega
      simp [he0] at h3
      omega
    have h2' : n+2*d=c^3 := by simpa using h2
    obtain ⟨hodd,hAEBC,hB3,_,hA3,_⟩ := increasing_root_structure hcop h0 h1 h2' h3
    have hA3not : ¬3∣a*e := by
      intro hh
      have hz : ((a*e:ℕ):ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hh
      rw [hz] at hA3
      exact (by decide : (0:ZMod 3)≠2) hA3
    have heq1 : 2*b^3=e^3+3*a^3 := by nlinarith only [h0,h1,h3]
    have heq2 : 9*a^3+c^3=8*b^3 := by nlinarith only [h0,h1,h2']
    have hprod : product4 n d=(6*(a*e)*(b*c))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(a*e)*(b*c) :=
      Nat.pow_left_injective (by decide : (3:ℕ)≠0) (hp.symm.trans hprod)
    rw [hq]
    exact mixed_root_has_five_prime_factors a b c e ha he hodd hA3not hB3 hAEBC heq1 heq2
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have ha : 0<e := by
      by_contra! hh
      have he0 : e=0 := by omega
      simp [he0] at h3
      omega
    have he : 0<a := by
      by_contra! hh
      have ha0 : a=0 := by omega
      simp [ha0] at h0
      omega
    have h1' : n+d=b^3 := by simpa using h1
    obtain ⟨hodd,hAEBC,hB3,_,hA3,_⟩ := decreasing_root_structure hcop h0 h1' h2 h3
    have hA3not : ¬3∣e*a := by
      intro hh
      have hz : ((e*a:ℕ):ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hh
      rw [hz] at hA3
      exact (by decide : (0:ZMod 3)≠2) hA3
    have heq1 : 2*c^3=a^3+3*e^3 := by nlinarith only [h0,h2,h3]
    have heq2 : 9*e^3+b^3=8*c^3 := by nlinarith only [h1',h2,h3]
    have hprod : product4 n d=(6*(e*a)*(c*b))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(e*a)*(c*b) :=
      Nat.pow_left_injective (by decide : (3:ℕ)≠0) (hp.symm.trans hprod)
    rw [hq]
    exact mixed_root_has_five_prime_factors e c b a ha he hodd hA3not hB3 hAEBC heq1 heq2


/-- The same prime-support restriction holds for any exponent divisible by
three: the checked valuation collapse forces such an exponent to equal 3. -/
theorem product4_multiple_three_root_has_four_prime_factors {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hp : product4 n d=q^l) : 4 ≤ q.primeFactors.card := by
  have hl3 := (Erdos672FourCubicExponent.product4_multiple_three_exponent_eq_three
    hn hd hcop hl hp).1
  exact product4_cube_root_has_four_prime_factors hn hd hcop (by simpa [hl3] using hp)

/-- Every putative root with at most three distinct prime divisors is
excluded, for all exponents divisible by three. -/
theorem product4_not_multiple_three_of_small_prime_support {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hsmall : q.primeFactors.card < 4) : product4 n d≠q^l := by
  intro hp
  have hh := product4_multiple_three_root_has_four_prime_factors hn hd hcop hl hp
  omega


/-- For exponents divisible by 3, the hypothetical root has at least five
prime factors, counted without multiplicity. -/
theorem product4_multiple_three_root_has_five_prime_factors {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hp : product4 n d=q^l) : 5 ≤ q.primeFactors.card := by
  have hl3 := (Erdos672FourCubicExponent.product4_multiple_three_exponent_eq_three
    hn hd hcop hl hp).1
  exact product4_cube_root_has_five_prime_factors hn hd hcop (by simpa [hl3] using hp)

/-- All roots supported on at most four distinct primes are excluded. -/
theorem product4_not_multiple_three_of_four_prime_support {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hsmall : q.primeFactors.card < 5) : product4 n d≠q^l := by
  intro hp
  have hh := product4_multiple_three_root_has_five_prime_factors hn hd hcop hl hp
  omega

#print axioms mixed_three_distinct_primes
#print axioms mixed_root_has_four_prime_factors
#print axioms product4_cube_root_has_four_prime_factors
#print axioms product4_multiple_three_root_has_four_prime_factors
#print axioms product4_not_multiple_three_of_small_prime_support
#print axioms mixed_root_has_five_prime_factors
#print axioms product4_cube_root_has_five_prime_factors
#print axioms product4_multiple_three_root_has_five_prime_factors
#print axioms product4_not_multiple_three_of_four_prime_support
end Erdos672FourCubicRootSupport
