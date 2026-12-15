import Submission.DescentSupport

/-!
# A half-radical alternative and index-two Lehmer candidates

For an adjacent equal-totient pair, a failure of the stronger half-radical
bound is constrained by four known indices or by an index-two Lehmer candidate.
No existence or nonexistence of such a candidate is assumed or proved here.
-/

namespace Erdos1003.Descent
open scoped Nat
open Finset Nat

/-- If the basic unit determinant does not put p below half the product of the
    other radicals, then one of A and B is 2.  In the A=2 case the other
    radical B satisfies the special Lehmer equation B=2*phi(B)+1. -/
theorem unit_determinant_half_or_lehmer {p A B g : ℕ}
    (_hp : 0 < p) (hA : 1 < A) (hB : 1 < B)
    (hgb : g ≤ Nat.totient B)
    (hdet : p*(B*Nat.totient A) = p*(A*Nat.totient B) + B*Nat.totient A + g ∨
            p*(B*Nat.totient A) + g = p*(A*Nat.totient B) + B*Nat.totient A) :
    2*p < A*B ∨ (A=2 ∧ B=2*Nat.totient B+1) ∨ B=2 := by
  let a := Nat.totient A
  let b := Nat.totient B
  let u := B*a
  let v := A*b
  let c := u-v
  have ha : 0 < a := Nat.totient_pos.mpr (by omega)
  have haA : a < A := Nat.totient_lt A hA
  have hbB : b < B := Nat.totient_lt B hB
  have hBu : B ≤ u := by dsimp [u]; nlinarith
  have hgu : g < u := by change g ≤ b at hgb; omega
  have hvu : v < u := by
    by_contra! hbad
    have hm : p*u ≤ p*v := Nat.mul_le_mul_left p hbad
    change p*u = p*v+u+g ∨ p*u+g = p*v+u at hdet
    rcases hdet with hd | hd <;> omega
  have hcpos : 0 < c := by dsimp [c]; omega
  have hcdet : p*c = u+g ∨ p*c+g = u := by
    dsimp [c]
    rw [Nat.mul_sub_left_distrib]
    change p*u = p*v+u+g ∨ p*u+g = p*v+u at hdet
    rcases hdet with hd | hd <;> omega
  have hup : u+g < A*B := by
    have hle : B*(a+1) ≤ B*A := Nat.mul_le_mul_left B (by omega)
    change g ≤ b at hgb
    dsimp [u]
    nlinarith
  by_cases hc1 : c = 1
  · have hAB : A=2 ∨ B=2 := by
      by_contra! hh
      have hA3 : 2 < A := by omega
      have hB3 : 2 < B := by omega
      have heu : Even u := (Nat.totient_even hA3).mul_left B
      have hev : Even v := (Nat.totient_even hB3).mul_left A
      have hu_eq : u = v+1 := by dsimp [c] at hc1; omega
      obtain ⟨r, hr⟩ := heu
      obtain ⟨s, hs⟩ := hev
      omega
    rcases hAB with hA2 | hB2
    · right; left
      have ha1 : a=1 := by simp [a, hA2]
      have hC : B = 2*b+1 := by
        dsimp [c, u, v] at hc1
        rw [hA2, ha1] at hc1
        omega
      exact ⟨hA2, hC⟩
    · exact Or.inr (Or.inr hB2)
  · left
    have hc2 : 2 ≤ c := by omega
    have hmul : 2*p ≤ p*c := by nlinarith
    rcases hcdet with hd | hd <;> nlinarith

/-- The determinant lemma for radicals of two adjacent inputs. -/
theorem adjacent_prime_radical_half_or_lehmer {x y p A : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hcop : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y)
    (hadj : y = x+1 ∨ x = y+1)
    (hp : Nat.Prime p) (hA : 1 < A) (hpA : p.Coprime A)
    (hR : supportRadical x = p*A) (hB : 1 < supportRadical y) :
    2*p < A*supportRadical y ∨
      (A=2 ∧ supportRadical y = 2*Nat.totient (supportRadical y)+1) ∨
      supportRadical y=2 := by
  let B := supportRadical y
  let a := Nat.totient A
  let b := Nat.totient B
  let g := Nat.gcd (Nat.totient (supportRadical x)) b
  have hb : 0 < b := Nat.totient_pos.mpr (by omega)
  have hgb : g ≤ b := Nat.gcd_le_right _ hb
  have h := equal_totient_support_identity hx hy hcop hphi
  dsimp only at h
  change g*x = supportRadical x*b ∧ g*y = B*Nat.totient (supportRadical x) at h
  rw [hR] at h
  rw [Nat.totient_mul hpA, Nat.totient_prime hp] at h
  have hshift : p*(B*a) = B*((p-1)*a)+B*a := by
    calc
      p*(B*a) = ((p-1)+1)*(B*a) := by rw [Nat.sub_add_cancel hp.one_le]
      _ = B*((p-1)*a)+B*a := by ring
  have hdet : p*(B*a) = p*(A*b)+B*a+g ∨
              p*(B*a)+g = p*(A*b)+B*a := by
    rcases hadj with hyx | hxy
    · left
      rw [hyx] at h
      nlinarith [h.1, h.2, hshift]
    · right
      rw [hxy] at h
      nlinarith [h.1, h.2, hshift]
  exact unit_determinant_half_or_lehmer hp.pos hA hB hgb hdet

/-- A particular (index-two) counterexample to Lehmer's totient conjecture. -/
def IndexTwoLehmer (b : ℕ) : Prop :=
  1 < b ∧ ¬ Nat.Prime b ∧ b = 2*Nat.totient b+1

/-- Every index-two Lehmer candidate is odd. -/
theorem indexTwoLehmer_odd {b : ℕ} (h : IndexTwoLehmer b) : Odd b := by
  rcases h with ⟨_, _, hb⟩
  rw [hb]
  exact ⟨Nat.totient b, by omega⟩

/-- Every index-two Lehmer candidate is squarefree. -/
theorem indexTwoLehmer_squarefree {b : ℕ} (h : IndexTwoLehmer b) : Squarefree b := by
  rcases h with ⟨_, _, hb⟩
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq hsq
  have hqphi : q ∣ Nat.totient b := prime_square_dvd_totient hq (by simpa [pow_two] using hsq)
  have hqb : q ∣ b := dvd_trans (dvd_mul_right q q) hsq
  have hq2phi : q ∣ 2*Nat.totient b := dvd_mul_of_dvd_right hqphi 2
  rw [hb] at hqb
  have hq1 : q ∣ 1 := (Nat.dvd_add_iff_right hq2phi).mpr hqb
  exact hq.not_dvd_one hq1

/-- A totient equation B=2*phi(B)+1 with B>1 forces B to be composite. -/
theorem indexTwoLehmer_of_equation {b : ℕ} (hb : 1 < b)
    (heq : b = 2*Nat.totient b+1) : IndexTwoLehmer b := by
  refine ⟨hb, ?_, heq⟩
  intro hp
  have hphi := Nat.totient_prime hp
  have hp2 := hp.two_le
  omega

/-- No index-two Lehmer candidate is divisible by three.  The proof uses
    the shifted-prime product modulo 3, not a search. -/
theorem indexTwoLehmer_not_three {b : ℕ} (h : IndexTwoLehmer b) : ¬ 3 ∣ b := by
  intro h3b
  have hb1 : 1 < b := h.1
  have heq : b = 2*Nat.totient b+1 := h.2.2
  have h3phi : ¬ 3 ∣ Nat.totient b := by
    intro hd
    have h2d : 3 ∣ 2*Nat.totient b := dvd_mul_of_dvd_right hd 2
    have hsum : 3 ∣ 2*Nat.totient b+1 := by rw [← heq]; exact h3b
    have hone : 3 ∣ 1 := (Nat.dvd_add_iff_right h2d).mpr hsum
    norm_num at hone
  let S := b.primeFactors
  have h3mem : 3 ∈ S := Nat.mem_primeFactors.mpr ⟨by norm_num, h3b, by omega⟩
  have hrad : supportRadical b = b := Nat.prod_primeFactors_of_squarefree (indexTwoLehmer_squarefree h)
  have hphi : Nat.totient b = ∏ q ∈ S, (q-1) := by
    have ht := totient_supportRadical b
    rw [hrad] at ht
    exact ht
  have hall : ∀ q ∈ S.erase 3, (q-1) ≡ 1 [MOD 3] := by
    intro q hq
    have hqne : q ≠ 3 := (Finset.mem_erase.mp hq).1
    have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
    have hqprime := (Nat.mem_primeFactors.mp hqS).1
    have hqdiv := (Nat.mem_primeFactors.mp hqS).2.1
    have hqphi : q-1 ∣ Nat.totient b := by
      have ht := Nat.totient_dvd_of_dvd hqdiv
      rwa [Nat.totient_prime hqprime] at ht
    have hq0 : q % 3 ≠ 0 := by
      intro hz
      have hd : 3 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hz
      have he := (Nat.prime_dvd_prime_iff_eq (by norm_num) hqprime).mp hd
      exact hqne he.symm
    have hq1 : q % 3 ≠ 1 := by
      intro hz
      have hqm : (q-1) % 3 = 0 := by
        have := hqprime.two_le
        omega
      have hd : 3 ∣ q-1 := Nat.dvd_iff_mod_eq_zero.mpr hqm
      exact h3phi (dvd_trans hd hqphi)
    have hqmod : q % 3 = 2 := by have := Nat.mod_lt q (by norm_num : 0 < 3); omega
    change (q-1) % 3 = 1 % 3
    have := hqprime.two_le
    omega
  have hprod : (∏ q ∈ S.erase 3, (q-1)) ≡ 1 [MOD 3] := by
    simpa using (Nat.ModEq.prod (s := S.erase 3)
      (f := fun q : ℕ => q-1) (g := fun _ : ℕ => 1) hall)
  have hsplit := Finset.mul_prod_erase S (fun q : ℕ => q-1) h3mem
  have hphi_prod : Nat.totient b = 2*(∏ q ∈ S.erase 3, (q-1)) := by
    rw [hphi, ← hsplit]
  have hphi_mod : Nat.totient b % 3 = 2 := by
    have hm := (Nat.ModEq.refl 2).mul hprod
    rw [hphi_prod]
    change (2*(∏ q ∈ S.erase 3, (q-1))) % 3 = (2*1) % 3 at hm
    norm_num at hm
    exact hm
  have hbmod : b % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3b
  omega

/-- A positive integer with support radical 2 has a power-of-two totient. -/
theorem radical_two_totient_power {y : ℕ} (hy : 0 < y)
    (hB : supportRadical y = 2) : ∃ s : ℕ, Nat.totient y = 2^s := by
  have hpf : y.primeFactors = {2} := by
    calc
      y.primeFactors = (supportRadical y).primeFactors := (Nat.primeFactors_prod_primeFactors y).symm
      _ = {2} := by rw [hB, Nat.prime_two.primeFactors]
  have h2mem : 2 ∈ y.primeFactors := by rw [hpf]; simp
  have heven : Even y := even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp h2mem).2.1
  have hcard : y.primeFactors.card ≤ 1 := by rw [hpf]; simp
  have hpow := Erdos1003.Partial.even_single_factor_is_power_two hy heven hcard
  exact Erdos1003.Partial.even_power_two_totient heven hpow

/-- For a largest prime on the composite side, failure of the half-radical
    bound forces either an index-two Lehmer candidate in the opposite radical
    or a power-of-two common totient. -/
theorem large_prime_half_or_lehmer {x y p : ℕ}
    (hx : 0 < x) (hy : 1 < y) (hcop : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y)
    (hadj : y = x+1 ∨ x = y+1)
    (hp : Nat.Prime p) (hpx : p ∣ x)
    (hmax : ∀ q ∈ y.primeFactors, q < p)
    (hcomposite : ¬ Nat.Prime x) :
    2*(p*p) < supportRadical (x*y) ∨
      (supportRadical x = 2*p ∧ IndexTwoLehmer (supportRadical y)) ∨
      ∃ s : ℕ, Nat.totient x = 2^s := by
  have hsquare := large_prime_square_not_dvd (by omega : 0 < y) hphi hp hmax
  obtain ⟨q, hq, hqx, hqp⟩ := other_prime_of_nonsquare hx hp hpx hsquare hcomposite
  obtain ⟨A, hA, hpA, hR⟩ := supportRadical_split hx hp hpx ⟨q, hq, hqx, hqp⟩
  have hB : 1 < supportRadical y := by
    obtain ⟨r, hr, hry⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
    have hrmem : r ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hry, by omega⟩
    have hrdvd : r ∣ supportRadical y := Finset.dvd_prod_of_mem (fun r : ℕ => r) hrmem
    exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (supportRadical_pos y) hrdvd)
  have hbound := adjacent_prime_radical_half_or_lehmer hx (by omega : 0 < y)
    hcop hphi hadj hp hA hpA hR hB
  have hRad : supportRadical (x*y) = supportRadical x * supportRadical y := by
    unfold supportRadical
    rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  rcases hbound with hbound | ⟨hA2, hleq⟩ | hB2
  · left
    rw [hRad, hR]
    nlinarith [Nat.mul_lt_mul_of_pos_left hbound hp.pos]
  · right; left
    refine ⟨?_, indexTwoLehmer_of_equation hB hleq⟩
    rw [hR, hA2]
    ring
  · right; right
    obtain ⟨s, hs⟩ := radical_two_totient_power (by omega : 0 < y) hB2
    exact ⟨s, hphi.trans hs⟩

/-- In an index-two Lehmer candidate, the totient divides its predecessor. -/
theorem indexTwoLehmer_totient_dvd_pred {b : ℕ} (h : IndexTwoLehmer b) :
    Nat.totient b ∣ b-1 := by
  rcases h with ⟨_, _, hb⟩
  refine ⟨2, ?_⟩
  omega

/-- The half-radical alternative for the largest prime in the product of a
    collision.  A Lehmer witness is explicitly the opposite support radical. -/
theorem collision_largest_half_or_lehmer {n p : ℕ}
    (hn : 3 < n) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors)
    (hmax : ∀ q ∈ (n*(n+1)).primeFactors, q ≤ p) :
    2*(p*p) < supportRadical (n*(n+1)) ∨
      (supportRadical n = 2*p ∧ IndexTwoLehmer (supportRadical (n+1))) ∨
      (supportRadical (n+1) = 2*p ∧ IndexTwoLehmer (supportRadical n)) ∨
      ∃ s : ℕ, Nat.totient n = 2^s := by
  have hp := (Nat.mem_primeFactors.mp hpmem).1
  have hpprod := (Nat.mem_primeFactors.mp hpmem).2.1
  have hcop : n.Coprime (n+1) := by simp
  have hncomp : ¬ Nat.Prime n := by
    intro hprime
    have heq := (Erdos1003.Partial.collision_prime_left_exact n).mp ⟨hprime, hphi⟩
    omega
  have hn1comp : ¬ Nat.Prime (n+1) := by
    intro hprime
    have heq := Erdos1003.Partial.solution_with_prime_successor hphi hprime
    omega
  have hprod0 : n*(n+1) ≠ 0 := by positivity
  rcases hp.dvd_mul.mp hpprod with hpn | hpn1
  · have hpn1_not : ¬p ∣ n+1 := by
      intro hp1
      have hd := Nat.dvd_gcd hpn hp1
      rw [hcop.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    have hmaxR : ∀ q ∈ (n+1).primeFactors, q < p := by
      intro q hq
      have hd : n+1 ∣ n*(n+1) := dvd_mul_left (n+1) n
      have hqprod := Nat.primeFactors_mono hd hprod0 hq
      have hle := hmax q hqprod
      have hne : q ≠ p := by
        intro heq
        subst q
        exact hpn1_not (Nat.mem_primeFactors.mp hq).2.1
      omega
    have h := large_prime_half_or_lehmer (by omega : 0 < n) (by omega : 1 < n+1)
      hcop hphi (Or.inl rfl) hp hpn hmaxR hncomp
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · have hpn_not : ¬p ∣ n := by
      intro hp0
      have hd := Nat.dvd_gcd hp0 hpn1
      rw [hcop.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    have hmaxL : ∀ q ∈ n.primeFactors, q < p := by
      intro q hq
      have hd : n ∣ n*(n+1) := dvd_mul_right n (n+1)
      have hqprod := Nat.primeFactors_mono hd hprod0 hq
      have hle := hmax q hqprod
      have hne : q ≠ p := by
        intro heq
        subst q
        exact hpn_not (Nat.mem_primeFactors.mp hq).2.1
      omega
    have h := large_prime_half_or_lehmer (by omega : 0 < n+1) (by omega : 1 < n)
      hcop.symm hphi.symm (Or.inr rfl) hp hpn1 hmaxL hn1comp
    rcases h with h | h | ⟨s, hs⟩
    · left; simpa [mul_comm] using h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨s, hphi.trans hs⟩))

/-- A fully unconditional dichotomy: in a collision n>3, either every prime
    has square below half the product radical, or n is one of four known
    power-of-two cases, or one of the two radicals is an index-two Lehmer
    candidate. -/
theorem collision_any_prime_half_or_lehmer {n p : ℕ}
    (hn : 3 < n) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors) :
    2*(p*p) < supportRadical (n*(n+1)) ∨
      IndexTwoLehmer (supportRadical n) ∨ IndexTwoLehmer (supportRadical (n+1)) ∨
      n=15 ∨ n=255 ∨ n=65535 ∨ n=4294967295 := by
  let S := (n*(n+1)).primeFactors
  have hs : S.Nonempty := ⟨p, hpmem⟩
  let P := S.max' hs
  have hPmem : P ∈ S := S.max'_mem hs
  have hPmax : ∀ q ∈ S, q ≤ P := by intro q hq; exact S.le_max' q hq
  have hpP : p ≤ P := S.le_max' p hpmem
  have h := collision_largest_half_or_lehmer hn hphi hPmem hPmax
  rcases h with h | h | h | ⟨s, hs⟩
  · have hsq : p*p ≤ P*P := Nat.mul_self_le_mul_self hpP
    left; nlinarith
  · exact Or.inr (Or.inr (Or.inl h.2))
  · exact Or.inr (Or.inl h.2)
  · have hsix := (Erdos1003.Partial.power_two_common_value_exact n).mp ⟨hphi, ⟨s, hs⟩⟩
    rcases hsix with h1 | h3 | h15 | h255 | h65535 | h429 <;> omega

/-- Prime divisors survive in the radical of a positive integer. -/
theorem prime_dvd_supportRadical {z p : ℕ} (hz : 0 < z)
    (hp : Nat.Prime p) (hpz : p ∣ z) : p ∣ supportRadical z := by
  have hmem : p ∈ z.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpz, ne_of_gt hz⟩
  exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem

/-- If a radical is an index-two Lehmer candidate, the underlying integer is
    odd and not divisible by 3. -/
theorem indexTwoLehmer_radical_restriction {z : ℕ} (hz : 0 < z)
    (h : IndexTwoLehmer (supportRadical z)) : Odd z ∧ ¬ 3 ∣ z := by
  constructor
  · apply Nat.not_even_iff_odd.mp
    intro heven
    have hdiv : 2 ∣ supportRadical z :=
      prime_dvd_supportRadical hz Nat.prime_two (even_iff_two_dvd.mp heven)
    have hradEven : Even (supportRadical z) := even_iff_two_dvd.mpr hdiv
    exact (Nat.not_even_iff_odd.mpr (indexTwoLehmer_odd h)) hradEven
  · intro h3
    have hdiv : 3 ∣ supportRadical z :=
      prime_dvd_supportRadical hz (by norm_num) h3
    exact indexTwoLehmer_not_three h hdiv

/-- If the larger-prime side has radical 2p and the opposite radical is an
    index-two Lehmer candidate, neither neighbor is divisible by 3. -/
theorem lehmer_shape_excludes_three {x y p : ℕ} (hx : 0 < x) (hy : 1 < y)
    (hp : Nat.Prime p)
    (hmax : ∀ q ∈ (x*y).primeFactors, q ≤ p)
    (hr : supportRadical x = 2*p)
    (hL : IndexTwoLehmer (supportRadical y)) : ¬ 3 ∣ x*y := by
  have hyrestr := indexTwoLehmer_radical_restriction (by omega : 0 < y) hL
  obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
  have hq2 : q ≠ 2 := by
    intro heq
    have hd : 2 ∣ y := by simpa [heq] using hqy
    exact hyrestr.1.not_two_dvd_nat hd
  have hq3 : q ≠ 3 := by
    intro heq
    have hd : 3 ∣ y := by simpa [heq] using hqy
    exact hyrestr.2 hd
  have hq5 : 5 ≤ q := by
    have hodd := hq.odd_of_ne_two hq2
    obtain ⟨k, hk⟩ := hodd
    have hq2le := hq.two_le
    omega
  have hqmem : q ∈ (x*y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_right hqy x, by positivity⟩
  have hp5 : 5 ≤ p := hq5.trans (hmax q hqmem)
  intro h3xy
  rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h3xy with h3x | h3y
  · have h3rad := prime_dvd_supportRadical hx (by norm_num : Nat.Prime 3) h3x
    rw [hr] at h3rad
    rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h3rad with h3two | h3p
    · norm_num at h3two
    · have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp h3p
      omega
  · exact hyrestr.2 h3y

/-- If 3 divides either member of a collision, the half-radical inequality
    holds for every prime divisor except the four classified Fermat indices. -/
theorem collision_three_on_product_half_bound {n p : ℕ}
    (hn : 3 < n) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors) (h3 : 3 ∣ n*(n+1)) :
    2*(p*p) < supportRadical (n*(n+1)) ∨
      n=15 ∨ n=255 ∨ n=65535 ∨ n=4294967295 := by
  let S := (n*(n+1)).primeFactors
  have hs : S.Nonempty := ⟨p, hpmem⟩
  let P := S.max' hs
  have hPmem : P ∈ S := S.max'_mem hs
  have hPmax : ∀ q ∈ S, q ≤ P := by intro q hq; exact S.le_max' q hq
  have hpP : p ≤ P := S.le_max' p hpmem
  have hPprime : Nat.Prime P := (Nat.mem_primeFactors.mp hPmem).1
  have h := collision_largest_half_or_lehmer hn hphi hPmem hPmax
  rcases h with h | ⟨hL, hR⟩ | ⟨hR, hL⟩ | ⟨s, hs⟩
  · have hsq : p*p ≤ P*P := Nat.mul_self_le_mul_self hpP
    left; nlinarith
  · exfalso
    exact lehmer_shape_excludes_three (by omega : 0 < n) (by omega : 1 < n+1)
      hPprime hPmax hL hR h3
  · exfalso
    have hmax' : ∀ q ∈ ((n+1)*n).primeFactors, q ≤ P := by
      intro q hq
      apply hPmax q
      change q ∈ (n*(n+1)).primeFactors
      rw [mul_comm] at hq
      exact hq
    have h3' : 3 ∣ (n+1)*n := by simpa [mul_comm] using h3
    exact lehmer_shape_excludes_three (by omega : 0 < n+1) (by omega : 1 < n)
      hPprime hmax' hR hL h3'
  · have hsix := (Erdos1003.Partial.power_two_common_value_exact n).mp ⟨hphi, ⟨s, hs⟩⟩
    rcases hsix with h1 | h3 | h15 | h255 | h65535 | h429 <;> omega

/-- If 3 divides the odd member of a collision, the half-radical inequality
    holds for every prime divisor except the four classified Fermat indices. -/
theorem collision_three_on_odd_half_bound {n p : ℕ}
    (hn : 3 < n) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors)
    (h3odd : (Odd n ∧ 3 ∣ n) ∨ (Even n ∧ 3 ∣ n+1)) :
    2*(p*p) < supportRadical (n*(n+1)) ∨
      n=15 ∨ n=255 ∨ n=65535 ∨ n=4294967295 := by
  have h := collision_any_prime_half_or_lehmer hn hphi hpmem
  rcases h with h | hL | hR | hsmall
  · exact Or.inl h
  · exfalso
    have hrestr := indexTwoLehmer_radical_restriction (by omega : 0 < n) hL
    rcases h3odd with ⟨_, h3⟩ | ⟨heven, _⟩
    · exact hrestr.2 h3
    · exact (Nat.not_even_iff_odd.mpr hrestr.1) heven
  · exfalso
    have hrestr := indexTwoLehmer_radical_restriction (by omega : 0 < n+1) hR
    rcases h3odd with ⟨hodd, _⟩ | ⟨_, h3⟩
    · exact (Nat.not_even_iff_odd.mpr hrestr.1) hodd.add_one
    · exact hrestr.2 h3
  · exact Or.inr hsmall

end Erdos1003.Descent
