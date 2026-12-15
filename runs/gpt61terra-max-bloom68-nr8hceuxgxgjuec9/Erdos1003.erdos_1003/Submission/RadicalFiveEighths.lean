import Submission.LehmerRadical

/-!
# A five-eighths radical bound for equal totient neighbors

For a collision `n > 3` other than `n = 15`, every support prime `p` satisfies
`8*p^2 < 5*rad(n*(n+1))`. The index `15` is a genuine exception. This
obstruction does not settle whether infinitely many such collisions exist.
-/

namespace Erdos1003.Descent
open scoped Nat
open Finset Nat

/-- Any index-two Lehmer candidate has 3 dividing its totient (although 3
    does not divide the candidate itself). -/
theorem indexTwoLehmer_three_dvd_totient {b : ℕ} (h : IndexTwoLehmer b) :
    3 ∣ Nat.totient b := by
  by_contra h3phi
  have h3b := indexTwoLehmer_not_three h
  have heq : b = 2*Nat.totient b+1 := h.2.2
  let S := b.primeFactors
  have hrad : supportRadical b = b :=
    Nat.prod_primeFactors_of_squarefree (indexTwoLehmer_squarefree h)
  have hphi : Nat.totient b = ∏ q ∈ S, (q-1) := by
    have ht := totient_supportRadical b
    rw [hrad] at ht
    exact ht
  have hall : ∀ q ∈ S, (q-1) ≡ 1 [MOD 3] := by
    intro q hqS
    have hqprime := (Nat.mem_primeFactors.mp hqS).1
    have hqdiv := (Nat.mem_primeFactors.mp hqS).2.1
    have hqphi : q-1 ∣ Nat.totient b := by
      have ht := Nat.totient_dvd_of_dvd hqdiv
      rwa [Nat.totient_prime hqprime] at ht
    have hq0 : q % 3 ≠ 0 := by
      intro hz
      have hd : 3 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hz
      exact h3b (dvd_trans hd hqdiv)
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
  have hprod : (∏ q ∈ S, (q-1)) ≡ 1 [MOD 3] := by
    simpa using (Nat.ModEq.prod (s := S)
      (f := fun q : ℕ => q-1) (g := fun _ : ℕ => 1) hall)
  have hphi_mod : Nat.totient b % 3 = 1 := by
    rw [hphi]
    change (∏ q ∈ S, (q-1)) % 3 = 1 % 3 at hprod
    norm_num at hprod
    exact hprod
  have hbmod : b % 3 = 0 := by omega
  exact h3b (Nat.dvd_iff_mod_eq_zero.mpr hbmod)

/-- Arithmetic case split for a unit determinant.  The last case can be
    eliminated using the actual prime supports and the mod-three obstruction. -/
theorem unit_determinant_five_eighths_cases {p A B g : ℕ}
    (hp : Nat.Prime p) (hA : 1 < A) (hB : 1 < B) (hpA : p.Coprime A)
    (hg : 0 < g) (hgb : g ≤ Nat.totient B) (hgdvd : g ∣ Nat.totient B)
    (hdet : p*(B*Nat.totient A) = p*(A*Nat.totient B) + B*Nat.totient A + g ∨
            p*(B*Nat.totient A) + g = p*(A*Nat.totient B) + B*Nat.totient A) :
    8*p < 5*(A*B) ∨ (p=5 ∧ A=3 ∧ B=2) ∨
      (A=2 ∧ B=2*Nat.totient B+1 ∧ p=B+g ∧ g=Nat.totient B) := by
  let a := Nat.totient A
  let b := Nat.totient B
  let u := B*a
  let v := A*b
  let c := u-v
  have ha : 0 < a := Nat.totient_pos.mpr (by omega)
  have hb : 0 < b := Nat.totient_pos.mpr (by omega)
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
    · have ha1 : a=1 := by simp [a, hA2]
      have hC : B = 2*b+1 := by
        dsimp [c, u, v] at hc1
        rw [hA2, ha1] at hc1
        omega
      have hpalt : p=B+g ∨ p+g=B := by
        rw [hc1] at hcdet
        dsimp [u] at hcdet
        rw [ha1] at hcdet
        omega
      rcases hpalt with hpplus | hpminus
      · by_cases heq : g=b
        · right; right
          exact ⟨hA2, hC, hpplus, heq⟩
        · have hgdvd' : g ∣ b := hgdvd
          obtain ⟨k, hk⟩ := hgdvd'
          have hk2 : 2 ≤ k := by
            by_contra! hlt
            have hcases : k=0 ∨ k=1 := by omega
            rcases hcases with hk0 | hk1
            · rw [hk0] at hk
              simp at hk
              omega
            · rw [hk1] at hk
              simp at hk
              exact heq hk.symm
          have h2g : 2*g ≤ b := by rw [hk]; nlinarith
          left
          rw [hA2]
          nlinarith
      · left
        rw [hA2]
        nlinarith
    · have hb1 : b=1 := by simp [b, hB2]
      have hg1 : g=1 := by change g ≤ b at hgb; omega
      have hC : 2*a = A+1 := by
        dsimp [c, u, v] at hc1
        rw [hB2, hb1] at hc1
        omega
      have hpalt : p=A ∨ p=A+2 := by
        rw [hc1] at hcdet
        dsimp [u] at hcdet
        rw [hB2, hg1] at hcdet
        omega
      have hp_ne : p ≠ A := by
        intro heq
        have hp1 : p=1 := hpA.eq_one_of_dvd (by rw [heq])
        exact hp.ne_one hp1
      have hp_eq : p=A+2 := hpalt.resolve_left hp_ne
      by_cases hAge : 9 ≤ A
      · left
        rw [hB2, hp_eq]
        nlinarith
      · have hcases : A=3 ∨ A=5 ∨ A=7 := by omega
        rcases hcases with h3 | h5 | h7
        · right; left
          exact ⟨by omega, h3, hB2⟩
        · subst A
          have hφ5 : Nat.totient 5 = 4 := by decide
          change 2*Nat.totient 5 = 5+1 at hC
          rw [hφ5] at hC
          omega
        · subst A
          have hφ7 : Nat.totient 7 = 6 := by decide
          change 2*Nat.totient 7 = 7+1 at hC
          rw [hφ7] at hC
          omega
  · left
    have hc2 : 2 ≤ c := by omega
    have hmul : 2*p ≤ p*c := by nlinarith
    rcases hcdet with hd | hd <;> nlinarith

/-- A pair of adjacent equal totients satisfies the five-eighths bound once
    its prime-containing radical has another factor, except the 15/16 shape. -/
theorem adjacent_prime_radical_five_eighths {x y p A : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hcop : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y)
    (hadj : y = x+1 ∨ x = y+1)
    (hp : Nat.Prime p) (hA : 1 < A) (hpA : p.Coprime A)
    (hR : supportRadical x = p*A) (hB : 1 < supportRadical y) :
    8*p < 5*(A*supportRadical y) ∨
      (p=5 ∧ A=3 ∧ supportRadical y=2) := by
  let B := supportRadical y
  let a := Nat.totient A
  let b := Nat.totient B
  let g := Nat.gcd (Nat.totient (supportRadical x)) b
  have hb : 0 < b := Nat.totient_pos.mpr (by omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.totient_pos.mpr (supportRadical_pos x))
  have hgb : g ≤ b := Nat.gcd_le_right _ hb
  have hgdvd : g ∣ b := Nat.gcd_dvd_right _ _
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
  have hcore := unit_determinant_five_eighths_cases hp hA hB hpA hg hgb hgdvd hdet
  rcases hcore with hbound | hexc | ⟨hA2, hBform, hpplus, hgb_eq⟩
  · exact Or.inl hbound
  · exact Or.inr hexc
  · exfalso
    have hL : IndexTwoLehmer B := indexTwoLehmer_of_equation hB hBform
    have ha1 : a = 1 := by simp [a, hA2]
    have hsub : p-1 = 3*g := by
      change B = 2*b+1 at hBform
      change g = b at hgb_eq
      omega
    have hyEq : g*y = B*(p-1) := by
      have hh := h.2
      change g*y = B*((p-1)*a) at hh
      simpa [ha1] using hh
    have hy3 : y = 3*B := by
      apply Nat.mul_left_cancel hg
      calc
        g*y = B*(p-1) := hyEq
        _ = g*(3*B) := by rw [hsub]; ring
    have h3y : 3 ∣ y := by rw [hy3]; exact dvd_mul_right 3 B
    have h3B : 3 ∣ B := prime_dvd_supportRadical hy (by norm_num : Nat.Prime 3) h3y
    exact indexTwoLehmer_not_three hL h3B

/-- Five-eighths bound when p dominates the opposite support; the only
    exceptional adjacent equal-totient pair is 15,16 in this orientation. -/
theorem large_prime_eight_squares_bound {x y p : ℕ}
    (hx : 0 < x) (hy : 1 < y) (hcop : x.Coprime y)
    (hphi : Nat.totient x = Nat.totient y)
    (hadj : y = x+1 ∨ x = y+1)
    (hp : Nat.Prime p) (hpx : p ∣ x)
    (hmax : ∀ q ∈ y.primeFactors, q < p)
    (hcomposite : ¬ Nat.Prime x) :
    8*(p*p) < 5*supportRadical (x*y) ∨ (x=15 ∧ y=16) := by
  have hsquare := large_prime_square_not_dvd (by omega : 0 < y) hphi hp hmax
  obtain ⟨q, hq, hqx, hqp⟩ := other_prime_of_nonsquare hx hp hpx hsquare hcomposite
  obtain ⟨A, hA, hpA, hR⟩ := supportRadical_split hx hp hpx ⟨q, hq, hqx, hqp⟩
  have hB : 1 < supportRadical y := by
    obtain ⟨r, hr, hry⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
    have hrmem : r ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hry, by omega⟩
    have hrdvd : r ∣ supportRadical y := Finset.dvd_prod_of_mem (fun r : ℕ => r) hrmem
    exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (supportRadical_pos y) hrdvd)
  have hbound := adjacent_prime_radical_five_eighths hx (by omega : 0 < y)
    hcop hphi hadj hp hA hpA hR hB
  have hRad : supportRadical (x*y) = supportRadical x * supportRadical y := by
    unfold supportRadical
    rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  rcases hbound with hbound | ⟨hp5, hA3, hB2⟩
  · left
    rw [hRad, hR]
    nlinarith [Nat.mul_lt_mul_of_pos_left hbound hp.pos]
  · right
    have hRx15 : supportRadical x = 15 := by rw [hR, hp5, hA3]
    have hv := equal_totient_support_values hx (by omega : 0 < y) hcop hphi
    dsimp only at hv
    rw [hRx15, hB2] at hv
    have hφ15 : Nat.totient 15 = 8 := by decide
    rw [hφ15, Nat.totient_two] at hv
    norm_num at hv
    exact hv

/-- Largest-prime five-eighths bound for all nonexceptional collisions. -/
theorem collision_largest_eight_squares_lt_five_radical {n p : ℕ}
    (hn : 3 < n) (hnot15 : n ≠ 15) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors)
    (hmax : ∀ q ∈ (n*(n+1)).primeFactors, q ≤ p) :
    8*(p*p) < 5*supportRadical (n*(n+1)) := by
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
    have h := large_prime_eight_squares_bound (by omega : 0 < n) (by omega : 1 < n+1)
      hcop hphi (Or.inl rfl) hp hpn hmaxR hncomp
    rcases h with h | h
    · exact h
    · exact False.elim (hnot15 h.1)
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
    have h := large_prime_eight_squares_bound (by omega : 0 < n+1) (by omega : 1 < n)
      hcop.symm hphi.symm (Or.inr rfl) hp hpn1 hmaxL hn1comp
    rcases h with h | h
    · simpa [mul_comm] using h
    · omega

/-- Global five-eighths radical obstruction for every prime divisor. -/
theorem collision_any_prime_eight_squares_lt_five_radical {n p : ℕ}
    (hn : 3 < n) (hnot15 : n ≠ 15) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors) :
    8*(p*p) < 5*supportRadical (n*(n+1)) := by
  let S := (n*(n+1)).primeFactors
  have hs : S.Nonempty := ⟨p, hpmem⟩
  let P := S.max' hs
  have hPmem : P ∈ S := S.max'_mem hs
  have hPmax : ∀ q ∈ S, q ≤ P := by intro q hq; exact S.le_max' q hq
  have hpP : p ≤ P := S.le_max' p hpmem
  have h := collision_largest_eight_squares_lt_five_radical hn hnot15 hphi hPmem hPmax
  have hsq : p*p ≤ P*P := Nat.mul_self_le_mul_self hpP
  nlinarith

/-- Divisibility form of the five-eighths bound for any support prime. -/
theorem collision_prime_divisor_eight_squares_lt_five_radical {n p : ℕ}
    (hn : 3 < n) (hnot15 : n ≠ 15) (hphi : Nat.totient n = Nat.totient (n+1))
    (hp : Nat.Prime p) (hpdvd : p ∣ n*(n+1)) :
    8*p^2 < 5*supportRadical (n*(n+1)) := by
  have hmem : p ∈ (n*(n+1)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by positivity⟩
  simpa only [pow_two] using
    collision_any_prime_eight_squares_lt_five_radical hn hnot15 hphi hmem

/-- The index 15 is a genuine exception: its support prime 5 fails the bound. -/
theorem collision_fifteen_five_eighths_exception :
    Nat.totient 15 = Nat.totient (15+1) ∧
    (5 : ℕ) ∈ (15*(15+1)).primeFactors ∧
    ¬ 8*(5 : ℕ)^2 < 5*supportRadical (15*(15+1)) := by
  have hpf : (15*(15+1) : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (15*(15+1) : ℕ) = 2^4*3*5 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 2 (by norm_num), Nat.prime_two.primeFactors,
      (by norm_num : Nat.Prime 3).primeFactors, (by norm_num : Nat.Prime 5).primeFactors]
    ext q
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hrad : supportRadical (15*(15+1)) = 30 := by
    unfold supportRadical
    rw [hpf]
    norm_num [Finset.prod_insert, Finset.prod_singleton]
  refine ⟨by decide, ?_, ?_⟩
  · rw [hpf]; simp
  · rw [hrad]; norm_num

/-- Improved quadratic obstruction for a prime p whose complementary support
    product is p+c.  This gives 9(n+1) < 40c² for all nonexceptional collisions. -/
theorem collision_near_euclid_forty_ninth_bound {n p c : ℕ}
    (hn : 3 < n) (hnot15 : n ≠ 15) (hphi : Nat.totient n = Nat.totient (n+1))
    (hpmem : p ∈ (n*(n+1)).primeFactors)
    (hR : supportRadical (n*(n+1)) = p*(p+c)) :
    9*(n+1) < 40*c*c := by
  have hp := (Nat.mem_primeFactors.mp hpmem).1
  have hstrong := collision_any_prime_eight_squares_lt_five_radical hn hnot15 hphi hpmem
  rw [hR] at hstrong
  have hp_lt : 3*p < 5*c := by
    by_contra! hbad
    have hmul : p*(5*c) ≤ p*(3*p) := Nat.mul_le_mul_left p hbad
    nlinarith
  have hcpos : 0 < c := by have := hp.pos; omega
  have hlt1 : (3*p)*(3*(p+c)) < (5*c)*(3*(p+c)) :=
    Nat.mul_lt_mul_of_pos_right hp_lt (by positivity)
  have hlt2 : (5*c)*(3*(p+c)) < (5*c)*(8*c) :=
    Nat.mul_lt_mul_of_pos_left (by omega : 3*(p+c) < 8*c) (by positivity)
  have hlt := hlt1.trans hlt2
  have hnrad := Erdos1003.Partial.collision_succ_lt_radical (by omega : 1 < n) hphi
  change n+1 < supportRadical (n*(n+1)) at hnrad
  rw [hR] at hnrad
  nlinarith

end Erdos1003.Descent
