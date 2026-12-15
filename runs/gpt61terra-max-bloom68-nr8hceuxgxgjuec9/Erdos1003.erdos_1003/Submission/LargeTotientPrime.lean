import Submission.LehmerRadical

/-!
# A sharp global common-totient prime obstruction

The theorem `sharp_global_totient_prime_bound` applies to every odd prime r
in a common totient of consecutive inputs above 3, without any restriction on
support or height.  It proves `(2r+1)(2r+5) <= n+1`, with an exact example of
equality.  It does not assert finiteness of all collisions.  The proof combines
prime-predecessor extraction, a cofactor congruence, an index-two Lehmer
obstruction, and a kernel-checked finite remainder.
-/

namespace Research1003Prime
open scoped Nat
open Finset Nat
open Erdos1003.Descent

/-- If r divides phi(m) but r² does not divide m, then a prime factor of m
    is 1 modulo r. -/
theorem pred_of_dvd_totient_not_square {r m : ℕ}
    (hr : Nat.Prime r) (hm : 0 < m)
    (ht : r ∣ Nat.totient m) (hns : ¬ r^2 ∣ m) :
    ∃ p, Nat.Prime p ∧ p ∣ m ∧ r ∣ p-1 := by
  let R := supportRadical m
  have hR : R ∣ m := Nat.prod_primeFactors_dvd m
  have hprod : r ∣ (m / R) * ∏ p ∈ m.primeFactors, (p-1) := by
    simpa [R, supportRadical] using (Nat.totient_eq_div_primeFactors_mul m ▸ ht)
  rcases hr.dvd_mul.mp hprod with hquot | hpr
  · have hrm : r ∣ m := hquot.trans (Nat.div_dvd_of_dvd hR)
    have hrmem : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrm, by omega⟩
    have hrR : r ∣ R := Finset.dvd_prod_of_mem (fun p : ℕ => p) hrmem
    have hrr : r*r ∣ (m/R)*R := mul_dvd_mul hquot hrR
    rw [Nat.div_mul_cancel hR] at hrr
    exact False.elim (hns (by simpa [pow_two] using hrr))
  · obtain ⟨p, hp, hpd⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p-1)).mp hpr
    have hmemp := Nat.mem_primeFactors.mp hp
    exact ⟨p, hmemp.1, hmemp.2.1, hpd⟩

/-- For odd r, every prime p with r | p-1 satisfies p=1 mod 2r. -/
theorem odd_prime_predecessor_multiple {r p : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hp : Nat.Prime p)
    (hdiv : r ∣ p-1) : 2*r ∣ p-1 := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    have h : r ∣ 1 := by simpa using hdiv
    exact hr.not_dvd_one h
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have htwo : 2 ∣ p-1 := Nat.dvd_iff_mod_eq_zero.mpr (by have := hp.two_le; omega)
  exact (Nat.coprime_two_left.mpr (hr.odd_of_ne_two hr2)).mul_dvd_of_dvd_of_dvd htwo hdiv


/-- With two distinct prime predecessors, two tiny coprime cofactors cannot
    realize both equality of totients and a unit gap. -/
theorem small_cofactor_contradiction {r p q A B u v : ℕ}
    (hr : 0 < r) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpform : p = 2*r*u+1) (hqform : q = 2*r*v+1)
    (hApos : 0 < A) (hBpos : 0 < B)
    (hAbound : A < 2*r) (hBbound : B < 2*r)
    (hcop : A.Coprime B)
    (hdet : p*A+1=q*B)
    (htot : Nat.totient (p*A) = Nat.totient (q*B)) : False := by
  have hpmod : p % (2*r) = 1 := by
    rw [hpform]
    have hh : 1 < 2*r := by omega
    simp [Nat.add_mod, Nat.mod_eq_of_lt hh]
  have hqmod : q % (2*r) = 1 := by
    rw [hqform]
    have hh : 1 < 2*r := by omega
    simp [Nat.add_mod, Nat.mod_eq_of_lt hh]
  have hmod : (A+1) % (2*r) = B := by
    have hh := congrArg (fun x : ℕ => x % (2*r)) hdet
    simp [Nat.add_mod, Nat.mul_mod, hpmod, hqmod,
      Nat.mod_eq_of_lt hBbound] at hh
    simpa [Nat.add_mod] using hh
  have hAplus : A+1 < 2*r := by
    by_contra ha
    have heq : A+1=2*r := by omega
    rw [heq, Nat.mod_self] at hmod
    omega
  have hAB : A+1 = B := by simpa [Nat.mod_eq_of_lt hAplus] using hmod
  have hmul : (2*r)*(u*A) = (2*r)*(v*B) := by
    have hh := hdet
    rw [hpform, hqform, ← hAB] at hh
    nlinarith
  have huv : u*A = v*B := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*r) hmul
  have hu : 0 < u := by
    by_contra hh
    have : u=0 := by omega
    rw [this] at hpform
    simp at hpform
    have := hp.two_le
    omega
  have hpu : p.Coprime A := hp.coprime_iff_not_dvd.mpr (by
    apply Nat.not_dvd_of_pos_of_lt hApos
    rw [hpform]
    nlinarith)
  have hqv : q.Coprime B := hq.coprime_iff_not_dvd.mpr (by
    apply Nat.not_dvd_of_pos_of_lt hBpos
    rw [hqform]
    have hv : 0 < v := by
      by_contra hh
      have : v=0 := by omega
      rw [this] at hqform
      simp at hqform
      have := hq.two_le
      omega
    nlinarith)
  have ht : u*Nat.totient A = v*Nat.totient B := by
    rw [Nat.totient_mul hpu, Nat.totient_mul hqv,
      Nat.totient_prime hp, Nat.totient_prime hq, hpform, hqform] at htot
    simp only [Nat.add_sub_cancel] at htot
    have heq : (2*r)*(u*Nat.totient A) = (2*r)*(v*Nat.totient B) := by nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*r) heq
  have hratio : A*Nat.totient B = B*Nat.totient A := by
    apply Nat.eq_of_mul_eq_mul_left hu
    calc
      u*(A*Nat.totient B) = (u*A)*Nat.totient B := by ring
      _ = (v*B)*Nat.totient B := by rw [huv]
      _ = B*(v*Nat.totient B) := by ring
      _ = B*(u*Nat.totient A) := by rw [ht]
      _ = u*(B*Nat.totient A) := by ring
  have hone := Erdos1003.Partial.coprime_equal_phi_ratios hApos hBpos hcop hratio
  omega

/-- Global no-square branch: no bound on the number of prime divisors is
    assumed.  The number r may divide an input once, or neither input. -/
theorem nonsquare_common_totient_prime_bound {n r : ℕ}
    (hn : 0 < n) (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (ht : r ∣ Nat.totient n) (hns : ¬ r^2 ∣ n*(n+1)) :
    4*r^2 < n+1 := by
  by_contra hbad
  have hN : n+1 ≤ 4*r^2 := by omega
  have hnx : ¬ r^2 ∣ n := by
    intro hh
    exact hns (dvd_mul_of_dvd_left hh (n+1))
  have hny : ¬ r^2 ∣ n+1 := by
    intro hh
    exact hns (dvd_mul_of_dvd_right hh n)
  obtain ⟨p, hp, hpn, hpr⟩ := pred_of_dvd_totient_not_square hr hn ht hnx
  have ht2 : r ∣ Nat.totient (n+1) := hphi ▸ ht
  obtain ⟨q, hq, hqn, hqr⟩ := pred_of_dvd_totient_not_square hr (by omega) ht2 hny
  have hp2r := odd_prime_predecessor_multiple hr hr2 hp hpr
  have hq2r := odd_prime_predecessor_multiple hr hr2 hq hqr
  obtain ⟨u, hu⟩ := hp2r
  obtain ⟨v, hv⟩ := hq2r
  have hpform : p = 2*r*u+1 := by have := hp.two_le; omega
  have hqform : q = 2*r*v+1 := by have := hq.two_le; omega
  have hup : 0 < u := by
    by_contra hh
    have : u=0 := by omega
    rw [this] at hpform
    simp at hpform
    have := hp.two_le
    omega
  have hvp : 0 < v := by
    by_contra hh
    have : v=0 := by omega
    rw [this] at hqform
    simp at hqform
    have := hq.two_le
    omega
  have hpge : 2*r+1 ≤ p := by rw [hpform]; nlinarith
  have hqge : 2*r+1 ≤ q := by rw [hqform]; nlinarith
  obtain ⟨A, hA⟩ := hpn
  obtain ⟨B, hB⟩ := hqn
  have hApos : 0 < A := by rw [hA] at hn; nlinarith
  have hBpos : 0 < B := by
    have hnplus : 0 < n+1 := by omega
    rw [hB] at hnplus
    nlinarith
  have hAbound : A < 2*r := by
    by_contra hh
    have hlarge : 2*r ≤ A := by omega
    have hm := Nat.mul_le_mul hpge hlarge
    have hn' : p*A ≤ 4*r^2 := by omega
    nlinarith
  have hBbound : B < 2*r := by
    by_contra hh
    have hlarge : 2*r ≤ B := by omega
    have hm := Nat.mul_le_mul hqge hlarge
    have hn' : q*B ≤ 4*r^2 := by omega
    nlinarith
  have hcop0 : n.Coprime (n+1) := by simp
  have hAd : A ∣ n := by rw [hA]; exact dvd_mul_left A p
  have hBd : B ∣ n+1 := by rw [hB]; exact dvd_mul_left B q
  have hcop : A.Coprime B := hcop0.of_dvd hAd hBd
  have hdet : p*A+1=q*B := by omega
  have htot : Nat.totient (p*A) = Nat.totient (q*B) := by rw [← hA, ← hB]; exact hphi
  exact small_cofactor_contradiction (by have := hr.pos; omega) hp hq hpform hqform
    hApos hBpos hAbound hBbound hcop hdet htot


/-- Consecutive cofactors of two predecessor primes are impossible.  The
    statement is global: there is no upper bound on either cofactor. -/
theorem consecutive_cofactor_contradiction {r p q A u v : ℕ}
    (hr : 0 < r) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpform : p = 2*r*u+1) (hqform : q = 2*r*v+1)
    (hApos : 0 < A) (hdet : p*A+1=q*(A+1))
    (htot : Nat.totient (p*A) = Nat.totient (q*(A+1))) : False := by
  have hu : 0 < u := by
    by_contra hh
    have : u=0 := by omega
    rw [this] at hpform
    simp at hpform
    have := hp.two_le
    omega
  have hv : 0 < v := by
    by_contra hh
    have : v=0 := by omega
    rw [this] at hqform
    simp at hqform
    have := hq.two_le
    omega
  have huv : u*A = v*(A+1) := by
    have hmul : (2*r)*(u*A) = (2*r)*(v*(A+1)) := by
      rw [hpform, hqform] at hdet
      nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*r) hmul
  have huvlt : v < u := by nlinarith [huv]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show v ≤ u by omega)
  have hdpos : 0 < d := by omega
  have hvd : v = d*A := by rw [hd] at huv; nlinarith
  have hvge : A ≤ v := by rw [hvd]; nlinarith
  have huge : A+1 ≤ u := by omega
  have hpgt : A < p := by rw [hpform]; nlinarith
  have hqgt : A+1 < q := by rw [hqform]; nlinarith
  have hpA : p.Coprime A := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hApos hpgt)
  have hqA : q.Coprime (A+1) := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) hqgt)
  have hph : u*Nat.totient A = v*Nat.totient (A+1) := by
    rw [Nat.totient_mul hpA, Nat.totient_mul hqA,
      Nat.totient_prime hp, Nat.totient_prime hq, hpform, hqform] at htot
    simp only [Nat.add_sub_cancel] at htot
    have heq : (2*r)*(u*Nat.totient A) = (2*r)*(v*Nat.totient (A+1)) := by nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*r) heq
  have hratio : A*Nat.totient (A+1) = (A+1)*Nat.totient A := by
    apply Nat.eq_of_mul_eq_mul_left hu
    calc
      u*(A*Nat.totient (A+1)) = (u*A)*Nat.totient (A+1) := by ring
      _ = (v*(A+1))*Nat.totient (A+1) := by rw [huv]
      _ = (A+1)*(v*Nat.totient (A+1)) := by ring
      _ = (A+1)*(u*Nat.totient A) := by rw [hph]
      _ = u*((A+1)*Nat.totient A) := by ring
  have hc : A.Coprime (A+1) := by simp
  have hone := Erdos1003.Partial.coprime_equal_phi_ratios hApos (by omega) hc hratio
  omega

/-- Two bounded cofactors with the necessary modular relation differ by
    one of three specified multiples of the modulus. -/
theorem close_cofactor_cases {M A B : ℕ}
    (hM : 6 ≤ M) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hAhi : A ≤ M+4) (hBhi : B ≤ M+4)
    (hmod : (A+1)%M = B%M) :
    B+M=A+1 ∨ B=A+1 ∨ B=A+1+M := by
  have hA2 : A+1 < 2*M := by omega
  have hB2 : B < 2*M := by omega
  by_cases ha : A+1 < M
  · rw [Nat.mod_eq_of_lt ha] at hmod
    by_cases hb : B < M
    · rw [Nat.mod_eq_of_lt hb] at hmod
      exact Or.inr (Or.inl hmod.symm)
    · rw [Nat.mod_eq_sub_mod (by omega : M ≤ B),
          Nat.mod_eq_of_lt (by omega : B-M < M)] at hmod
      right; right; omega
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ A+1),
        Nat.mod_eq_of_lt (by omega : A+1-M < M)] at hmod
    by_cases hb : B < M
    · rw [Nat.mod_eq_of_lt hb] at hmod
      left; omega
    · rw [Nat.mod_eq_sub_mod (by omega : M ≤ B),
          Nat.mod_eq_of_lt (by omega : B-M < M)] at hmod
      right; left; omega

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-- The negative-modulus case under the sharp global barrier. -/
theorem backward_cofactor_contradiction {r p q A B u v : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpform : p = 2*r*u+1) (hqform : q = 2*r*v+1)
    (_hA : 2 ≤ A) (hB : 2 ≤ B) (hAhi : A ≤ 2*r+4)
    (hback : B+2*r=A+1) (hdet : p*A+1=q*B)
    (hsize : p*A+1 < (2*r+1)*(2*r+5))
    (htot : Nat.totient (p*A) = Nat.totient (q*B)) : False := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hu : 1 ≤ u := by
    by_contra hh
    have : u=0 := by omega
    rw [this] at hpform
    simp at hpform
    have := hp.two_le
    omega
  have hv : 1 ≤ v := by
    by_contra hh
    have : v=0 := by omega
    rw [this] at hqform
    simp at hqform
    have := hq.two_le
    omega
  have hAge : 2*r+1 ≤ A := by omega
  have hBhi : B ≤ 5 := by omega
  have hu1 : u=1 := by
    by_contra hh
    have hu2 : 2 ≤ u := by omega
    have hpge : 4*r+1 ≤ p := by rw [hpform]; nlinarith
    have hm := Nat.mul_le_mul hpge hAge
    nlinarith
  have hp1 : p=2*r+1 := by rw [hu1] at hpform; simpa using hpform
  have hBeq : B*v = 2*r+B := by
    have hmul : (2*r)*(B*v) = (2*r)*(2*r+B) := by
      rw [hp1, hqform] at hdet
      nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*r) hmul
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hv
  have hBdvd : B ∣ 2*r := by
    refine ⟨w, ?_⟩
    rw [hw] at hBeq
    nlinarith
  have hcases : B=2 ∨ B=3 ∨ B=4 ∨ B=5 := by omega
  rcases hcases with hb | hb | hb | hb
  · have hAp : A=p := by omega
    have heven : Even (q*B) := by rw [hb]; exact even_iff_two_dvd.mpr (dvd_mul_left 2 q)
    have hsmall := Erdos1003.Partial.even_totient_le_half heven
    rw [← htot, hAp] at hsmall
    have hphiP : Nat.totient (p*p) = p*(p-1) := by
      simpa [pow_two] using (Nat.totient_prime_pow hp (by norm_num : 0 < (2:ℕ)))
    rw [hphiP, hp1] at hsmall
    simp only [Nat.add_sub_cancel] at hsmall
    rw [hb, hAp, hp1] at hdet
    nlinarith
  · have h3r : 3 ∣ r := by
      have h3mul : 3 ∣ 2*r := by simpa [hb] using hBdvd
      rcases Nat.prime_three.dvd_mul.mp h3mul with h | h
      · norm_num at h
      · exact h
    have hr3eq : r=3 := by
      rcases (Nat.dvd_prime hr).mp h3r with h | h <;> omega
    have hp7 : p=7 := by omega
    have hA8 : A=8 := by omega
    have hq19 : q=19 := by nlinarith [hdet]
    have hwrong : Nat.totient 56 = Nat.totient 57 := by
      simpa [hp7, hA8, hq19, hb] using htot
    have hneq : Nat.totient 56 ≠ Nat.totient 57 := by decide
    exact hneq hwrong
  · have h4 : 4 ∣ 2*r := by simpa [hb] using hBdvd
    obtain ⟨a, ha⟩ := hr.odd_of_ne_two hr2
    obtain ⟨b, hb'⟩ := h4
    omega
  · have h5r : 5 ∣ r := by
      have h5mul : 5 ∣ 2*r := by simpa [hb] using hBdvd
      rcases (show Nat.Prime 5 by norm_num).dvd_mul.mp h5mul with h | h
      · norm_num at h
      · exact h
    have hr5 : r=5 := by
      rcases (Nat.dvd_prime hr).mp h5r with h | h <;> omega
    have hp11 : p=11 := by omega
    have hA14 : A=14 := by omega
    have hq31 : q=31 := by nlinarith [hdet]
    have hwrong : Nat.totient 154 = Nat.totient 155 := by
      simpa [hp11, hA14, hq31, hb] using htot
    have hneq : Nat.totient 154 ≠ Nat.totient 155 := by decide
    exact hneq hwrong

/-- The positive-modulus case under the sharp global barrier. -/
theorem forward_cofactor_contradiction {r p q A B u v : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpform : p = 2*r*u+1) (hqform : q = 2*r*v+1)
    (hA : 2 ≤ A) (hBhi : B ≤ 2*r+4)
    (hforward : B=A+1+2*r) (hdet : p*A+1=q*B)
    (hsize : p*A+1 < (2*r+1)*(2*r+5))
    (htot : Nat.totient (p*A) = Nat.totient (q*B)) : False := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hu : 1 ≤ u := by
    by_contra hh
    have : u=0 := by omega
    rw [this] at hpform
    simp at hpform
    have := hp.two_le
    omega
  have hv : 1 ≤ v := by
    by_contra hh
    have : v=0 := by omega
    rw [this] at hqform
    simp at hqform
    have := hq.two_le
    omega
  have hpge : 2*r+1 ≤ p := by rw [hpform]; nlinarith
  have hBge : 2*r+3 ≤ B := by omega
  have hAhi : A ≤ 3 := by omega
  have hv1 : v=1 := by
    by_contra hh
    have hv2 : 2 ≤ v := by omega
    have hqge : 4*r+1 ≤ q := by rw [hqform]; nlinarith
    have hm := Nat.mul_le_mul hqge hBge
    nlinarith
  have hq1 : q=2*r+1 := by rw [hv1] at hqform; simpa using hqform
  have hcases : A=2 ∨ A=3 := by omega
  rcases hcases with ha | ha
  · have hBform : B=2*r+3 := by omega
    have huform : u=r+2 := by
      rw [ha, hBform, hq1, hpform] at hdet
      nlinarith
    have hpne2 : p ≠ 2 := by omega
    have hphi2p : Nat.totient (p*2) = p-1 := by
      rw [Nat.mul_comm p 2, Nat.totient_two_mul_of_odd (hp.odd_of_ne_two hpne2),
        Nat.totient_prime hp]
    have hcp : q.Coprime B := by
      rw [hq1, hBform]
      have hh : (2*r+1).Coprime 2 := Nat.coprime_two_right.mpr ⟨r, by omega⟩
      have hh' := Nat.coprime_add_self_right.mpr hh
      have hsum : 2 + (2*r+1) = 2*r+3 := by omega
      simpa only [hsum] using hh'
    have hph := htot
    rw [ha, hphi2p, Nat.totient_mul hcp, Nat.totient_prime hq,
      hpform, huform, hq1] at hph
    simp only [Nat.add_sub_cancel] at hph
    have hBphi : r+2 = Nat.totient B := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*r by omega)
      nlinarith
    have heven := Nat.totient_even (show 2 < B by omega)
    obtain ⟨a, ha'⟩ := hr.odd_of_ne_two hr2
    obtain ⟨b, hb'⟩ := heven
    omega
  · have hBform : B=2*r+4 := by omega
    have hpcop : (3:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    have hphi3p : Nat.totient (p*3) = 2*(p-1) := by
      rw [Nat.mul_comm p 3, Nat.totient_mul hpcop,
        Nat.totient_prime Nat.prime_three, Nat.totient_prime hp]
    have heven : Even (q*B) := by
      rw [hBform]
      refine ⟨q*(r+2), ?_⟩
      ring
    have hsmall := Erdos1003.Partial.even_totient_le_half heven
    rw [← htot, ha, hphi3p] at hsmall
    have hsub := Nat.sub_add_cancel (show 1 ≤ p by omega)
    rw [ha] at hdet
    nlinarith

/-- Sharp lower barrier for a common odd totient prime when its square does
    not divide the product of the neighboring inputs.  Equality is attained
    by the actual collision n=164, r=5. -/
theorem sharp_nonsquare_totient_prime_bound {n r : ℕ}
    (hn : 3 < n) (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (ht : r ∣ Nat.totient n) (hns : ¬ r^2 ∣ n*(n+1)) :
    (2*r+1)*(2*r+5) ≤ n+1 := by
  by_contra hbad
  have hN : n+1 < (2*r+1)*(2*r+5) := by omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hnx : ¬ r^2 ∣ n := by
    intro hh
    exact hns (dvd_mul_of_dvd_left hh (n+1))
  have hny : ¬ r^2 ∣ n+1 := by
    intro hh
    exact hns (dvd_mul_of_dvd_right hh n)
  obtain ⟨p, hp, hpn, hpr⟩ := pred_of_dvd_totient_not_square hr (by omega) ht hnx
  have ht2 : r ∣ Nat.totient (n+1) := hphi ▸ ht
  obtain ⟨q, hq, hqn, hqr⟩ := pred_of_dvd_totient_not_square hr (by omega) ht2 hny
  have hp2r := odd_prime_predecessor_multiple hr hr2 hp hpr
  have hq2r := odd_prime_predecessor_multiple hr hr2 hq hqr
  obtain ⟨u, hu⟩ := hp2r
  obtain ⟨v, hv⟩ := hq2r
  have hpform : p = 2*r*u+1 := by have := hp.two_le; omega
  have hqform : q = 2*r*v+1 := by have := hq.two_le; omega
  have hup : 0 < u := by
    by_contra hh
    have : u=0 := by omega
    rw [this] at hpform
    simp at hpform
    have := hp.two_le
    omega
  have hvp : 0 < v := by
    by_contra hh
    have : v=0 := by omega
    rw [this] at hqform
    simp at hqform
    have := hq.two_le
    omega
  have hpge : 2*r+1 ≤ p := by rw [hpform]; nlinarith
  have hqge : 2*r+1 ≤ q := by rw [hqform]; nlinarith
  obtain ⟨A, hA⟩ := hpn
  obtain ⟨B, hB⟩ := hqn
  have hApos : 0 < A := by rw [hA] at hn; nlinarith
  have hBpos : 0 < B := by
    have hnplus : 0 < n+1 := by omega
    rw [hB] at hnplus
    nlinarith
  have hnnot : ¬ Nat.Prime n := by
    intro h
    have hh := (Erdos1003.Partial.collision_prime_left_exact n).mp ⟨h, hphi⟩
    omega
  have hNnot : ¬ Nat.Prime (n+1) := by
    intro h
    have hh := Erdos1003.Partial.solution_with_prime_successor hphi h
    omega
  have hA2 : 2 ≤ A := by
    by_contra hh
    have hA1 : A=1 := by omega
    have heq : n=p := by simpa [hA1] using hA
    apply hnnot
    simpa [heq] using hp
  have hB2 : 2 ≤ B := by
    by_contra hh
    have hB1 : B=1 := by omega
    have heq : n+1=q := by simpa [hB1] using hB
    apply hNnot
    simpa [heq] using hq
  have hAhi : A ≤ 2*r+4 := by
    by_contra hh
    have hlarge : 2*r+5 ≤ A := by omega
    have hm := Nat.mul_le_mul hpge hlarge
    have hn' : p*A < (2*r+1)*(2*r+5) := by omega
    nlinarith
  have hBhi : B ≤ 2*r+4 := by
    by_contra hh
    have hlarge : 2*r+5 ≤ B := by omega
    have hm := Nat.mul_le_mul hqge hlarge
    have hn' : q*B < (2*r+1)*(2*r+5) := by omega
    nlinarith
  have hpmod : p % (2*r) = 1 := by
    rw [hpform]
    have hh : 1 < 2*r := by omega
    simp [Nat.add_mod, Nat.mod_eq_of_lt hh]
  have hqmod : q % (2*r) = 1 := by
    rw [hqform]
    have hh : 1 < 2*r := by omega
    simp [Nat.add_mod, Nat.mod_eq_of_lt hh]
  have hdet : p*A+1=q*B := by omega
  have htot : Nat.totient (p*A) = Nat.totient (q*B) := by rw [← hA, ← hB]; exact hphi
  have hmod : (A+1) % (2*r) = B % (2*r) := by
    have hh := congrArg (fun x : ℕ => x % (2*r)) hdet
    simp [Nat.add_mod, Nat.mul_mod, hpmod, hqmod] at hh
    simpa [Nat.add_mod] using hh
  have hsize : p*A+1 < (2*r+1)*(2*r+5) := by omega
  rcases close_cofactor_cases (show 6 ≤ 2*r by omega) hA2 hB2 hAhi hBhi hmod with
    hback | hadj | hforward
  · exact backward_cofactor_contradiction hr hr2 hp hq hpform hqform hA2 hB2 hAhi
      hback hdet hsize htot
  · have hdet' : p*A+1=q*(A+1) := by simpa [hadj] using hdet
    have htot' : Nat.totient (p*A) = Nat.totient (q*(A+1)) := by simpa [hadj] using htot
    exact consecutive_cofactor_contradiction (by omega) hp hq hpform hqform hApos hdet' htot'
  · exact forward_cofactor_contradiction hr hr2 hp hq hpform hqform hA2 hBhi
      (by omega) hdet hsize htot

/-- A square input with multiplier four is excluded by the index-two Lehmer
    obstruction when the successor `2*r+1` is prime. -/
theorem square_four_lehmer_barrier {r : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hrbig : 3 < r)
    (hq : Nat.Prime (2*r+1)) :
    Nat.totient (4*r^2) ≠ Nat.totient ((2*r-1)*(2*r+1)) := by
  intro hphi
  let b := 2*r-1
  have hbold : Odd b := by
    refine ⟨r-1, ?_⟩
    dsimp [b]
    omega
  have hbgt : 1 < b := by dsimp [b]; omega
  have h2r : (2:ℕ).Coprime r := Nat.coprime_two_left.mpr (hr.odd_of_ne_two hr2)
  have h4r : (4:ℕ).Coprime (r^2) := by
    have h := (h2r.pow_left 2).pow_right 2
    simpa using h
  have hphi4 : Nat.totient (4*r^2) = 2*r*(r-1) := by
    rw [Nat.totient_mul h4r, Nat.totient_prime_pow hr (by norm_num : 0 < (2:ℕ))]
    have hfour : Nat.totient 4 = 2 := by decide
    simp [hfour, Nat.mul_assoc]
  have hbq : b.Coprime (2*r+1) := by
    have hh : b.Coprime 2 := Nat.coprime_two_right.mpr hbold
    have hh' := Nat.coprime_add_self_right.mpr hh
    have hsum : 2+b=2*r+1 := by dsimp [b]; omega
    simpa only [hsum] using hh'
  have hbphi : Nat.totient b = r-1 := by
    have heq := hphi
    change Nat.totient (4*r^2) = Nat.totient (b*(2*r+1)) at heq
    rw [hphi4, Nat.totient_mul hbq, Nat.totient_prime hq] at heq
    simp only [Nat.add_sub_cancel] at heq
    have hmul : (2*r)*Nat.totient b = (2*r)*(r-1) := by nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*r) hmul
  have hLeq : b=2*Nat.totient b+1 := by rw [hbphi]; dsimp [b]; omega
  have hbnot : ¬ Nat.Prime b := by
    intro hh
    rw [Nat.totient_prime hh] at hLeq
    have := hh.two_le
    omega
  have hindex : IndexTwoLehmer b := ⟨hbgt, hbnot, hLeq⟩
  have hn3 := indexTwoLehmer_not_three hindex
  have hr3 : ¬ 3 ∣ r := by
    intro hh
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hh
    omega
  have hq3 : ¬ 3 ∣ 2*r+1 := by
    intro hh
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hh
    omega
  have hrmod0 : r % 3 ≠ 0 := by
    intro hh
    exact hr3 (Nat.dvd_iff_mod_eq_zero.mpr hh)
  have hqmod0 : (2*r+1) % 3 ≠ 0 := by
    intro hh
    exact hq3 (Nat.dvd_iff_mod_eq_zero.mpr hh)
  have hrmod : r % 3 = 2 := by omega
  have hb3 : 3 ∣ b := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    dsimp [b]
    omega
  exact hn3 hb3

/-- The square of an odd r is r modulo 2r. -/
theorem odd_square_mod_twice {r : ℕ} (hr : Odd r) (hpos : 0 < r) :
    r^2 % (2*r) = r := by
  obtain ⟨t, ht⟩ := hr
  have heq : r^2 = (2*r)*t + r := by nlinarith
  rw [heq, Nat.add_mod]
  simp [Nat.mod_eq_of_lt (show r < 2*r by omega)]

/-- If the neighboring cofactor is below 2r on the +1 side, an even
    multiplier would make it 1; the remaining cofactor is r+1. -/
theorem square_cofactor_plus {r a b : ℕ}
    (hr : Odd r) (hrbig : 3 ≤ r) (ha1 : 1 ≤ a) (ha4 : a ≤ 4)
    (hb2 : 2 ≤ b) (hbhi : b < 2*r)
    (hmod : b % (2*r) = (a*r^2+1) % (2*r)) :
    (a=1 ∨ a=3) ∧ b=r+1 := by
  have hs := odd_square_mod_twice hr (by omega : 0 < r)
  have hbase : b = (a*r+1) % (2*r) := by
    simpa [Nat.add_mod, Nat.mul_mod, hs, Nat.mod_eq_of_lt hbhi] using hmod
  have hrlt : r < 2*r := by omega
  have hr1lt : r+1 < 2*r := by omega
  have h1 : (r+1)%(2*r) = r+1 := Nat.mod_eq_of_lt hr1lt
  have h2 : (2*r+1)%(2*r) = 1 := by
    simp [Nat.mod_eq_of_lt (show 1 < 2*r by omega)]
  have h3 : (3*r+1)%(2*r) = r+1 := by
    have heq : 3*r+1=2*r+(r+1) := by omega
    rw [heq]
    simp [Nat.mod_eq_of_lt hr1lt]
  have h4 : (4*r+1)%(2*r) = 1 := by
    have heq : 4*r+1 = (2*r)*2+1 := by ring
    rw [heq]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2*r by omega)]
  interval_cases a <;> simp_all

/-- On the -1 side, the cofactor is r-1 for odd multipliers and 2r-1
    for even multipliers. -/
theorem square_cofactor_minus {r a b : ℕ}
    (hr : Odd r) (hrbig : 3 ≤ r) (ha1 : 1 ≤ a) (ha4 : a ≤ 4)
    (_hb2 : 2 ≤ b) (hbhi : b < 2*r)
    (hmod : (b+1) % (2*r) = (a*r^2) % (2*r)) :
    ((a=1 ∨ a=3) ∧ b+1=r) ∨ ((a=2 ∨ a=4) ∧ b+1=2*r) := by
  have hs := odd_square_mod_twice hr (by omega : 0 < r)
  have hbase : (b+1) % (2*r) = (a*r) % (2*r) := by
    simpa [Nat.mul_mod, hs] using hmod
  have hrlt : r < 2*r := by omega
  have h1 : r%(2*r)=r := Nat.mod_eq_of_lt hrlt
  have h2 : (2*r)%(2*r)=0 := Nat.mod_self _
  have h3 : (3*r)%(2*r)=r := by
    have heq : 3*r=2*r+r := by omega
    rw [heq]
    simp [Nat.mod_eq_of_lt hrlt]
  have h4 : (4*r)%(2*r)=0 := by
    have heq : 4*r=(2*r)*2 := by ring
    rw [heq]
    simp
  have hsmall : b+1 ≤ 2*r := by omega
  by_cases hh : b+1 < 2*r
  · rw [Nat.mod_eq_of_lt hh] at hbase
    interval_cases a
    · left; refine ⟨Or.inl rfl, ?_⟩
      simpa [h1] using hbase
    · simp [h2] at hbase
    · left; refine ⟨Or.inr rfl, ?_⟩
      simpa [h3] using hbase
    · simp [h4] at hbase
  · have hh' : b+1=2*r := by omega
    rw [hh', Nat.mod_self] at hbase
    interval_cases a
    · have he : 0=r := by simpa [h1] using hbase
      omega
    · right; exact ⟨Or.inl rfl, hh'⟩
    · have he : 0=r := by simpa [h3] using hbase
      omega
    · right; exact ⟨Or.inr rfl, hh'⟩

/-- For r at least 13, no adjacent equal-totient pair has a member ar²
    with multiplier 1 <= a <= 4. -/
theorem large_prime_small_square_multiplier {r a y : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hrbig : 13 ≤ r)
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4)
    (hstep : y=a*r^2+1 ∨ y+1=a*r^2)
    (hphi : Nat.totient (a*r^2) = Nat.totient y) : False := by
  have hrodd := hr.odd_of_ne_two hr2
  have hxgt : 5 < a*r^2 := by
    have hh := Nat.mul_le_mul_right (r^2) ha1
    nlinarith
  have hygt : 3 < y := by rcases hstep with h | h <;> omega
  have hco : (a*r^2).Coprime y := by
    rcases hstep with h | h
    · rw [h]
      simp
    · have heq : a*r^2 = y+1 := by omega
      rw [heq]
      simp
  have hynot : ¬ Nat.Prime y := by
    intro hyp
    rcases hstep with h | h
    · have hh : Nat.totient (a*r^2) = Nat.totient (a*r^2+1) := by simpa [h] using hphi
      have hyp' : Nat.Prime (a*r^2+1) := by simpa [h] using hyp
      have hh' := Erdos1003.Partial.solution_with_prime_successor hh hyp'
      omega
    · have hh : Nat.totient y = Nat.totient (y+1) := by simpa [h] using hphi.symm
      have hh' := (Erdos1003.Partial.collision_prime_left_exact y).mp ⟨hyp, hh⟩
      omega
  have hr2dvd : r^2 ∣ a*r^2 := dvd_mul_left (r^2) a
  have htd := Nat.totient_dvd_of_dvd hr2dvd
  rw [Nat.totient_prime_pow hr (by norm_num : 0 < (2:ℕ))] at htd
  have hrt : r ∣ Nat.totient (a*r^2) := by
    apply dvd_trans (show r ∣ r*(r-1) from dvd_mul_right r (r-1))
    simpa using htd
  have hrx : r ∣ a*r^2 := by
    refine ⟨a*r, ?_⟩
    ring
  have hry : ¬ r ∣ y := by
    intro hh
    have hh' := Nat.eq_one_of_dvd_coprimes hco hrx hh
    have := hr.two_le
    omega
  have hny : ¬ r^2 ∣ y := by
    intro hh
    apply hry
    exact (show r ∣ r^2 by simp).trans hh
  have hryphi : r ∣ Nat.totient y := hphi ▸ hrt
  obtain ⟨q, hq, hqy, hqr⟩ := pred_of_dvd_totient_not_square hr (by omega) hryphi hny
  have hq2r := odd_prime_predecessor_multiple hr hr2 hq hqr
  obtain ⟨v, hv⟩ := hq2r
  have hqform : q=2*r*v+1 := by have := hq.two_le; omega
  have hvpos : 0 < v := by
    by_contra hh
    have : v=0 := by omega
    rw [this] at hqform
    simp at hqform
    have := hq.two_le
    omega
  have hqge : 2*r+1 ≤ q := by rw [hqform]; nlinarith
  obtain ⟨b, hb⟩ := hqy
  have hbpos : 0 < b := by rw [hb] at hygt; nlinarith
  have hb2 : 2 ≤ b := by
    by_contra hh
    have hb1 : b=1 := by omega
    have hyq : y=q := by simpa [hb1] using hb
    apply hynot
    simpa [hyq] using hq
  have hyhi : y ≤ 4*r^2+1 := by
    have hm := Nat.mul_le_mul_right (r^2) ha4
    rcases hstep with h | h <;> nlinarith
  have hbhi : b < 2*r := by
    by_contra hh
    have hlarge : 2*r ≤ b := by omega
    have hm := Nat.mul_le_mul hqge hlarge
    nlinarith
  have hqmod : q%(2*r)=1 := by
    rw [hqform]
    simp [Nat.mod_eq_of_lt (show 1 < 2*r by omega)]
  rcases hstep with hplus | hminus
  · have heq : q*b = a*r^2+1 := by omega
    have hmod : b%(2*r)=(a*r^2+1)%(2*r) := by
      have hh := congrArg (fun x : ℕ => x%(2*r)) heq
      simpa [Nat.mul_mod, hqmod] using hh
    obtain ⟨haodd, hbform⟩ := square_cofactor_plus hrodd (by omega) ha1 ha4 hb2 hbhi hmod
    rcases haodd with ha | ha
    · have hm := Nat.mul_le_mul_right (r+1) hqge
      rw [ha, hbform] at heq
      nlinarith
    · have hqlt : q < 4*r+1 := by
        by_contra hh
        have hqbig : 4*r+1 ≤ q := by omega
        have hm := Nat.mul_le_mul_right (r+1) hqbig
        rw [ha, hbform] at heq
        nlinarith
      have hv1 : v=1 := by
        by_contra hh
        have hv2 : 2 ≤ v := by omega
        rw [hqform] at hqlt
        nlinarith
      rw [ha, hbform, hqform, hv1] at heq
      nlinarith
  · have heq : q*b+1 = a*r^2 := by omega
    have hmod : (b+1)%(2*r)=(a*r^2)%(2*r) := by
      have hh := congrArg (fun x : ℕ => x%(2*r)) heq
      simpa [Nat.add_mod, Nat.mul_mod, hqmod] using hh
    rcases square_cofactor_minus hrodd (by omega) ha1 ha4 hb2 hbhi hmod with
      ⟨haodd, hbform⟩ | ⟨haeven, hbform⟩
    · have hbval : b=r-1 := by omega
      rcases haodd with ha | ha
      · have hm := Nat.mul_le_mul_right (r-1) hqge
        rw [ha, hbval] at heq
        nlinarith
      · have hqlt : q < 4*r+1 := by
          by_contra hh
          have hqbig : 4*r+1 ≤ q := by omega
          have hm := Nat.mul_le_mul_right (r-1) hqbig
          have hsub := Nat.sub_add_cancel (show 1 ≤ r by omega)
          rw [ha, hbval] at heq
          nlinarith
        have hv1 : v=1 := by
          by_contra hh
          have hv2 : 2 ≤ v := by omega
          rw [hqform] at hqlt
          nlinarith
        have hsub := Nat.sub_add_cancel (show 1 ≤ r by omega)
        rw [ha, hbval, hqform, hv1] at heq
        nlinarith
    · have hbval : b=2*r-1 := by omega
      rcases haeven with ha | ha
      · have hm := Nat.mul_le_mul_right (2*r-1) hqge
        have hsub := Nat.sub_add_cancel (show 1 ≤ 2*r by omega)
        rw [ha, hbval] at heq
        nlinarith
      · have hsub := Nat.sub_add_cancel (show 1 ≤ 2*r by omega)
        have hprod : q*(2*r-1) = (2*r+1)*(2*r-1) := by
          rw [ha, hbval] at heq
          nlinarith
        have hqval : q=2*r+1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2*r-1) hprod
        have hqprime : Nat.Prime (2*r+1) := by simpa [hqval] using hq
        have hyform : y=(2*r-1)*(2*r+1) := by rw [hb, hqval, hbval]; ring
        have hwrong : Nat.totient (4*r^2) = Nat.totient ((2*r-1)*(2*r+1)) := by
          simpa [ha, hyform] using hphi
        exact square_four_lehmer_barrier hr hr2 (by omega) hqprime hwrong

def tinySquarePrimes : Finset ℕ := {3,5,7,11}

set_option maxHeartbeats 200000000 in
/-- The finite remainder of the square-multiplier barrier. -/
theorem tiny_square_finite_check :
    ∀ r ∈ tinySquarePrimes, ∀ a ∈ Finset.Icc 1 8,
      Nat.totient (a*r^2) ≠ Nat.totient (a*r^2 - 1) ∧
      Nat.totient (a*r^2) ≠ Nat.totient (a*r^2 + 1) := by
  decide

/-- No square-dividing input lies below the sharp prime barrier. -/
theorem square_input_below_barrier {r a y : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (ha1 : 1 ≤ a)
    (hsize : a*r^2 < (2*r+1)*(2*r+5))
    (hstep : y=a*r^2+1 ∨ y+1=a*r^2)
    (hphi : Nat.totient (a*r^2) = Nat.totient y) : False := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  by_cases hrlarge : 13 ≤ r
  · have ha4 : a ≤ 4 := by
      by_contra hh
      have ha5 : 5 ≤ a := by omega
      have hm := Nat.mul_le_mul_right (r^2) ha5
      nlinarith
    exact large_prime_small_square_multiplier hr hr2 hrlarge ha1 ha4 hstep hphi
  · have ha8 : a ≤ 8 := by
      by_contra hh
      have ha9 : 9 ≤ a := by omega
      have hm := Nat.mul_le_mul_right (r^2) ha9
      nlinarith
    have hmem : r ∈ tinySquarePrimes := by
      have hrhi : r ≤ 12 := by omega
      interval_cases r <;> norm_num [tinySquarePrimes] at *
    have hamem : a ∈ Finset.Icc 1 8 := Finset.mem_Icc.mpr ⟨ha1, ha8⟩
    have hh := tiny_square_finite_check r hmem a hamem
    rcases hstep with hplus | hminus
    · apply hh.2
      simpa [hplus] using hphi
    · have hy : y=a*r^2-1 := by omega
      apply hh.1
      simpa [hy] using hphi

/-- If a square of r divides one of two adjacent equal-totient inputs, the
    larger input is not below the sharp barrier. -/
theorem sharp_square_totient_prime_bound {n r : ℕ}
    (hn : 3 < n) (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (hsq : r^2 ∣ n*(n+1)) : (2*r+1)*(2*r+5) ≤ n+1 := by
  by_contra hh
  have hN : n+1 < (2*r+1)*(2*r+5) := by omega
  have hrdiv : r ∣ r^2 := by simp
  have hrprod : r ∣ n*(n+1) := hrdiv.trans hsq
  have hcp0 : n.Coprime (n+1) := by simp
  rcases hr.dvd_mul.mp hrprod with hrn | hrN
  · have hc : r.Coprime (n+1) := hcp0.of_dvd_left hrn
    have hd : r^2 ∣ n := (hc.pow_left 2).dvd_of_dvd_mul_right hsq
    obtain ⟨a, ha⟩ := hd
    have hnx : n=a*r^2 := by simpa [Nat.mul_comm] using ha
    have ha1 : 1 ≤ a := by
      by_contra hz
      have h0 : a=0 := by omega
      simp [h0] at hnx
      omega
    have hsize : a*r^2 < (2*r+1)*(2*r+5) := by omega
    have hstep : n+1=a*r^2+1 ∨ (n+1)+1=a*r^2 := Or.inl (by omega)
    have hphi' : Nat.totient (a*r^2) = Nat.totient (n+1) := by rw [← hnx]; exact hphi
    exact square_input_below_barrier hr hr2 ha1 hsize hstep hphi'
  · have hc : r.Coprime n := hcp0.symm.of_dvd_left hrN
    have hd : r^2 ∣ n+1 := (hc.pow_left 2).dvd_of_dvd_mul_left hsq
    obtain ⟨a, ha⟩ := hd
    have hnx : n+1=a*r^2 := by simpa [Nat.mul_comm] using ha
    have ha1 : 1 ≤ a := by
      by_contra hz
      have h0 : a=0 := by omega
      simp [h0] at hnx
    have hsize : a*r^2 < (2*r+1)*(2*r+5) := by omega
    have hstep : n=a*r^2+1 ∨ n+1=a*r^2 := Or.inr hnx
    have hphi' : Nat.totient (a*r^2) = Nat.totient n := by rw [← hnx]; exact hphi.symm
    exact square_input_below_barrier hr hr2 ha1 hsize hstep hphi'

/-- A sharp global bound on every odd prime dividing the common totient,
    with no support or height hypothesis. -/
theorem sharp_global_totient_prime_bound {n r : ℕ}
    (hn : 3 < n) (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (ht : r ∣ Nat.totient n) :
    (2*r+1)*(2*r+5) ≤ n+1 := by
  by_cases hsq : r^2 ∣ n*(n+1)
  · exact sharp_square_totient_prime_bound hn hr hr2 hphi hsq
  · exact sharp_nonsquare_totient_prime_bound hn hr hr2 hphi ht hsq

/-- Equivalent form of the global bound, convenient for estimating r. -/
theorem sharp_global_totient_prime_root_form {n r : ℕ}
    (hn : 3 < n) (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (ht : r ∣ Nat.totient n) : (2*r+3)^2 ≤ n+5 := by
  have hh := sharp_global_totient_prime_bound hn hr hr2 hphi ht
  nlinarith

set_option maxHeartbeats 200000000 in
/-- The sharp global inequality is attained by n=164 and r=5. -/
theorem sharp_global_totient_prime_example :
    Nat.totient 164 = 80 ∧ Nat.totient 165 = 80 ∧ Nat.Prime 5 ∧
    5 ∣ Nat.totient 164 ∧ (2*5+1)*(2*5+5)=165 := by
  decide

/-- The assumption n>3 follows automatically from the other hypotheses for
    an odd common-totient prime. -/
theorem sharp_global_totient_prime_bound_all {n r : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (ht : r ∣ Nat.totient n) :
    (2*r+1)*(2*r+5) ≤ n+1 := by
  have hn : 3 < n := by
    by_contra hh
    have hnsmall : n ≤ 3 := by omega
    interval_cases n
    · norm_num at hphi
    · have hdiv : r ∣ 1 := by simpa using ht
      exact hr.not_dvd_one hdiv
    · have hthree : Nat.totient 3 = 2 := by decide
      norm_num [hthree] at hphi
    · have hthree : Nat.totient 3 = 2 := by decide
      have hdiv : r ∣ 2 := by simpa [hthree] using ht
      rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with he | he
      · have := hr.two_le
        omega
      · exact hr2 he
  exact sharp_global_totient_prime_bound hn hr hr2 hphi ht

#print axioms Research1003Prime.pred_of_dvd_totient_not_square
#print axioms Research1003Prime.odd_prime_predecessor_multiple
#print axioms Research1003Prime.small_cofactor_contradiction
#print axioms Research1003Prime.nonsquare_common_totient_prime_bound
#print axioms Research1003Prime.consecutive_cofactor_contradiction
#print axioms Research1003Prime.close_cofactor_cases
#print axioms Research1003Prime.backward_cofactor_contradiction
#print axioms Research1003Prime.forward_cofactor_contradiction
#print axioms Research1003Prime.sharp_nonsquare_totient_prime_bound
#print axioms Research1003Prime.square_four_lehmer_barrier
#print axioms Research1003Prime.large_prime_small_square_multiplier
#print axioms Research1003Prime.tiny_square_finite_check
#print axioms Research1003Prime.square_input_below_barrier
#print axioms Research1003Prime.sharp_square_totient_prime_bound
#print axioms Research1003Prime.sharp_global_totient_prime_bound
#print axioms Research1003Prime.sharp_global_totient_prime_bound_all
#print axioms Research1003Prime.sharp_global_totient_prime_root_form
#print axioms Research1003Prime.sharp_global_totient_prime_example
end Research1003Prime
