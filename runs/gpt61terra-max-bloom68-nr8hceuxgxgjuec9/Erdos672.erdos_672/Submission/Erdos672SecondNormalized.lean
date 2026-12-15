import Submission.Erdos672FactorialGap
import Mathlib.Tactic

/-!
# Second-anchor obstruction without a valuation-class hypothesis

If the second term dominates all nonzero index-gap valuations, each
normalized off-center term is a perfect power whenever the full product is.
The two normalized terms at offsets -1 and 2 cannot both be squares modulo
3.  The odd-power reduction is also formalized, with the no-three-powers
input kept as an explicit hypothesis (not an axiom).
-/

open scoped BigOperators
namespace Erdos672SecondNormalized

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The gap hypothesis forces every prime up to the length to divide the
second term. -/
theorem prime_dvd_second_of_gap {n d k p : ℕ} (hk : 4 ≤ k)
    (hgap : k-1 ≤ p^(padicValNat p (n+1*d))) :
    p ∣ n+1*d := by
  have he : 0 < padicValNat p (n+1*d) := by
    by_contra! hh
    have h0 : padicValNat p (n+1*d) = 0 := by omega
    rw [h0] at hgap
    norm_num at hgap
    omega
  exact dvd_of_one_le_padicValNat he

/-- Each off-center term divided by its index distance is itself an `l`th
power if the whole primitive progression has an `l`th-power product. -/
theorem normalized_term_is_power {n d k l z i m : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hgap : ∀ p, p.Prime → p ≤ k → k-1 ≤ p^(padicValNat p (n+1*d)))
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = z^l)
    (hi : i < k) (hij : i ≠ 1) (hm : 0 < m)
    (hfactor : n+i*d = Nat.dist i 1*m) : ∃ r : ℕ, m = r^l := by
  apply Erdos672FactorialSecond.exists_power_of_prime_valuations hm.ne'
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have hdist : 0 < Nat.dist i 1 := Nat.dist_pos_of_ne hij
  by_cases hpk : p ≤ k
  · have hrow := Erdos672FactorialGap.second_row_of_pow_bound hn hd hcop hk hp hi hij
      (hgap p hp hpk)
    rw [hfactor, padicValNat.mul hdist.ne' hm.ne'] at hrow
    have hv : padicValNat p m = 0 := by omega
    rw [hv]
    exact dvd_zero l
  · have hdistlt : Nat.dist i 1 < p := by
      unfold Nat.dist
      omega
    have hvdist : padicValNat p (Nat.dist i 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hdist hdistlt)
    have h := Erdos672PrimeRows.large_prime_exponent_dvd_of_power
      hn (by omega : 0 < k) hcop hp (by omega : k ≤ p) hprod hi
    rw [hfactor, padicValNat.mul hdist.ne' hm.ne', hvdist, Nat.zero_add] at h
    exact h

/-- Opposite nonzero residue classes modulo 3 cannot both be squares. -/
theorem no_opposite_nonzero_squares_mod_three (a b : ZMod 3)
    (ha : a^2 ≠ 0) (h : (2 : ZMod 3)*b^2 = a^2) : False := by
  have hall : ∀ a b : ZMod 3, a^2 ≠ 0 → (2 : ZMod 3)*b^2 = a^2 → False := by
    decide
  exact hall a b ha h

/-- The exact-gap second-anchor family has no square product, regardless of
its prime-valuation congruence class. -/
theorem second_gap_not_square {n d k z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hgap : ∀ p, p.Prime → p ≤ k → k-1 ≤ p^(padicValNat p (n+1*d))) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^2 := by
  intro hprod
  have hfac0 : n+0*d = Nat.dist 0 1*n := by norm_num [Nat.dist]
  obtain ⟨a, ha⟩ := normalized_term_is_power hn hd hcop hk hgap hprod
    (i:=0) (m:=n) (by omega) (by omega) hn hfac0
  have h2 : 2 ∣ n+1*d := prime_dvd_second_of_gap hk (hgap 2 (by norm_num) (by omega))
  obtain ⟨B, hB⟩ := h2
  let m := B+d
  have hm : 0 < m := by dsimp [m]; omega
  have hfac3 : n+3*d = Nat.dist 3 1*m := by
    norm_num [Nat.dist]
    dsimp [m]
    omega
  obtain ⟨b, hb⟩ := normalized_term_is_power hn hd hcop hk hgap hprod
    (i:=3) (m:=m) (by omega) (by omega) hm hfac3
  have hrow3 := Erdos672FactorialGap.second_row_of_pow_bound hn hd hcop hk
    (p:=3) (i:=0) (by norm_num) (by omega) (by omega)
    (hgap 3 (by norm_num) (by omega))
  have hvn : padicValNat 3 n = 0 := by simpa [Nat.dist] using hrow3
  have hn3 : ¬3 ∣ n := by
    intro hdiv
    let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hv := one_le_padicValNat_of_dvd hn.ne' hdiv
    omega
  have hnonzero : ((a : ZMod 3)^2) ≠ 0 := by
    intro hzero
    have hnzero : (n : ZMod 3) = 0 := by simpa [ha] using hzero
    exact hn3 ((ZMod.natCast_eq_zero_iff n 3).mp hnzero)
  have hfac : n+3*d = 2*m := by simpa [Nat.dist] using hfac3
  have hmod : (2 : ZMod 3)*(b : ZMod 3)^2 = (a : ZMod 3)^2 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod 3)) hfac
    push_cast at hh
    have hthree : (3 : ZMod 3) = 0 := by decide
    rw [hthree, zero_mul, add_zero] at hh
    simpa [ha, hb] using hh.symm
  exact no_opposite_nonzero_squares_mod_three (a : ZMod 3) (b : ZMod 3) hnonzero hmod

/-- Therefore no product in the exact-gap family is a nontrivial even power. -/
theorem second_gap_not_even_power {n d k l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hgap : ∀ p, p.Prime → p ≤ k → k-1 ≤ p^(padicValNat p (n+1*d)))
    (heven : 2 ∣ l) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  obtain ⟨r, hr⟩ := heven
  apply second_gap_not_square hn hd hcop hk hgap (z:=z^r)
  have hpows : z^l = (z^r)^2 := by rw [hr, Nat.mul_comm 2 r, pow_mul]
  exact hprod.trans hpows

/-- Conditional three-powers reduction: no nonconstant positive AP of
`l`th powers implies no `l`th-power product in this family for `k ≥ 8`.
The number-theoretic input is an explicit hypothesis, not an axiom. -/
theorem second_gap_no_power_of_no_three {n d k l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 8 ≤ k)
    (hgap : ∀ p, p.Prime → p ≤ k → k-1 ≤ p^(padicValNat p (n+1*d)))
    (hno : ∀ a b c : ℕ, 0 < a^l → a^l < b^l → a^l+c^l = 2*b^l → False) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  have hk4 : 4 ≤ k := by omega
  have h2 : 2 ∣ n+1*d := prime_dvd_second_of_gap hk4 (hgap 2 (by norm_num) (by omega))
  have h3 : 3 ∣ n+1*d := prime_dvd_second_of_gap hk4 (hgap 3 (by norm_num) (by omega))
  have h6 : 6 ∣ n+1*d := by
    have hh := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2 h3
    norm_num at hh ⊢
    exact hh
  obtain ⟨B, hB⟩ := h6
  have hBpos : 0 < B := by omega
  have hm2 : 0 < 3*B+d := by omega
  have hm3 : 0 < 2*B+d := by omega
  have hm6 : 0 < B+d := by omega
  have hf2 : n+3*d = Nat.dist 3 1*(3*B+d) := by norm_num [Nat.dist]; omega
  have hf3 : n+4*d = Nat.dist 4 1*(2*B+d) := by norm_num [Nat.dist]; omega
  have hf6 : n+7*d = Nat.dist 7 1*(B+d) := by norm_num [Nat.dist]; omega
  obtain ⟨a, ha⟩ := normalized_term_is_power hn hd hcop hk4 hgap hprod
    (i:=7) (m:=B+d) (by omega) (by omega) hm6 hf6
  obtain ⟨b, hb⟩ := normalized_term_is_power hn hd hcop hk4 hgap hprod
    (i:=4) (m:=2*B+d) (by omega) (by omega) hm3 hf3
  obtain ⟨c, hc⟩ := normalized_term_is_power hn hd hcop hk4 hgap hprod
    (i:=3) (m:=3*B+d) (by omega) (by omega) hm2 hf2
  apply hno a b c
  · rw [← ha]; omega
  · rw [← ha, ← hb]; omega
  · rw [← ha, ← hb, ← hc]; omega

/-- At a prime dividing a high anchor, a normalized term at distance 1 or 2
is a unit, provided the anchor is divisible by 4. -/
theorem short_normalized_valuation_zero {n d p i j m : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : p.Prime) (hpA : p ∣ n+j*d) (hfour : 4 ∣ n+j*d)
    (hij : i ≠ j) (hs : Nat.dist i j = 1 ∨ Nat.dist i j = 2)
    (hm : 0 < m) (hfactor : n+i*d = Nat.dist i j*m) :
    padicValNat p m = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hA : n+j*d ≠ 0 := by omega
  have hvpos : 1 ≤ padicValNat p (n+j*d) := one_le_padicValNat_of_dvd hA hpA
  have hpnd : ¬p ∣ d := Erdos672AnchorCut.prime_not_step_of_term hcop hp hpA
  have hvlt : padicValNat p (Nat.dist i j) < padicValNat p (n+j*d) := by
    rcases hs with hs1 | hs2
    · rw [hs1, padicValNat_one_right]
      exact hvpos
    · rw [hs2]
      by_cases hp2 : p = 2
      · subst p
        have hpow : (2 : ℕ)^2 ∣ n+j*d := by simpa using hfour
        have hv2 : 2 ≤ padicValNat 2 (n+j*d) := (padicValNat_dvd_iff_le hA).mp hpow
        have hself : padicValNat 2 2 = 1 := by simp
        rw [hself]
        omega
      · have hgt : 2 < p := by have := hp.two_le; omega
        have hnot : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) hgt
        rw [padicValNat.eq_zero_of_not_dvd hnot]
        exact hvpos
  have hrow := Erdos672FactorialSecond.off_center_of_distance_lt hn hd hp hpnd hij hvlt
  have hdist : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
  rw [hfactor, padicValNat.mul hdist.ne' hm.ne'] at hrow
  omega

/-- Under a radical anchor, normalized terms at distance 1 or 2 must be
powers whenever the full product is a power. -/
theorem short_normalized_is_power {n d k l z i j m : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (hfour : 4 ∣ n+j*d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = z^l)
    (hi : i < k) (hj : j < k) (hij : i ≠ j)
    (hs : Nat.dist i j = 1 ∨ Nat.dist i j = 2)
    (hm : 0 < m) (hfactor : n+i*d = Nat.dist i j*m) : ∃ r : ℕ, m = r^l := by
  apply Erdos672FactorialSecond.exists_power_of_prime_valuations hm.ne'
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have hdist : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
  by_cases hpk : p < k
  · have hv := short_normalized_valuation_zero hn hd hcop hp (hprime p hp hpk)
      hfour hij hs hm hfactor
    rw [hv]
    exact dvd_zero l
  · have hdistlt : Nat.dist i j < p := by unfold Nat.dist; omega
    have hvdist : padicValNat p (Nat.dist i j) = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hdist hdistlt)
    have h := Erdos672PrimeRows.large_prime_exponent_dvd_of_power
      hn hk hcop hp (by omega : k ≤ p) hprod hi
    rw [hfactor, padicValNat.mul hdist.ne' hm.ne', hvdist, Nat.zero_add] at h
    exact h

/-- A second anchor divisible by all primes below the length and by 4 cannot
have a square product.  No valuation-class or full gap condition is needed. -/
theorem second_radical_not_square {n d k z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+1*d)
    (hfour : 4 ∣ n+1*d) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^2 := by
  intro hprod
  have hfac0 : n+0*d = Nat.dist 0 1*n := by norm_num [Nat.dist]
  obtain ⟨a, ha⟩ := short_normalized_is_power hn hd hcop (by omega) hprime hfour hprod
    (i:=0) (j:=1) (m:=n) (by omega) (by omega) (by omega)
    (Or.inl (by norm_num [Nat.dist])) hn hfac0
  have h2 : 2 ∣ n+1*d := dvd_trans (by norm_num : 2 ∣ 4) hfour
  obtain ⟨B, hB⟩ := h2
  let m := B+d
  have hm : 0 < m := by dsimp [m]; omega
  have hfac3 : n+3*d = Nat.dist 3 1*m := by
    norm_num [Nat.dist]
    dsimp [m]
    omega
  obtain ⟨b, hb⟩ := short_normalized_is_power hn hd hcop (by omega) hprime hfour hprod
    (i:=3) (j:=1) (m:=m) (by omega) (by omega) (by omega)
    (Or.inr (by norm_num [Nat.dist])) hm hfac3
  have hvn : padicValNat 3 n = 0 := short_normalized_valuation_zero hn hd hcop
    (p:=3) (i:=0) (j:=1) (m:=n) (by norm_num) (hprime 3 (by norm_num) (by omega))
    hfour (by omega) (Or.inl (by norm_num [Nat.dist])) hn hfac0
  have hn3 : ¬3 ∣ n := by
    intro hdiv
    let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hv := one_le_padicValNat_of_dvd hn.ne' hdiv
    omega
  have hnonzero : ((a : ZMod 3)^2) ≠ 0 := by
    intro hzero
    have hnzero : (n : ZMod 3) = 0 := by simpa [ha] using hzero
    exact hn3 ((ZMod.natCast_eq_zero_iff n 3).mp hnzero)
  have hfac : n+3*d = 2*m := by simpa [Nat.dist] using hfac3
  have hmod : (2 : ZMod 3)*(b : ZMod 3)^2 = (a : ZMod 3)^2 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod 3)) hfac
    push_cast at hh
    have hthree : (3 : ZMod 3) = 0 := by decide
    rw [hthree, zero_mul, add_zero] at hh
    simpa [ha, hb] using hh.symm
  exact no_opposite_nonzero_squares_mod_three (a : ZMod 3) (b : ZMod 3) hnonzero hmod

theorem second_radical_not_even_power {n d k l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+1*d)
    (hfour : 4 ∣ n+1*d) (heven : 2 ∣ l) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  obtain ⟨r, hr⟩ := heven
  apply second_radical_not_square hn hd hcop hk hprime hfour (z:=z^r)
  have hpows : z^l = (z^r)^2 := by rw [hr, Nat.mul_comm 2 r, pow_mul]
  exact hprod.trans hpows

/-- If the distance between two natural numbers is the modulus, their
casts to that modulus agree. -/
theorem cast_eq_of_dist (i j s : ℕ) (h : Nat.dist i j = s) :
    (i : ZMod s) = (j : ZMod s) := by
  rcases le_total i j with hij | hji
  · have hj : j = i+s := by unfold Nat.dist at h; omega
    rw [hj, Nat.cast_add, ZMod.natCast_self, add_zero]
  · have hi : i = j+s := by unfold Nat.dist at h; omega
    rw [hi, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- A term at distance two from an even anchor is even. -/
theorem two_dvd_term_of_distance_two {n d i j : ℕ}
    (hanchor : 2 ∣ n+j*d) (hdist : Nat.dist i j = 2) : 2 ∣ n+i*d := by
  have hcast : (i : ZMod 2) = (j : ZMod 2) := cast_eq_of_dist i j 2 hdist
  have hzero : ((n+j*d : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff (n+j*d) 2).mpr hanchor
  apply (ZMod.natCast_eq_zero_iff (n+i*d) 2).mp
  simp only [Nat.cast_add, Nat.cast_mul] at hzero ⊢
  rw [hcast]
  exact hzero

/-- A pair of indices at opposite distances 1 and 2 gives two nonzero
opposite square classes modulo 3. -/
theorem short_opposed_pair_not_square {n d k j i₁ i₂ z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (hfour : 4 ∣ n+j*d)
    (hj : j < k) (hi₁ : i₁ < k) (hi₂ : i₂ < k)
    (h₁ : Nat.dist i₁ j = 1) (h₂ : Nat.dist i₂ j = 2)
    (h₁₂ : Nat.dist i₁ i₂ = 3) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^2 := by
  intro hprod
  have hne₁ : i₁ ≠ j := by unfold Nat.dist at h₁; omega
  have hne₂ : i₂ ≠ j := by unfold Nat.dist at h₂; omega
  let m₁ := n+i₁*d
  have hm₁ : 0 < m₁ := by dsimp [m₁]; omega
  have hf₁ : n+i₁*d = Nat.dist i₁ j*m₁ := by rw [h₁]; simp [m₁]
  have htwoA : 2 ∣ n+j*d := dvd_trans (by norm_num : 2 ∣ 4) hfour
  have htwo : 2 ∣ n+i₂*d := two_dvd_term_of_distance_two htwoA h₂
  let m₂ := (n+i₂*d)/2
  have htwom₂ : n+i₂*d = 2*m₂ := by
    dsimp [m₂]
    exact (Nat.mul_div_cancel' htwo).symm
  have hm₂ : 0 < m₂ := by omega
  have hf₂ : n+i₂*d = Nat.dist i₂ j*m₂ := by rw [h₂]; exact htwom₂
  obtain ⟨a, ha⟩ := short_normalized_is_power hn hd hcop (by omega) hprime hfour hprod
    hi₁ hj hne₁ (Or.inl h₁) hm₁ hf₁
  obtain ⟨b, hb⟩ := short_normalized_is_power hn hd hcop (by omega) hprime hfour hprod
    hi₂ hj hne₂ (Or.inr h₂) hm₂ hf₂
  have hv₃ : padicValNat 3 m₁ = 0 := short_normalized_valuation_zero hn hd hcop
    (p:=3) (by norm_num) (hprime 3 (by norm_num) (by omega))
    hfour hne₁ (Or.inl h₁) hm₁ hf₁
  have hm₁3 : ¬3 ∣ m₁ := by
    intro hdiv
    let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hv := one_le_padicValNat_of_dvd hm₁.ne' hdiv
    omega
  have hnonzero : ((a : ZMod 3)^2) ≠ 0 := by
    intro hzero
    have hmzero : (m₁ : ZMod 3) = 0 := by simpa [ha] using hzero
    exact hm₁3 ((ZMod.natCast_eq_zero_iff m₁ 3).mp hmzero)
  have hidx : (i₁ : ZMod 3) = (i₂ : ZMod 3) := cast_eq_of_dist i₁ i₂ 3 h₁₂
  have hterms : ((n+i₁*d : ℕ) : ZMod 3) = ((n+i₂*d : ℕ) : ZMod 3) := by
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [hidx]
  have hmod : (2 : ZMod 3)*(b : ZMod 3)^2 = (a : ZMod 3)^2 := by
    have hh : (m₁ : ZMod 3) = ((2*m₂ : ℕ) : ZMod 3) := by
      dsimp [m₁]
      rw [hterms, htwom₂]
    push_cast at hh
    simpa [ha, hb] using hh.symm
  exact no_opposite_nonzero_squares_mod_three (a : ZMod 3) (b : ZMod 3) hnonzero hmod

/-- Every interior anchor divisible by 4 and all primes below the length
excludes a square product. -/
theorem interior_radical_not_square {n d k j z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hjpos : 0 < j) (hjend : j+1 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (hfour : 4 ∣ n+j*d) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^2 := by
  by_cases hright : j+2 < k
  · apply short_opposed_pair_not_square hn hd hcop hk hprime hfour
      (i₁:=j-1) (i₂:=j+2) (by omega) (by omega) (by omega)
    · unfold Nat.dist; omega
    · unfold Nat.dist; omega
    · unfold Nat.dist; omega
  · apply short_opposed_pair_not_square hn hd hcop hk hprime hfour
      (i₁:=j+1) (i₂:=j-2) (by omega) (by omega) (by omega)
    · unfold Nat.dist; omega
    · unfold Nat.dist; omega
    · unfold Nat.dist; omega

theorem interior_radical_not_even_power {n d k j l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hjpos : 0 < j) (hjend : j+1 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (hfour : 4 ∣ n+j*d) (heven : 2 ∣ l) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  obtain ⟨r, hr⟩ := heven
  apply interior_radical_not_square hn hd hcop hk hjpos hjend hprime hfour (z:=z^r)
  have hpows : z^l = (z^r)^2 := by rw [hr, Nat.mul_comm 2 r, pow_mul]
  exact hprod.trans hpows

#print axioms cast_eq_of_dist
#print axioms two_dvd_term_of_distance_two
#print axioms short_opposed_pair_not_square
#print axioms interior_radical_not_square
#print axioms interior_radical_not_even_power
#print axioms short_normalized_valuation_zero
#print axioms short_normalized_is_power
#print axioms second_radical_not_square
#print axioms second_radical_not_even_power
#print axioms prime_dvd_second_of_gap
#print axioms normalized_term_is_power
#print axioms no_opposite_nonzero_squares_mod_three
#print axioms second_gap_not_square
#print axioms second_gap_not_even_power
#print axioms second_gap_no_power_of_no_three

end Erdos672SecondNormalized
