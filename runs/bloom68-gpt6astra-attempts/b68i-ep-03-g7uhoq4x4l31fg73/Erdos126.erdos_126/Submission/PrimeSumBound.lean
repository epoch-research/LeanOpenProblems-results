import FormalConjecturesUtil

/-!
# A prime-support bound for a finite set of natural numbers

This is an auxiliary bound for Erdős problem 126, not a proof of that problem.
-/

namespace PrimeSumBound

/-- A two-coloring at each prime, using the prime-free part of a positive integer.
At `2` the two colors are the odd residue classes modulo `4`; at an odd prime
we distinguish the lower and upper halves of the nonzero residue classes. -/
def color (p a : ℕ) : Bool :=
  if p = 2 then decide (a.divMaxPow 2 % 4 = 1)
  else decide (2 * (a.divMaxPow p % p) < p)

lemma residues_add_eq {p x y : ℕ} (hp : 0 < p)
    (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) (hxy : p ∣ x + y) :
    x % p + y % p = p := by
  have hx0 : x % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hx
  have hy0 : y % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hy
  have hxlt := Nat.mod_lt x hp
  have hylt := Nat.mod_lt y hp
  have hmod : (x % p + y % p) % p = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hxy
  have hle : p ≤ x % p + y % p :=
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
  have hlt : x % p + y % p - p < p := by omega
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt] at hmod
  omega

lemma odd_units_not_dvd {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : color p a = color p b) :
    ¬ p ∣ a.divMaxPow p + b.divMaxPow p := by
  have hua := Nat.not_dvd_divMaxPow hp.one_lt ha
  have hub := Nat.not_dvd_divMaxPow hp.one_lt hb
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hc' : (2 * (a.divMaxPow p % p) < p ↔ 2 * (b.divMaxPow p % p) < p) := by
    simpa only [color, if_neg hp2, decide_eq_decide] using hc
  intro hdvd
  have hsum := residues_add_eq hp.pos hua hub hdvd
  omega

lemma two_units_not_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : color 2 a = color 2 b) :
    ¬ 4 ∣ a.divMaxPow 2 + b.divMaxPow 2 := by
  have hua := Nat.not_dvd_divMaxPow (p := 2) (by omega) ha
  have hub := Nat.not_dvd_divMaxPow (p := 2) (by omega) hb
  have hc' : (a.divMaxPow 2 % 4 = 1 ↔ b.divMaxPow 2 % 4 = 1) := by
    simpa [color] using hc
  simp only [Nat.dvd_iff_mod_eq_zero] at hua hub ⊢
  omega

lemma valuation_add_le_of_lt {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : padicValNat p a < padicValNat p b) :
    padicValNat p (a + b) ≤ padicValNat p a := by
  have hab : a + b ≠ 0 := by omega
  by_contra h
  have hs : p ^ (padicValNat p a + 1) ∣ a + b :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hab).mpr (by omega)
  have hpb : p ^ (padicValNat p a + 1) ∣ b :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hb).mpr (by omega)
  have hpa := (Nat.dvd_add_iff_left hpb).mpr hs
  have := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one ha).mp hpa
  omega

lemma valuation_add_lt_of_eq {p a b k : ℕ} (hp : p.Prime)
    (ha : a ≠ 0)
    (hv : padicValNat p a = padicValNat p b)
    (hu : ¬ p ^ k ∣ a.divMaxPow p + b.divMaxPow p) :
    padicValNat p (a + b) < padicValNat p a + k := by
  have hab : a + b ≠ 0 := by omega
  have heq : a + b = p ^ padicValNat p a * (a.divMaxPow p + b.divMaxPow p) := by
    rw [Nat.mul_add, Nat.pow_padicValNat_mul_divMaxPow, hv,
      Nat.pow_padicValNat_mul_divMaxPow]
  by_contra h
  have hs : p ^ (padicValNat p a + k) ∣ a + b :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hab).mpr (by omega)
  rw [heq, Nat.pow_add, Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)] at hs
  exact hu hs

lemma valuation_add_le_of_color_eq {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : color p a = color p b) :
    padicValNat p (a + b) ≤
      min (padicValNat p a) (padicValNat p b) + if p = 2 then 1 else 0 := by
  rcases lt_trichotomy (padicValNat p a) (padicValNat p b) with hv | hv | hv
  · have h := valuation_add_le_of_lt hp ha hb hv
    rw [min_eq_left (Nat.le_of_lt hv)]
    omega
  · by_cases hp2 : p = 2
    · subst p
      have hu : ¬ 2 ^ 2 ∣ a.divMaxPow 2 + b.divMaxPow 2 := by
        simpa using two_units_not_dvd ha hb hc
      have h := valuation_add_lt_of_eq hp ha hv hu
      simp only [hv, min_self, ↓reduceIte]
      omega
    · have hu : ¬ p ^ 1 ∣ a.divMaxPow p + b.divMaxPow p := by
        simpa only [pow_one] using odd_units_not_dvd hp hp2 ha hb hc
      have h := valuation_add_lt_of_eq hp ha hv hu
      simp only [hv, min_self, if_neg hp2, Nat.add_zero]
      omega
  · have h := valuation_add_le_of_lt hp hb ha hv
    rw [Nat.add_comm b a] at h
    rw [min_eq_right (Nat.le_of_lt hv)]
    omega

/-- If all colors belonging to the prime support of `a + b` agree, then
`a + b` divides twice the gcd. -/
lemma add_dvd_two_mul_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ∀ p ∈ (a + b).primeFactors, color p a = color p b) :
    a + b ∣ 2 * a.gcd b := by
  have hab : a + b ≠ 0 := by omega
  have hg : a.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
  apply (Nat.factorization_prime_le_iff_dvd hab (mul_ne_zero (by omega) hg)).mp
  intro p hp
  by_cases hd : p ∣ a + b
  · have hmem : p ∈ (a + b).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hab⟩
    have hval := valuation_add_le_of_color_eq hp ha hb (hc p hmem)
    have htwo : (2 : ℕ).factorization p = if p = 2 then 1 else 0 := by
      simp only [Nat.prime_two.factorization, Finsupp.single_apply, eq_comm]
    rw [Nat.factorization_mul (by omega) hg, Nat.factorization_gcd ha hb,
      Finsupp.add_apply, Finsupp.inf_apply, htwo,
      Nat.factorization_def (a + b) hp, Nat.factorization_def a hp,
      Nat.factorization_def b hp]
    simpa only [Nat.add_comm] using hval
  · rw [(Nat.factorization_eq_zero_iff (a + b) p).mpr (Or.inr (Or.inl hd))]
    exact Nat.zero_le _

/-- The prime-unit colors separate positive natural numbers whenever all
prime factors of their sum are included among the coordinates. -/
lemma eq_of_color_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ p ∈ (a + b).primeFactors, color p a = color p b) : a = b := by
  have hdvd := add_dvd_two_mul_gcd ha.ne' hb.ne' hc
  have hg : 0 < 2 * a.gcd b := Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left b ha)
  have hle := Nat.le_of_dvd hg hdvd
  have hga := Nat.gcd_le_left b ha
  have hgb := Nat.gcd_le_right a hb
  omega

/-- The product of all sums belonging to ordered pairs of distinct elements. -/
def pairSumProduct (A : Finset ℕ) : ℕ := ∏ ab ∈ A.offDiag, (ab.1 + ab.2)

lemma pairSumProduct_pos (A : Finset ℕ) : 0 < pairSumProduct A := by
  apply Finset.prod_pos
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  change 0 < ab.1 + ab.2
  omega

lemma primeFactors_add_subset {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a + b).primeFactors ⊆ (pairSumProduct A).primeFactors := by
  apply Nat.primeFactors_mono _ (pairSumProduct_pos A).ne'
  exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
    (a := (a, b)) (s := A.offDiag) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

/-- Auxiliary for Erdős problem 126: the positive elements inject into the
Boolean vectors indexed by the prime factors of the product of pair sums.
The possible element `0` accounts for the final `+ 1`. -/
theorem card_le_two_pow_primeFactors_card_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ ((∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card) + 1 := by
  classical
  let f : (A.erase 0) → ((pairSumProduct A).primeFactors → Bool) :=
    fun a p => color p.val a.val
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have ha := Finset.mem_erase.mp a.property
    have hb := Finset.mem_erase.mp b.property
    apply hne
    apply eq_of_color_eq (Nat.pos_of_ne_zero ha.1) (Nat.pos_of_ne_zero hb.1)
    intro p hp
    exact congrFun hab ⟨p, primeFactors_add_subset ha.2 hb.2 hne hp⟩
  have hcard : (A.erase 0).card ≤ 2 ^ (pairSumProduct A).primeFactors.card := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using
      Fintype.card_le_of_injective f hf
  change A.card ≤ 2 ^ (pairSumProduct A).primeFactors.card + 1
  by_cases hzero : 0 ∈ A
  · rw [← Finset.card_erase_add_one hzero]
    exact Nat.add_le_add_right hcard 1
  · rw [Finset.erase_eq_of_notMem hzero] at hcard
    omega

#print axioms card_le_two_pow_primeFactors_card_add_one

end PrimeSumBound
