import Mathlib

/-!
# An elementary baseline for the pair-sum prime support (Erdős problem 126)

This file is independent of `Submission/Spec.lean` and imports only Mathlib.
It proves a binary-coloring bound for positive finite sets of naturals, and
an analogous bound with one extra element for arbitrary finite sets.
It does not prove or disprove the asymptotic conjecture in that specification.
-/

namespace Bounds126

/-- The lower-half indicator of a residue class. -/
def residueColor (m u : ℕ) : Bool := decide (2 * (u % m) < m)

/-- Opposite residue classes have different colors unless they are fixed by negation. -/
lemma residueColor_ne {m u v : ℕ} (hm : 0 < m)
    (hadd : m ∣ u + v) (hdbl : ¬ m ∣ 2 * u) :
    residueColor m u ≠ residueColor m v := by
  have hu := Nat.mod_lt u hm
  have hv := Nat.mod_lt v hm
  have hsum : (u % m + v % m) % m = 0 := by
    simpa only [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod] using hadd
  have hdouble : (2 * (u % m)) % m ≠ 0 := by
    simpa only [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.mod_mod] using hdbl
  have hu0 : u % m ≠ 0 := by
    intro h
    simp [h] at hdouble
  have hsum' : u % m + v % m = m := by
    by_cases hlt : u % m + v % m < m
    · rw [Nat.mod_eq_of_lt hlt] at hsum
      omega
    · have hlt' : u % m + v % m - m < m := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt'] at hsum
      omega
  have hmid : 2 * (u % m) ≠ m := by
    intro h
    simp [h] at hdouble
  intro heq
  have hequiv : (2 * (u % m) < m) ↔ (2 * (v % m) < m) := by
    simpa only [residueColor, decide_eq_decide] using heq
  omega

/-- A prime coordinate: use nonzero residues modulo an odd prime, and odd residues
modulo four at the prime two. -/
def primeColor (p a : ℕ) : Bool :=
  residueColor (if p = 2 then 4 else p) (ordCompl[p] a)

lemma primeColor_ne_of_dvd_ordCompl_add {p a b : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hadd : (if p = 2 then 4 else p) ∣ ordCompl[p] a + ordCompl[p] b) :
    primeColor p a ≠ primeColor p b := by
  unfold primeColor
  by_cases hp2 : p = 2
  · simp only [hp2] at hadd ⊢
    refine residueColor_ne (by decide) hadd ?_
    intro h
    exact Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)
  · simp only [if_neg hp2] at hadd ⊢
    refine residueColor_ne hp.pos hadd ?_
    intro h
    rcases hp.dvd_mul.mp h with h2 | hu
    · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      have hge := hp.two_le
      omega
    · exact Nat.not_dvd_ordCompl hp ha.ne' hu

lemma dvd_ordCompl_add_of_coprime {p q d x y : ℕ} (hp : p.Prime)
    (hxy : x.Coprime y) (hpq : p ∣ q) (hq : q ∣ x + y) :
    q ∣ ordCompl[p] (d * x) + ordCompl[p] (d * y) := by
  have hps : p ∣ x + y := hpq.trans hq
  have hpx : ¬p ∣ x := by
    intro h
    have hy : p ∣ y := (Nat.dvd_add_iff_right h).mpr hps
    exact hp.not_dvd_one (hxy ▸ Nat.dvd_gcd h hy)
  have hpy : ¬p ∣ y := by
    intro h
    exact hpx ((Nat.dvd_add_iff_left h).mpr hps)
  rw [Nat.ordCompl_mul, Nat.ordCompl_mul,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x hp).mpr (Or.inr hpx),
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd y hp).mpr (Or.inr hpy), ← Nat.mul_add]
  exact dvd_mul_of_dvd_right hq _

/-- Some prime divisor of the sum separates any two distinct positive naturals. -/
theorem exists_prime_color_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a + b ∧ primeColor p a ≠ primeColor p b := by
  let d := a.gcd b
  let x := a / d
  let y := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hax : d * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hby : d * y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hd
  have hy : 0 < y := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hd
  have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hd
  have hne : x ≠ y := by
    intro h
    apply hab
    calc
      a = d * x := hax.symm
      _ = d * y := congrArg (d * ·) h
      _ = b := hby
  have hsum : 2 < x + y := by omega
  obtain ⟨p, hp, hq⟩ : ∃ p : ℕ, p.Prime ∧ (if p = 2 then 4 else p) ∣ x + y := by
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hsum with h4 | ⟨p, hp, hps, hodd⟩
    · exact ⟨2, Nat.prime_two, by simpa using h4⟩
    · have hp2 : p ≠ 2 := by
        have := Nat.odd_iff.mp hodd
        omega
      exact ⟨p, hp, by simpa only [if_neg hp2] using hps⟩
  have hpq : p ∣ (if p = 2 then 4 else p) := by
    split_ifs with hp2
    · simp [hp2]
    · exact dvd_refl p
  refine ⟨p, hp, ?_, ?_⟩
  · rw [← hax, ← hby, ← Nat.mul_add]
    exact dvd_mul_of_dvd_right (hpq.trans hq) d
  · apply primeColor_ne_of_dvd_ordCompl_add hp ha
    rw [← hax, ← hby]
    exact dvd_ordCompl_add_of_coprime hp hxy hpq hq

/-- The ordered off-diagonal pair-sum product, exactly as in the specification. -/
def pairProd (A : Finset ℕ) : ℕ := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)

lemma pairProd_pos (A : Finset ℕ) : 0 < pairProd A := by
  unfold pairProd
  apply Finset.prod_pos
  rintro ⟨a, b⟩ hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  dsimp at hne ⊢
  omega

lemma primeFactors_card_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    (pairProd A).primeFactors.card ≤ (pairProd B).primeFactors.card := by
  apply Finset.card_le_card
  apply Nat.primeFactors_mono _ (pairProd_pos B).ne'
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.offDiag_mono hAB)

/-- The prime coordinates distinguish all members of a positive finite set. -/
theorem fingerprint_injective {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) :
    Function.Injective
      (fun a : A => fun p : (pairProd A).primeFactors => primeColor p a) := by
  intro a b heq
  apply Subtype.ext
  by_contra hab
  obtain ⟨p, hp, hpd, hcol⟩ :=
    exists_prime_color_ne (hA a a.property) (hA b b.property) hab
  have hpS : p ∈ (pairProd A).primeFactors := by
    apply (Nat.mem_primeFactors_of_ne_zero (pairProd_pos A).ne').mpr
    refine ⟨hp, hpd.trans ?_⟩
    exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
      (a := (a.val, b.val)) (Finset.mem_offDiag.mpr ⟨a.property, b.property, hab⟩)
  exact hcol (congrFun heq ⟨p, hpS⟩)

/-- Elementary bound for finite sets of positive naturals. -/
theorem positive_card_bound (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    A.card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card := by
  classical
  have hcard := Fintype.card_le_of_injective _ (fingerprint_injective hA)
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, pairProd] using hcard

/-- Deleting zero costs at most one element and can only shrink the prime support. -/
theorem card_bound (A : Finset ℕ) :
    A.card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1 := by
  have hpos : ∀ a ∈ A.erase 0, 0 < a := by
    intro a ha
    exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hsmall := positive_card_bound (A.erase 0) hpos
  have hpow : 2 ^ (pairProd (A.erase 0)).primeFactors.card ≤
      2 ^ (pairProd A).primeFactors.card :=
    Nat.pow_le_pow_right (by decide) (primeFactors_card_mono (Finset.erase_subset 0 A))
  have hsize : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact le_of_eq (Finset.card_erase_add_one h0).symm
    · rw [Finset.erase_eq_of_notMem h0]
      omega
  exact hsize.trans (Nat.add_le_add_right (hsmall.trans hpow) 1)

/-- The same bound when `r` is any upper bound for the number of supported primes. -/
theorem card_bound_of_primeFactors_card_le (A : Finset ℕ) (r : ℕ)
    (hr : (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ≤ r) :
    A.card ≤ 2 ^ r + 1 := by
  exact (card_bound A).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hr) 1)


end Bounds126
