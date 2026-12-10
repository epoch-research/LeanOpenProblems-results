import Submission.Extremal

/-!
Common-divisor normalization preserves cardinality and cannot introduce a
prime in a restricted pair sum. In particular, the critical-counterexample
reduction may be restricted to primitive sets.
-/

namespace Bounds126

/-- Divide every element of a finite set by a common divisor. -/
def divSet (A : Finset ℕ) (d : ℕ) : Finset ℕ := A.image (fun a => a / d)

lemma divSet_card {A : Finset ℕ} {d : ℕ} (hd : ∀ a ∈ A, d ∣ a) :
    (divSet A d).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  change a / d = b / d at heq
  have ha' := Nat.mul_div_cancel' (hd a ha)
  have hb' := Nat.mul_div_cancel' (hd b hb)
  rw [heq] at ha'
  omega

lemma divSet_primeFactors_subset {A : Finset ℕ} {d : ℕ}
    (hd : ∀ a ∈ A, d ∣ a) :
    (pairProd (divSet A d)).primeFactors ⊆ (pairProd A).primeFactors := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  unfold pairProd at hpd
  obtain ⟨⟨a', b'⟩, hab, hsum⟩ := (hprime.prime.dvd_finsetProd_iff (fun ab : ℕ × ℕ => ab.1 + ab.2)).mp hpd
  obtain ⟨ha', hb', hne⟩ := Finset.mem_offDiag.mp hab
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  have habne : a ≠ b := fun h => hne (by rw [h])
  have hdiv : p ∣ a + b := by
    have hmul := dvd_mul_of_dvd_right hsum d
    rw [Nat.mul_add, Nat.mul_div_cancel' (hd a ha), Nat.mul_div_cancel' (hd b hb)] at hmul
    exact hmul
  apply (Nat.mem_primeFactors_of_ne_zero (pairProd_pos A).ne').mpr
  refine ⟨hprime, hdiv.trans ?_⟩
  exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
    (a := (a, b)) (Finset.mem_offDiag.mpr ⟨ha, hb, habne⟩)

lemma divSet_pairCount_le {A : Finset ℕ} {d : ℕ}
    (hd : ∀ a ∈ A, d ∣ a) : pairCount (divSet A d) ≤ pairCount A :=
  Finset.card_le_card (divSet_primeFactors_subset hd)

/-- The primitive representative obtained by dividing by the gcd. -/
def primitiveSet (A : Finset ℕ) : Finset ℕ := divSet A (A.gcd id)

lemma primitiveSet_card (A : Finset ℕ) : (primitiveSet A).card = A.card :=
  divSet_card (fun _ ha => Finset.gcd_dvd ha)

lemma primitiveSet_pairCount_le (A : Finset ℕ) : pairCount (primitiveSet A) ≤ pairCount A :=
  divSet_pairCount_le (fun _ ha => Finset.gcd_dvd ha)

lemma primitiveSet_gcd_eq_one {A : Finset ℕ} (hA : 1 < A.card) :
    (primitiveSet A).gcd id = 1 := by
  have hex : ∃ a ∈ A, a ≠ 0 := by
    by_contra h
    push Not at h
    have hsub : A ⊆ {0} := by
      intro a ha
      simpa only [Finset.mem_singleton] using h a ha
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  obtain ⟨a, ha, hne⟩ := hex
  unfold primitiveSet divSet
  rw [Finset.gcd_image]
  exact Finset.gcd_div_id_eq_one ha hne

lemma powerCritical_of_card_eq_of_pairCount_le {k r : ℕ} {A B : Finset ℕ}
    (hA : IsPowerCritical k r A) (hcard : B.card = A.card)
    (hcount : pairCount B ≤ pairCount A) : IsPowerCritical k r B := by
  obtain ⟨hmax, hAr, hcritical⟩ := hA
  have hBr : pairCount B ≤ r := hAr ▸ hcount
  have hpos : 0 < A.card ^ k := by
    rw [hmax]
    exact pow_pos (maxCard_pos r) k
  have heq : pairCount B = r := by
    by_contra hne
    have hlt : pairCount B < r := by omega
    have hpow : 2 ≤ 2 ^ (r - pairCount B) := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (r - pairCount B) := Nat.pow_le_pow_right (by decide) (by omega)
    have hb := hcritical (pairCount B) hBr B le_rfl
    rw [hcard] at hb
    nlinarith
  refine ⟨hcard.trans hmax, heq, ?_⟩
  intro q hq C hC
  simpa only [hcard] using hcritical q hq C hC

lemma primitiveSet_powerCritical {k r : ℕ} {A : Finset ℕ}
    (hA : IsPowerCritical k r A) : IsPowerCritical k r (primitiveSet A) :=
  powerCritical_of_card_eq_of_pairCount_le hA (primitiveSet_card A)
    (primitiveSet_pairCount_le A)

/-- Failure is equivalent to an unbounded family of primitive global
record-critical sets, for a single fixed exponent. -/
theorem failure_iff_primitive_power_critical :
    ¬ CardPowerGrowth ↔
      ∃ k : ℕ, 0 < k ∧ ∀ R : ℕ, ∃ r : ℕ, ∃ A : Finset ℕ,
        R < r ∧ IsPowerCritical k r A ∧ A.gcd id = 1 := by
  constructor
  · intro h
    obtain ⟨k, hk, hcrit⟩ := failure_has_power_critical h
    refine ⟨k, hk, ?_⟩
    intro R
    let T := max R (pairCount (Finset.range 2))
    obtain ⟨r, A, hTr, hA⟩ := hcrit T
    have hsize : 2 ≤ A.card := by
      have hb : 2 ≤ maxCard r := le_maxCard
        ⟨Finset.range 2, Finset.card_range 2,
          (le_max_right R _).trans hTr.le⟩
      rw [hA.1]
      exact hb
    refine ⟨r, primitiveSet A, (le_max_left R _).trans_lt hTr,
      primitiveSet_powerCritical hA, primitiveSet_gcd_eq_one (by omega)⟩
  · rintro ⟨k, hk, h⟩
    apply failure_iff_power_critical.mpr
    refine ⟨k, hk, ?_⟩
    intro R
    obtain ⟨r, A, hr, hA, _⟩ := h R
    exact ⟨r, A, hr, hA⟩

end Bounds126
