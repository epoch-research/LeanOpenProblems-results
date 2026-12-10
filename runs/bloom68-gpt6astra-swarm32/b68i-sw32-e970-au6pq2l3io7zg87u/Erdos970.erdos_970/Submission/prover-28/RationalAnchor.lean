import FormalConjecturesUtil
/-! An exact arithmetic reconstruction lemma for strict prime anchors.
It does not assert that an anchor with the stated congruences exists. -/
namespace Erdos970
open Finset

/-- Distinct prime anchors force the determinant of two models to be divisible
by the full product of the anchors. -/
theorem anchor_product_dvd_determinant (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (r : ℕ → ℤ)
    (a b : ℤ) (q s : ℕ)
    (ha : ∀ p ∈ P, (p : ℤ) ∣ a + (q : ℤ) * r p)
    (hb : ∀ p ∈ P, (p : ℤ) ∣ b + (s : ℤ) * r p) :
    ((∏ p ∈ P, p : ℕ) : ℤ) ∣ a * (s : ℤ) - b * (q : ℤ) := by
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp t ht hpt
    apply Nat.Coprime.isCoprime
    exact (Nat.coprime_primes (hP p hp) (hP t ht)).mpr hpt
  · intro p hp
    have h₁ := dvd_mul_of_dvd_left (ha p hp) (s : ℤ)
    have h₂ := dvd_mul_of_dvd_left (hb p hp) (q : ℤ)
    have h := dvd_sub h₁ h₂
    convert h using 1
    ring

/-- A strict anchor larger than twice the determinant height uniquely
specifies the ratio of two bounded-height rational models. -/
theorem anchor_determinant_eq_zero (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (r : ℕ → ℤ)
    (H Q q s : ℕ) (a b : ℤ)
    (haH : a.natAbs ≤ H * q) (hbH : b.natAbs ≤ H * s)
    (hq : q ≤ Q) (hs : s ≤ Q)
    (hsize : 2 * H * Q ^ 2 < ∏ p ∈ P, p)
    (ha : ∀ p ∈ P, (p : ℤ) ∣ a + (q : ℤ) * r p)
    (hb : ∀ p ∈ P, (p : ℤ) ∣ b + (s : ℤ) * r p) :
    a * (s : ℤ) - b * (q : ℤ) = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (anchor_product_dvd_determinant P hP r a b q s ha hb)
  have hbound : (a * (s : ℤ) - b * (q : ℤ)).natAbs ≤ 2 * H * Q ^ 2 := by
    calc
      (a * (s : ℤ) - b * (q : ℤ)).natAbs ≤
          (a * (s : ℤ)).natAbs + (b * (q : ℤ)).natAbs :=
        Int.natAbs_sub_le _ _
      _ = a.natAbs * s + b.natAbs * q := by simp [Int.natAbs_mul]
      _ ≤ (H * q) * s + (H * s) * q :=
        Nat.add_le_add (Nat.mul_le_mul_right s haH) (Nat.mul_le_mul_right q hbH)
      _ ≤ (H * Q) * Q + (H * Q) * Q :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left H hq) hs)
          (Nat.mul_le_mul (Nat.mul_le_mul_left H hs) hq)
      _ = 2 * H * Q ^ 2 := by ring
  simpa only [← Nat.cast_prod, Int.natAbs_natCast] using hbound.trans_lt hsize

/-- Rational form of strict-anchor uniqueness. Primitivity is unnecessary for
uniqueness of the ratio itself. -/
theorem anchor_ratio_unique (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (r : ℕ → ℤ)
    (H Q q s : ℕ) (a b : ℤ)
    (hq0 : 0 < q) (hs0 : 0 < s)
    (haH : a.natAbs ≤ H * q) (hbH : b.natAbs ≤ H * s)
    (hq : q ≤ Q) (hs : s ≤ Q)
    (hsize : 2 * H * Q ^ 2 < ∏ p ∈ P, p)
    (ha : ∀ p ∈ P, (p : ℤ) ∣ a + (q : ℤ) * r p)
    (hb : ∀ p ∈ P, (p : ℤ) ∣ b + (s : ℤ) * r p) :
    (a : ℚ) / (q : ℚ) = (b : ℚ) / (s : ℚ) := by
  apply (div_eq_div_iff (by exact_mod_cast hq0.ne')
    (by exact_mod_cast hs0.ne')).mpr
  have h := anchor_determinant_eq_zero P hP r H Q q s a b
    haH hbH hq hs hsize ha hb
  exact_mod_cast sub_eq_zero.mp h


/-- A rational number has bounded denominator and physical height. -/
def BoundedRationalModel (H Q : ℕ) (v : ℚ) : Prop :=
  v.den ≤ Q ∧ v.num.natAbs ≤ H * v.den

/-- Strict anchor congruences; no ramified-prime wildcard is allowed here. -/
def StrictAnchorMatches (P : Finset ℕ) (r : ℕ → ℤ) (v : ℚ) : Prop :=
  ∀ p ∈ P, (p : ℤ) ∣ v.num + (v.den : ℤ) * r p

/-- The strict anchor identifies at most one rational model. -/
theorem strict_anchor_subsingleton (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (r : ℕ → ℤ) (H Q : ℕ)
    (hsize : 2 * H * Q ^ 2 < ∏ p ∈ P, p) :
    {v : ℚ | BoundedRationalModel H Q v ∧ StrictAnchorMatches P r v}.Subsingleton := by
  intro v hv u hu
  obtain ⟨⟨hvQ, hvH⟩, hvA⟩ := hv
  obtain ⟨⟨huQ, huH⟩, huA⟩ := hu
  have h := anchor_ratio_unique P hP r H Q v.den u.den v.num u.num
    v.den_pos u.den_pos hvH huH hvQ huQ hsize hvA huA
  simpa only [Rat.num_div_den] using h

open scoped Classical in
/-- Once an anchor has at most one candidate, passing a weighted collection of
extension tests reconstructs one common model. The acceptance relation may
retain arbitrary numerator/denominator wildcard conventions at the extensions.
No assertion is made that the weighted-test hypothesis holds for a sieve. -/
theorem model_of_unique_anchor_tests {α : Type*}
    (Candidate : α → Prop) (Accept : α → ℕ → Prop)
    (hunique : ∀ {u v : α}, Candidate u → Candidate v → u = v)
    (T : Finset ℕ) (w : ℕ → ℝ) (ε : ℝ)
    (hbudget : (∑ p ∈ T, if ∃ v, Candidate v ∧ Accept v p then 0 else w p) ≤ ε)
    (hε : ε < ∑ p ∈ T, w p) :
    ∃ v, Candidate v ∧ (∑ p ∈ T, if Accept v p then 0 else w p) ≤ ε := by
  classical
  have hex : ∃ v, Candidate v := by
    by_contra h
    have hnone (p : ℕ) : ¬ ∃ v, Candidate v ∧ Accept v p := by
      rintro ⟨v, hv, _⟩
      exact h ⟨v, hv⟩
    simp only [hnone, if_false] at hbudget
    exact (not_le_of_gt hε) hbudget
  obtain ⟨v, hv⟩ := hex
  have htest (p : ℕ) : (∃ u, Candidate u ∧ Accept u p) ↔ Accept v p := by
    constructor
    · rintro ⟨u, hu, ha⟩
      have he := hunique hu hv
      simpa only [he] using ha
    · exact fun ha ↦ ⟨v, hv, ha⟩
  refine ⟨v, hv, ?_⟩
  simpa only [htest] using hbudget

open scoped Classical in
/-- Arithmetic specialization of the weighted local-to-global theorem.
`Valid` can in particular impose a nonzero numerator for a grid model. -/
theorem rational_model_of_anchor_tests (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (r : ℕ → ℤ) (H Q : ℕ)
    (hsize : 2 * H * Q ^ 2 < ∏ p ∈ P, p)
    (Valid : ℚ → Prop) (Accept : ℚ → ℕ → Prop)
    (T : Finset ℕ) (w : ℕ → ℝ) (ε : ℝ)
    (hbudget : (∑ p ∈ T, if ∃ v : ℚ, Valid v ∧ BoundedRationalModel H Q v ∧
      StrictAnchorMatches P r v ∧ Accept v p then 0 else w p) ≤ ε)
    (hε : ε < ∑ p ∈ T, w p) :
    ∃ v : ℚ, Valid v ∧ BoundedRationalModel H Q v ∧ StrictAnchorMatches P r v ∧
      (∑ p ∈ T, if Accept v p then 0 else w p) ≤ ε := by
  classical
  let Candidate : ℚ → Prop := fun v ↦
    Valid v ∧ BoundedRationalModel H Q v ∧ StrictAnchorMatches P r v
  have hu : ∀ {u v : ℚ}, Candidate u → Candidate v → u = v := by
    intro u v hu hv
    exact strict_anchor_subsingleton P hP r H Q hsize hu.2 hv.2
  have hb : (∑ p ∈ T, if ∃ v, Candidate v ∧ Accept v p then 0 else w p) ≤ ε := by
    simpa only [Candidate, and_assoc] using hbudget
  obtain ⟨v, hv, he⟩ := model_of_unique_anchor_tests Candidate Accept hu T w ε hb hε
  exact ⟨v, hv.1, hv.2.1, hv.2.2, he⟩

end Erdos970
