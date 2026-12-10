import FormalConjecturesUtil

/-! # Combining same-witness height control with a uniform rational-probe exclusion -/

namespace JacobJoin3
open Finset Filter

/-- Divisibility cover on the original absolute interval, with no normalization of `A`. -/
def Covers (X : ℕ) (A : ℤ) (P : Finset ℕ) : Prop :=
  ∀ z ∈ Finset.Ioc A (A + X), ∃ p ∈ P, (p : ℤ) ∣ z

/-- Mass, among the selected primes, of rows not accounted for by the rational center in
relative coordinates. Both endpoints have the same strictness as in the W9 prime test. -/
noncomputable def selectedOff (a : ℝ) (X : ℕ) (A u : ℤ) (v : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p : ℕ ↦ (X : ℝ)^a ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt X ∧
      ¬ (p : ℤ) ∣ (v : ℤ) * (-A) - u), 1 / (p : ℝ)

/-- Passing to the actual selected rows can only decrease the completed-band off mass.
No upper cutoff rounding or integrality of `X^a` is used. -/
theorem selectedOff_le {a : ℝ} {X : ℕ} {P B : Finset ℕ} (A u : ℤ) (v : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hband : ∀ p : ℕ, p.Prime → (X : ℝ)^a ≤ (p : ℝ) → (p : ℝ) < Real.sqrt X → p ∈ B) :
    selectedOff a X A u v P ≤ ∑ p ∈ B.filter (fun p : ℕ ↦ ¬(p:ℤ) ∣ (v:ℤ)*(-A)-u), 1/(p:ℝ) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro p hp
  obtain ⟨hP, h₁, h₂, h₃⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hband p (hprime p hP) h₁ h₂, h₃⟩

/-- A hole in the relative interval with constant labels `-A` contradicts the original cover. -/
theorem not_covers_of_hole {X : ℕ} {A : ℤ} {P : Finset ℕ} {n : ℤ}
    (hn : n ∈ Finset.Ioc 0 (X : ℤ))
    (h : ∀ p ∈ P, ¬ n ≡ -A [ZMOD (p : ℤ)]) : ¬ Covers X A P := by
  intro hc
  have hn' := Finset.mem_Ioc.mp hn
  obtain ⟨p, hp, hdiv⟩ := hc (A+n) (mem_Ioc.mpr ⟨by omega, by omega⟩)
  apply h p hp
  apply (Int.modEq_iff_dvd).mpr
  rw [show -A - n = -(A+n) by ring]
  exact dvd_neg.mpr hdiv

/-- Final quantifier join. The height bound is chosen first, then the required off-mass error,
then the corresponding near-center existence is used at the *same* integer origin and family.
The abstract `marked` includes both fixed positive alignment masses, the initial height cap,
and reducedness. The abstract `height` can keep separate numerator/denominator bounds. -/
theorem eventual_noncovers {κ : Type*} (a : ℝ) (band : ℕ → Finset ℕ)
    (marked : ℕ → ℤ → ℤ → ℕ → Prop) (height : κ → ℕ → ℤ → ℕ → Prop)
    (hband : ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, p.Prime → (X:ℝ)^a ≤ (p:ℝ) →
       (p:ℝ) < Real.sqrt X → p ∈ band X)
    (hnear : ∀ ν > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X → Covers X A P →
      ∃ (u : ℤ) (v : ℕ), marked X A u v ∧
        (∑ p ∈ (band X).filter (fun p : ℕ ↦ ¬(p:ℤ) ∣ (v:ℤ)*(-A)-u), 1/(p:ℝ)) ≤ ν)
    (hheight : ∃ K : κ, ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ) (u : ℤ) (v : ℕ),
      (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X → Covers X A P →
      marked X A u v → height K X u v)
    (hprobe : ∀ K : κ, ∃ ν > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
      ∀ (A : ℤ) (P : Finset ℕ) (u : ℤ) (v : ℕ), (∀ p ∈ P, p.Prime) →
      (P.card:ℝ) ≤ Real.sqrt X → marked X A u v → height K X u v →
      selectedOff a X A u v P ≤ ν → ∃ n ∈ Ioc 0 (X:ℤ), ∀ p ∈ P, ¬n ≡ -A [ZMOD (p:ℤ)]) :
    ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X → ¬ Covers X A P := by
  obtain ⟨K, hk⟩ := hheight
  obtain ⟨ν, hν, hp⟩ := hprobe K
  filter_upwards [hband, hnear ν hν, hk, hp] with X hB hn hh he
  intro A P hP hcard hc
  obtain ⟨u, v, hm, hoff⟩ := hn A P hP hcard hc
  have hlim := hh A P u v hP hcard hc hm
  have hsmall := (selectedOff_le A u v hP hB).trans hoff
  obtain ⟨n, hloc, hmiss⟩ := he A P u v hP hcard hm hlim hsmall
  exact not_covers_of_hole hloc hmiss hc

end JacobJoin3
