import Submission.E66Site

/-! A small common import for the physical f90 producer and f101 receiver.
No random tables and no arithmetic construction are needed to name the handoff. -/
set_option autoImplicit false
noncomputable section
namespace E66NativeInput
open E66Layout Finset Filter Topology
open scoped Classical

abbrev inactive (P : SitePlan) (s : ℕ) := (P.layout s).links \ P.active s

def mask (P : SitePlan) (s a : ℕ) : ℝ :=
  (if ∀ e ∈ inactive P s, P.denom e (P.tag s a) * P.dat e.ys a ≡ (P.dat e.xs a)^2 [MOD P.prime e.bits]
   then 1 else 0) * ∏ e ∈ inactive P s, (P.prime e.bits : ℝ)

abbrev pairQ (P : SitePlan) (s t : ℕ) := max (P.layout s).period (P.layout t).period

def Covered (P : SitePlan) (s t : ℕ) : Prop :=
  let C := if (P.layout s).period ≤ (P.layout t).period then P.layout t else P.layout s
  inactive P s ⊆ C.links ∧ inactive P t ⊆ C.links

/-- The two `tagDiv` facts and `regular` supply the periodicity inputs to
`PeriodCheck.of_slotsFit`. `rangeSum` supplies exactly its absolute mean input.
The initial unfitted cohorts are *not* required to have sub-radix primes. -/
structure Supply (P : SitePlan) (start : ℕ → ℕ) (ε : ℕ → ℝ) : Prop where
  regular : ∀ t, (P.layout t).Regular
  tagDiv : ∀ t, P.tagMod t ∣ (P.layout t).period
  unit : ∀ e i, P.denom e i % P.prime e.bits ≠ 0
  prime_le : ∀ᶠ a : ℕ in atTop, ∀ e ∈ (P.layout (P.era a)).links, P.prime e.bits ≤ 2^e.bits
  zero : Tendsto ε atTop (𝓝 0)
  nonneg : ∀ k, 0 ≤ ε k
  rangeSum : ∀ᶠ k : ℕ in atTop, ∀ x, start k ≤ x → x < 2^(k+1) →
    ∀ y, start k ≤ y → y < 2^(k+1) → ∀ n, start k ≤ n →
    Covered P (P.era x) (P.era y) → let q := pairQ P (P.era x) (P.era y)
      |(∑ a ∈ range q, mask P (P.era x) a * mask P (P.era y) (n-a)) - q| ≤ ε k * q
end E66NativeInput
