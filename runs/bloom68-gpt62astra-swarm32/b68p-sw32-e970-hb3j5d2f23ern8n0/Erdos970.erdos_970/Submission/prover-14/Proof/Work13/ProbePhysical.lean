import Submission.Proof.Work13.ProbeEnd
import Submission.Proof.Work26.ProbeSupply

/-! # Joining the physical interval BV estimate, signed prime supply, and sparse-cover endgame -/

set_option autoImplicit false

namespace Probe13
open Finset Filter Erdos970.RationalProbe

/-- `θ` on a reduced class, expressed as a sum filtered by primality as in the
progression-distribution theorem. -/
theorem thetaIoc_eq_filter_prime {q : ℕ} (c : (ZMod q)ˣ) (l h : ℕ) :
    thetaIoc q c l h =
      ∑ t ∈ (Ioc l h).filter (fun p : ℕ => (p : ZMod q) = c) with t.Prime, Real.log t := by
  rw [sum_filter]
  rfl

/-- The actual physical progression estimate with independent endpoints implies the
common-endpoint input for the entire rational-probe construction. -/
theorem bvAt_of_physical (K X : ℕ)
    (dist : ∀ v D : ℕ, 0 < v → (v:ℝ) ≤ Real.log X ^ K → 0 < D →
      (D:ℝ) ≤ (X:ℝ)^(1/100:ℝ) → ∀ c : (d:ℕ) → (ZMod (v*d))ˣ,
      ∀ lo hi : ℕ → ℕ, (∀ d, lo d ≤ hi d) → (∀ d, (hi d:ℝ) ≤ (X:ℝ)*Real.log X^K) →
        (∑ d ∈ Icc 1 D, |(∑ t ∈ (Ioc (lo d) (hi d)).filter
          (fun p : ℕ => (p : ZMod (v*d)) = c d) with t.Prime, Real.log t) -
          ((hi d:ℝ)-lo d)/(v*d).totient|) ≤ (X:ℝ)/Real.log X^2) : BVAt K X := by
  intro v D l h hv hD hvK hDα hlh hh c
  simpa only [thetaIoc_eq_filter_prime] using dist v D hv hvK hD hDα c
    (fun _ => l) (fun _ => h) (fun _ => hlh) (fun _ => hh)

/-- `mult` and `smallOff` in the lower theorem are the very arithmetic choices used in
`Probe13.probeLaw_of_supply`. No projection or bounding of additional prime rows is needed. -/
theorem uniformSupply_of_bvAt (K : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/10000000)
    (hBV : ∀ᶠ X : ℕ in atTop, BVAt (K+1) X) : UniformSupply a (1/128) K := by
  filter_upwards [eventually_supply K ha ha' hBV] with X run
  intro v u a0 hv hu hvK huK
  obtain ⟨sig,B,hs,hI,hw,hcount⟩ := run v u a0 _ hv hu hvK huK Subset.rfl
  refine ⟨sig,B,hs,hI,hw,?_⟩
  change (1:ℝ)/128 * W9.probeScale X v (smallOff ⌊(X:ℝ)^a⌋₊ v u a0) ≤ (B.card:ℝ)
  simpa only [scale,LocalBrun6.volume,W9.probeScale,W9.V,density_eq] using hcount

/-- The signed, selected-family hole, with the sole remaining input the literal growing-
modulus prime-log estimate at exponent `1/100`. The off-mass threshold is positive and
uniform in all reduced rational centers at the given exponent. -/
theorem hole_of_bvAt (K : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/10000000)
    (hBV : ∀ᶠ X : ℕ in atTop, BVAt (K+1) X) :
    ∃ ν > (0:ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ) (u : ℤ) (v : ℕ),
      (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X → 0 < v → IsCoprime u (v:ℤ) →
      (v:ℝ) ≤ Real.log X ^ K → |(u:ℝ)| ≤ (X:ℝ)*Real.log X ^ K →
      JacobJoin3.selectedOff a X A u v P ≤ ν →
      ∃ n ∈ Ioc 0 (X:ℤ), ∀ p ∈ P, ¬ n ≡ -A [ZMOD (p:ℤ)] := by
  simpa only [one_mul] using probeLaw_of_supply ha (ha'.trans (by norm_num))
    (by norm_num : (0:ℝ)<1/128) (C:=1) zero_lt_one K (uniformSupply_of_bvAt K ha ha' hBV)

end Probe13
