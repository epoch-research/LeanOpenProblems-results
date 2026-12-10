import Submission.Proof.Work13.ProbeEnd
import Submission.Proof.Work28.CenterJoin

/-! # Same-witness sparse-off hole from the literal uniform tiny-prime supply -/

namespace CenterJoin28
open Filter

/-- A released physical hole theorem such as `Probe19.eventually_hole` takes the two height
bounds separately. Its mass and origin already have the exact signed-endgame convention. -/
theorem probeLaw_of_holes {a : ℝ}
    (hole : ∀ K : ℕ, ∃ ν > (0:ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ) (u : ℤ) (v : ℕ),
      (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X → 0 < v → IsCoprime u (v:ℤ) →
      (v:ℝ) ≤ Real.log X ^ K → |(u:ℝ)| ≤ (X:ℝ)*Real.log X ^ K →
      JacobJoin3.selectedOff a X A u v P ≤ ν →
      ∃ n ∈ Finset.Ioc 0 (X:ℤ), ∀ p ∈ P, ¬ n ≡ -A [ZMOD (p:ℤ)]) : ProbeLaw a := by
  intro K
  obtain ⟨ν,hν,h⟩ := hole K
  refine ⟨ν,hν,?_⟩
  filter_upwards [h] with X hX
  exact fun A P u v hP hcard hv huv hb => hX A P u v hP hcard hv huv hb.den hb.num

/-- Only the fixed exponent is set before choosing the lower-supply constant; in particular
one may use the uniform physical value `1/128` at all exponents. -/
theorem probeLaw_of_uniform_supply {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/20000)
    (hs : ∀ K : ℕ, ∃ c > (0:ℝ), Probe13.UniformSupply a c K) : ProbeLaw a := by
  intro K
  obtain ⟨c,hc,hK⟩ := hs K
  obtain ⟨ν,hν,run⟩ := Probe13.probeLaw_of_supply (C := 1) ha ha' hc zero_lt_one K hK
  refine ⟨ν,hν,?_⟩
  filter_upwards [run] with X hX
  intro A P u v hP hcard hv huv hb
  exact hX A P u v hP (by simpa only [one_mul] using hcard) hv huv hb.den hb.num

/-- Specialization to the actual constant in the unweighted lower-supply chain. -/
theorem probeLaw_one_128 {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/20000)
    (hs : ∀ K : ℕ, Probe13.UniformSupply a (1/128) K) : ProbeLaw a :=
  probeLaw_of_uniform_supply ha ha' (fun K => ⟨1/128, by norm_num, hs K⟩)

end CenterJoin28
