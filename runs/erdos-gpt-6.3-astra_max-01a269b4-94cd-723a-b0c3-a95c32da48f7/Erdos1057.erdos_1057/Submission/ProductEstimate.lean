import Submission.TypeISieve

/-! # Product labels and the remaining Type II estimate

Taking `U=X^(1/20)` makes both factors in the Type I sieve longer than
`(U^2)^4`. In this formulation it suffices to bound the explicit sizes and
masses of the labels, and to deal with the single Type II sum.
-/

namespace Erdos1057
open Finset Filter
open scoped Topology

def TypeII (U X : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ c d : ArithmeticFunction ℝ,
    (∀ i : ℕ, |c i| ≤ (i.divisors.card : ℝ)) →
    (∀ i, |d i| ≤ Real.log i) → (∀ i, i ≤ U → c i = 0) → (∀ i, i ≤ U → d i = 0) →
    1000 * |convError X w c d| ≤ (X : ℝ)

def HasProductEstimate (a l n : ℕ) : Prop :=
  let X := n^(20*l)
  let U := n^l
  ∃ (w : ℕ → ℝ) (v : LabelData (U^2) X),
    (∀ z, (w z:ℂ) = v.weight z) ∧
    (∀ z ∈ Ioc (X / 4) X, 10000 * w z * Real.log X ≤ (n:ℝ)) ∧
    (∀ z ∈ Ioc (X / 4) X, 0 < w z → ∀ q ∈ (z-1).primeFactors, q ≤ n^a) ∧
    10000 * (1 + Real.log X)^2 * v.loss ≤ (X:ℝ) ∧ TypeII U X w

theorem product_to_bilinear {a l n : ℕ} (h : HasProductEstimate a l n) :
    HasSieveWeightAt a l (20*l) n := by
  obtain ⟨w, v, hw, hsize, hs, hv, hII⟩ := h
  refine ⟨w, hsize, hs, ⟨?_, hII⟩⟩
  intro b hb hb'
  obtain ⟨h₁,h₂⟩ := v.typeI hw b hb hb'
  constructor <;> linarith only [h₁,h₂,hv]

theorem carmichael_of_products {a : ℕ} (ha : 1000000 ≤ a)
    (h : ∀ M : ℕ, ∃ l : ℕ, M ≤ l ∧ ∀ᶠ n in atTop, HasProductEstimate a l n) :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  apply carmichael_of_smooth_shifts ha
  intro M
  obtain ⟨l, hl, hw⟩ := h (M + 1)
  refine ⟨20*l, by omega, ?_⟩
  have hs := smooth_of_sieve_weight_at (a := a) (l := l) (by omega : 4 ≤ 20*l) (by omega)
  exact (hw.mono fun _ hn => product_to_bilinear hn).mp hs

end Erdos1057
