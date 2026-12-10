import Submission.StarWindowBernoulliBadRow

/-!
# Expected incidence sums and the three audited debt constants

Row requests may share arbitrarily many original sources. Linearity, not
independence of rows, gives the normal and source-host bills. The extra `p`
in the cross-selected bill is proved by splitting off the selected CENTER,
whose label must be absent from its deterministic neighbor row.
No graph, atom, reservation, or coverage data is fabricated here: a physical
owner supplies its pointwise selected-incidence domination as an input.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section

namespace StarWindowFiniteKernel
open FiniteLaw

/-- General incidence-sum adapter. It is valid for arbitrarily correlated rows. -/
theorem expected_incidence_bound {Ω R : Type*} [Fintype Ω] [Fintype R]
    (μ : Distribution Ω) (I : R → Ω → ℝ) (c B : R → ℝ) (D : Ω → ℝ)
    (hc : ∀ r, 0 ≤ c r) (hI : ∀ r, μ.expectation (I r) ≤ B r)
    (hD : ∀ x, 0 < μ.weight x → D x ≤ ∑ r, c r * I r x) :
    μ.expectation D ≤ ∑ r, c r * B r := by
  calc
    _ ≤ μ.expectation (fun x => ∑ r, c r * I r x) := expect_mono_support μ hD
    _ = ∑ r, c r * μ.expectation (I r) := by rw [expect_sum]; simp only [expect_mul]
    _ ≤ _ := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hI r) (hc r)

/-- Expected debt can be used under the original unconditioned law. -/
lemma debt_markov {Ω : Type*} [Fintype Ω] (μ : Distribution Ω) (D : Ω → ℝ)
    {B a : ℝ} (ha : 0 < a) (h0 : ∀ x, 0 < μ.weight x → 0 ≤ D x)
    (hB : μ.expectation D ≤ B) : μ.prob (fun x => a < D x) ≤ B / a :=
  (markov_gt μ D ha h0).trans (div_le_div_of_nonneg_right hB ha.le)

end StarWindowFiniteKernel

namespace StarWindowBernoulli
open FiniteLaw StarWindowFiniteKernel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)

/-- The selected center is independent of its entire (possibly nonlinear)
row-debt function, provided the row excludes that center. -/
lemma selected_center_independence (s : Finset ι) (v : ι) (hv : v ∉ s) :
    (sample q hq0 hq1).expectation (fun x => bit (x v) * rowDebt s x) =
      q v * (sample q hq0 hq1).expectation (rowDebt s) := by
  calc
    _ = (bernoulli (q v) (hq0 v) (hq1 v)).expectation bit *
        (sample q hq0 hq1).expectation (rowDebt s) := by
      apply expectation_pi_independent
      intro a b z
      unfold rowDebt
      rw [count_insert_invariant s v hv a b z]
    _ = _ := by rw [expect_bit]

lemma selected_center_badrow_bound (s : Finset ι) (v : ι) (hv : v ∉ s)
    {p : ℝ} (hp : 0 ≤ p) (hpcap : p ≤ samplingCap) (hqp : ∀ i, q i ≤ p) :
    (sample q hq0 hq1).expectation (fun x => bit (x v) * rowDebt s x) ≤ 32 * p ^ 2 := by
  rw [selected_center_independence q hq0 hq1 s v hv]
  calc
    _ ≤ q v * (32 * p) := mul_le_mul_of_nonneg_left
      (badrow_expectation_le_32p q hq0 hq1 s hp hpcap (fun i _ => hqp i)) (hq0 v)
    _ ≤ p * (32 * p) := mul_le_mul_of_nonneg_right (hqp v) (by positivity)
    _ = _ := by ring

/-- Refined sum retaining each row's actual size-biased exponential discount. -/
theorem expected_row_sum {R : Type*} [Fintype R] (rows : R → Finset ι)
    {p : ℝ} (hp : 0 ≤ p) (hpcap : p ≤ samplingCap) (hqp : ∀ i, q i ≤ p) :
    (sample q hq0 hq1).expectation (fun x => ∑ r, rowDebt (rows r) x) ≤
      ∑ r, p * (rows r).card * rowFactor (rows r).card := by
  rw [expect_sum]
  exact Finset.sum_le_sum fun r _ =>
    badrow_expectation_le q hq0 hq1 (rows r) hp hpcap (fun i _ => hqp i)

/-- `64*p*N`: ordinary bad ports, with at most two selected incidences charged
per row request. All rows may be correlated through common source labels. -/
theorem normal_debt {R : Type*} [Fintype R] (rows : R → Finset ι)
    {p : ℝ} (hp : 0 ≤ p) (hpcap : p ≤ samplingCap) (hqp : ∀ i, q i ≤ p)
    (D : (ι → Bool) → ℝ)
    (hD : ∀ x, 0 < (sample q hq0 hq1).weight x → D x ≤ 2 * ∑ r, rowDebt (rows r) x)
    (N : ℕ) (hN : Fintype.card R ≤ N) :
    (sample q hq0 hq1).expectation D ≤ 64 * p * N := by
  have h := expected_incidence_bound (sample q hq0 hq1) (fun r => rowDebt (rows r))
    (fun _ => 2) (fun _ => 32 * p) D (fun _ => by norm_num)
    (fun r => badrow_expectation_le_32p q hq0 hq1 (rows r) hp hpcap (fun i _ => hqp i))
    (by simpa only [Finset.mul_sum] using hD)
  have hn : (Fintype.card R : ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ ∑ _r : R, (2 : ℝ) * (32 * p) := h
    _ = 64 * p * Fintype.card R := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- `64*p^2*N`: failed cross-selected incidences. The center-exclusion premise
is essential; it is not replaced by a false independence of requests. -/
theorem cross_selected_debt (rows : ι → Finset ι) (hcenter : ∀ v, v ∉ rows v)
    {p : ℝ} (hp : 0 ≤ p) (hpcap : p ≤ samplingCap) (hqp : ∀ i, q i ≤ p)
    (D : (ι → Bool) → ℝ)
    (hD : ∀ x, 0 < (sample q hq0 hq1).weight x →
      D x ≤ 2 * ∑ v, bit (x v) * rowDebt (rows v) x)
    (N : ℕ) (hN : Fintype.card ι ≤ N) :
    (sample q hq0 hq1).expectation D ≤ 64 * p ^ 2 * N := by
  have h := expected_incidence_bound (sample q hq0 hq1)
    (fun v x => bit (x v) * rowDebt (rows v) x) (fun _ => 2) (fun _ => 32 * p ^ 2) D
    (fun _ => by norm_num)
    (fun v => selected_center_badrow_bound q hq0 hq1 (rows v) v (hcenter v) hp hpcap hqp)
    (by simpa only [Finset.mul_sum] using hD)
  have hn : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ ∑ _v : ι, (2 : ℝ) * (32 * p ^ 2) := h
    _ = 64 * p ^ 2 * Fintype.card ι := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- `32*p*xi*r`: source-host exceptional rows. The indexing pair is explicit;
the physical owner supplies the pointwise atom-incidence domination. -/
theorem exceptional_debt {X H : Type*} [Fintype X] [Fintype H]
    (rows : X × H → Finset ι) {p : ℝ} (hp : 0 ≤ p) (hpcap : p ≤ samplingCap)
    (hqp : ∀ i, q i ≤ p) (D : (ι → Bool) → ℝ)
    (hD : ∀ x, 0 < (sample q hq0 hq1).weight x → D x ≤ ∑ r, rowDebt (rows r) x) :
    (sample q hq0 hq1).expectation D ≤ 32 * p * Fintype.card X * Fintype.card H := by
  have h := expected_incidence_bound (sample q hq0 hq1) (fun r => rowDebt (rows r))
    (fun _ => 1) (fun _ => 32 * p) D (fun _ => by norm_num)
    (fun r => badrow_expectation_le_32p q hq0 hq1 (rows r) hp hpcap (fun i _ => hqp i))
    (by simpa only [one_mul] using hD)
  calc
    _ ≤ ∑ _r : X × H, (1 : ℝ) * (32 * p) := h
    _ = _ := by simp [Fintype.card_prod, Nat.cast_mul]; ring

end StarWindowBernoulli
