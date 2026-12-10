import Submission.E138.SparseBounds

/-! # A dimension-free sparse mask for two classes of rows

`eventually_sparseMask` uses actual keys on long rows and predictors on short
rows. The bias, short-row exponent and threshold for the block length are all
chosen before the dimension. The stronger slot certificates are available in
`Sparse.eventually_certificates`.
-/

namespace E138
open Filter
namespace Sparse
noncomputable section

/-- Rare-bit probability. Each long target costs at least `k/32` rare bits. -/
def rare (A : ℝ) : ℝ := Real.exp (-(32 * (2*A+1)))

/-- Explicit, dimension-independent short-row exponent. -/
def rate (A : ℝ) : ℝ := (rare A)^9 / 162

theorem rate_pos (A : ℝ) : 0 < rate A := by unfold rate rare; positivity

private theorem rare_le_half {A : ℝ} (hA : 0 ≤ A) : rare A ≤ 1/2 := by
  rw [rare, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [Real.add_one_le_exp (32*(2*A+1)), hA]

private theorem eventual_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-c * k) < 1/16 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg (-c))
    (Real.exp_lt_one_iff.mpr (by linarith))).eventually_lt_const (by norm_num : (0 : ℝ) < 1/16)
  simpa only [mul_comm (-c), Real.exp_nat_mul] using h

/-- Even with the ceiling on the long count, the two total failure costs
are at most `8 exp(-k)` and `2 exp(-(rate A/2) k)`. -/
private theorem eventual_budget (A : ℝ) (hA : 0 ≤ A) : ∀ᶠ k : ℕ in atTop,
    ∀ L S : ℕ, L ≤ ⌈Real.exp (A*k)⌉₊^2 → (S : ℝ) ≤ Real.exp ((rate A/2)*k) →
      2 * (L : ℝ) * Real.exp (-(2*A+1)*k) + 2 * (S : ℝ) * Real.exp (-rate A*k) < 1 := by
  filter_upwards [eventual_small (by norm_num : (0 : ℝ) < 1),
    eventual_small (half_pos (rate_pos A))] with k hk₁ hk₂
  intro L S hL hS
  have hceil : (⌈Real.exp (A*k)⌉₊ : ℝ) ≤ 2*Real.exp (A*k) := by
    linarith only [Nat.ceil_lt_add_one (Real.exp_nonneg (A*k)), Real.one_le_exp (mul_nonneg hA
      (Nat.cast_nonneg k))]
  have hl : (L : ℝ) ≤ (2*Real.exp (A*k))^2 :=
    (show (L : ℝ) ≤ (⌈Real.exp (A*k)⌉₊ : ℝ)^2 by exact_mod_cast hL).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 2)
  have h₁ : 2 * (L : ℝ) * Real.exp (-(2*A+1)*k) ≤ 8 * Real.exp (-(1 : ℝ)*k) := calc
    _ ≤ 2 * (2*Real.exp (A*k))^2 * Real.exp (-(2*A+1)*k) := by gcongr
    _ = 8 * ((Real.exp (A*k) * Real.exp (A*k)) * Real.exp (-(2*A+1)*k)) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have h₂ : 2 * (S : ℝ) * Real.exp (-rate A*k) ≤ 2 * Real.exp (-(rate A/2)*k) := calc
    _ ≤ 2 * Real.exp ((rate A/2)*k) * Real.exp (-rate A*k) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith only [h₁, h₂, hk₁, hk₂]

/-- Explicit-rate version. For a short row, after fixing the target constant
one can choose the defeating slot *before* the actual key is known. -/
theorem eventually_certificates (A : ℝ) (hA : 0 ≤ A) : ∀ᶠ k : ℕ in atTop,
    ∀ (m : ℕ) (Long Short : Finset (Row m k)),
      Long.card ≤ ⌈Real.exp (A*k)⌉₊^2 → (Short.card : ℝ) ≤ Real.exp ((rate A/2)*k) →
      (∀ u ∈ Long, Balanced u.1 ∧ CapTwo u.2) →
      (∀ u ∈ Short, ∃ w, (∀ i, Nearby (w i) (u.2 i)) ∧ CapTwo w) →
      ∃ E : FineKey m → Bool,
        (∀ u ∈ Long, ∀ c : Bool, ∃ i, (u.1 i ^^ E (u.2 i)) ≠ c) ∧
        ∀ u ∈ Short, ∀ c : Bool, ∃ i, ∀ x, Nearby x (u.2 i) → (u.1 i ^^ E x) ≠ c := by
  let q : unitInterval := ⟨rare A, (Real.exp_pos _).le, (rare_le_half hA).trans (by norm_num)⟩
  have hlog : Real.log q / 32 = -(2*A+1) := by
    change Real.log (Real.exp _) / 32 = _; rw [Real.log_exp]; ring
  filter_upwards [eventual_budget A hA] with k hk
  intro m Long Short hLong hShort hL hS
  apply exists_of_budget q (Real.exp_pos _) (rare_le_half hA) Long Short hL hS
  rw [hlog, show shortRate q = rate A from rfl]
  exact hk _ _ hLong hShort

/-- The trace takes different values in two slots. -/
def Nonconstant {k : ℕ} (a : Fin k → Bool) : Prop := ∃ i j, a i ≠ a j

theorem nonconstant_iff {k : ℕ} {a : Fin k → Bool} : Nonconstant a ↔ ∀ c, ∃ i, a i ≠ c := by
  constructor
  · rintro ⟨i,j,h⟩ c
    by_cases hi : a i = c
    · exact ⟨j, hi ▸ h.symm⟩
    · exact ⟨i,hi⟩
  · intro h
    obtain ⟨i, _⟩ := h false
    obtain ⟨j, hj⟩ := h (a i)
    exact ⟨j,i,hj⟩

end
end Sparse

/-- One exponent works in all dimensions. A short predictor needs only *one*
realization with fibers of size at most two; the conclusion tests *every*
pointwise-nearby realization, without any restriction on its fibers. -/
theorem eventually_sparseMask (A : ℝ) (hA : 0 ≤ A) :
    ∃ f : ℝ, 0 < f ∧ ∀ᶠ k : ℕ in atTop, ∀ (m : ℕ) (Long Short : Finset (Sparse.Row m k)),
      Long.card ≤ ⌈Real.exp (A*k)⌉₊^2 → (Short.card : ℝ) ≤ Real.exp ((f/2)*k) →
      (∀ u ∈ Long, Balanced u.1 ∧ Sparse.CapTwo u.2) →
      (∀ u ∈ Short, ∃ w, (∀ i, Nearby (w i) (u.2 i)) ∧ Sparse.CapTwo w) →
      ∃ E : FineKey m → Bool,
        (∀ u ∈ Long, Sparse.Nonconstant (fun i => u.1 i ^^ E (u.2 i))) ∧
        ∀ u ∈ Short, ∀ w : Fin k → FineKey m, (∀ i, Nearby (w i) (u.2 i)) →
          Sparse.Nonconstant (fun i => u.1 i ^^ E (w i)) := by
  refine ⟨Sparse.rate A, Sparse.rate_pos A, ?_⟩
  filter_upwards [Sparse.eventually_certificates A hA] with k hk
  intro m Long Short hLong hShort hL hS
  obtain ⟨E,hEL,hES⟩ := hk m Long Short hLong hShort hL hS
  refine ⟨E, fun u hu => Sparse.nonconstant_iff.mpr (hEL u hu), ?_⟩
  intro u hu w hw
  apply Sparse.nonconstant_iff.mpr
  intro c
  obtain ⟨i, hi⟩ := hES u hu c
  exact ⟨i, hi (w i) (hw i)⟩

end E138
