import Submission.PrimePalette

/-! # Logarithmic slot supply and relative errors from a fixed prime template -/

open Finset Filter
open scoped Topology BigOperators
namespace Erdos66.LocalSupply
open PrimePalette

/-- The suitable field-prime supply, with any additional finite-cutoff local
requirement on the prime. The cutoff may depend on the actual AP coefficients. -/
theorem exists_coeff_eventually
    (hWin : ∀ {q : ℕ} [NeZero q] {a : ZMod q}, IsUnit a →
      ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ x < p ∧ (p : ℝ) < x^8)
    (k : ℕ) : ∃ b m : ℕ, 0 < b ∧ 0 < m ∧
      ∀ R : ℕ → Prop, (∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good k b m p → R p) →
        ∀ᶠ w : ℝ in atTop, ∃ (p : ℕ) (_hp : Fact p.Prime),
          w ≤ Real.log p ∧ Real.log p ≤ 8*w ∧ Good k b m p ∧ R p := by
  obtain ⟨b,m,hb,hm,ha⟩ := eventually_good hWin k
  refine ⟨b,m,hb,hm,fun R hR ↦ ?_⟩
  obtain ⟨P,hP⟩ := Filter.eventually_atTop.mp hR
  filter_upwards [Real.tendsto_exp_atTop.eventually ha,
      Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (P:ℝ))] with w hw hPw
  obtain ⟨p,hp,hp1,hp8,hg⟩ := hw
  have hpos : 0 < (p:ℝ) := (Real.exp_pos w).trans hp1
  have hle : P ≤ p := by exact_mod_cast (le_trans hPw hp1.le)
  refine ⟨p,hp,(Real.le_log_iff_exp_le hpos).mpr hp1.le,?_,hg,@hP p hle hp hg⟩
  apply (Real.log_le_iff_le_exp hpos).mpr
  exact hp8.le.trans_eq (Real.exp_nat_mul w 8).symm

/-- The main scale for a tile of `N` payload points in the square of a field
of size `p`: `N^2 / p^2` reps on average. For cardinality within `p` of the
nominal size `k*p`, and absolute ordered count within `2k√k+3k+3` of `k²`,
these errors are simultaneously absorbable at any prescribed positive η. Here
`k=a²` is always chosen square, keeping future root-error estimates simple. -/
theorem choose_quality (η : ℝ) (hη : 0 < η) (kmin : ℕ) :
    ∃ k : ℕ, kmin ≤ k ∧ 1 ≤ k ∧ ∀ (p N R H : ℝ), 0 < p →
      (k:ℝ)-1 ≤ N/p → N/p ≤ k+1 →
      |R - (k:ℝ)^2| ≤ 2*k*Real.sqrt k + 3*k + 3 → H ≤ 3*k+3 →
      |R - (N/p)^2| ≤ η*(N/p)^2 ∧ H ≤ η*(N/p)^2 := by
  obtain ⟨a : ℕ,ha⟩ := exists_nat_ge (max ((32:ℝ)/η) ((kmin:ℝ)+2))
  have ha32 : 32 ≤ η * a := by
    have h := le_trans (le_max_left _ _) ha
    linarith [(div_le_iff₀ hη).mp h]
  have hamin : (kmin:ℝ)+2 ≤ a := le_trans (le_max_right _ _) ha
  have ha2 : (2 : ℝ) ≤ a := by linarith [(Nat.cast_nonneg kmin : (0:ℝ) ≤ kmin)]
  refine ⟨a^2,?_,?_,?_⟩
  · have hnat : kmin + 2 ≤ a := by exact_mod_cast hamin
    nlinarith
  · have haN : 2 ≤ a := by exact_mod_cast ha2
    nlinarith
  intro p N R H hp hn hn' hr hh
  push_cast at hn hn' hr hh ⊢
  rw [Real.sqrt_sq (by positivity)] at hr
  have hAn : ((a:ℝ)^2 / 2) ≤ N/p := by nlinarith
  have hnsq : ((a:ℝ)^2 / 2)^2 ≤ (N/p)^2 :=
    pow_le_pow_left₀ (by positivity) hAn _
  have heta : η * (N/p)^2 ≥ 8 * (a:ℝ)^3 := by
    have h32' := mul_le_mul_of_nonneg_right ha32 (show 0 ≤ (a:ℝ)^3/4 by positivity)
    have hnsq' := mul_le_mul_of_nonneg_left hnsq hη.le
    nlinarith
  have hNn : 0 ≤ N/p := le_trans (by positivity) hAn
  have hnsqU := pow_le_pow_left₀ hNn hn' 2
  have hnsqL := pow_le_pow_left₀ (show (0:ℝ) ≤ (a:ℝ)^2-1 by nlinarith) hn 2
  rw [abs_le] at hr ⊢
  have ha3 : 2*(a:ℝ)^2 ≤ (a:ℝ)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (show 0 ≤ (a:ℝ)^2 by positivity)]
  constructor
  · constructor <;> nlinarith
  · nlinarith

end Erdos66.LocalSupply
