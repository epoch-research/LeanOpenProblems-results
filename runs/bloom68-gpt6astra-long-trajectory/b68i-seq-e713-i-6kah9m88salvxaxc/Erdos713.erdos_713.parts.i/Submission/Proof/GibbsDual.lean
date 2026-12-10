import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A finite exponential dual: compact minimization and elementary coordinate
calculus. No multiplier-existence or normal-cone theorem is used. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Gibbs713.FiniteDual
open Finset Set Filter
open scoped Topology
noncomputable section
universe u v
variable {Q : Type u} {E : Type v} [Fintype Q] [Fintype E] [DecidableEq E]

def price (I : Q → Finset E) (lam : E → ℝ) (q : Q) : ℝ := ∑ e ∈ I q, lam e

def expWeight (I : Q → Finset E) (b : ℝ) (lam : E → ℝ) (q : Q) : ℝ :=
  b * Real.exp (-price I lam q)

def load (I : Q → Finset E) (w : Q → ℝ) (e : E) : ℝ :=
  ∑ q, if e ∈ I q then w q else 0

def dual (I : Q → Finset E) (b : ℝ) (C lam : E → ℝ) : ℝ :=
  (∑ q, expWeight I b lam q) + ∑ e, C e * lam e

theorem continuous_dual (I : Q → Finset E) (b : ℝ) (C : E → ℝ) :
    Continuous (dual I b C) := by
  unfold dual expWeight price
  fun_prop

theorem capacity_term_le (I : Q → Finset E) {b : ℝ} (hb : 0 ≤ b)
    {C lam : E → ℝ} (hC : ∀ e, 0 ≤ C e) (hlam : ∀ e, 0 ≤ lam e) (e : E) :
    C e * lam e ≤ dual I b C lam := by
  have h1 : C e * lam e ≤ ∑ f, C f * lam f :=
    single_le_sum (fun f _ => mul_nonneg (hC f) (hlam f)) (mem_univ e)
  have h2 : 0 ≤ ∑ q, expWeight I b lam q :=
    sum_nonneg (fun _ _ => mul_nonneg hb (Real.exp_pos _).le)
  exact h1.trans (le_add_of_nonneg_left h2)

/-- A global minimum on the nonnegative orthant. The compact box is explicit:
`0 ≤ lam e ≤ F(0)/C e`; any point with `F ≤ F(0)` lies in this box. -/
theorem exists_minimizer (I : Q → Finset E) {b : ℝ} (hb : 0 ≤ b)
    (C : E → ℝ) (hC : ∀ e, 0 < C e) :
    ∃ lam : E → ℝ, (∀ e, 0 ≤ lam e) ∧
      ∀ mu : E → ℝ, (∀ e, 0 ≤ mu e) → dual I b C lam ≤ dual I b C mu := by
  let F := dual I b C
  let R : E → ℝ := fun e => F 0 / C e
  have hF0 : 0 ≤ F 0 := by
    simp only [F, dual, expWeight, price, Pi.zero_apply, sum_const_zero, neg_zero,
      Real.exp_zero, mul_one, mul_zero, add_zero]
    exact sum_nonneg (fun _ _ => hb)
  have hR : (0 : E → ℝ) ≤ R := fun e => div_nonneg hF0 (hC e).le
  have hc : IsCompact (Set.Icc (0 : E → ℝ) R) := isCompact_Icc
  obtain ⟨lam, hlam, hmin⟩ := hc.exists_isMinOn ⟨0, le_rfl, hR⟩
    (continuous_dual I b C).continuousOn
  refine ⟨lam, hlam.1, fun mu hmu => ?_⟩
  by_cases h : F mu ≤ F 0
  · apply hmin
    refine ⟨hmu, fun e => (le_div_iff₀ (hC e)).mpr ?_⟩
    simpa only [mul_comm] using
      (capacity_term_le I hb (fun e => (hC e).le) hmu e).trans h
  · exact (hmin ⟨le_rfl, hR⟩).trans (le_of_not_ge h)

/-- The right-hand difference quotients at a minimum are nonnegative. -/
theorem deriv_nonneg_of_right_min {f : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivAt f d a) (hm : ∀ x, a ≤ x → f a ≤ f x) : 0 ≤ d := by
  have ht := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change 0 ≤ t⁻¹ * (f (a + t) - f a)
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr (hm _ (by linarith)))

/-- Increment just one coordinate. -/
def shift (lam : E → ℝ) (e : E) (x : ℝ) : E → ℝ :=
  fun f => lam f + if f = e then x else 0

@[simp] theorem shift_zero (lam : E → ℝ) (e : E) : shift lam e 0 = lam := by
  ext f
  simp [shift]

theorem price_shift (I : Q → Finset E) (lam : E → ℝ) (e : E) (x : ℝ) (q : Q) :
    price I (shift lam e x) q = price I lam q + if e ∈ I q then x else 0 := by
  simp [price, shift, sum_add_distrib, Finset.sum_ite_eq']

theorem hasDerivAt_dual_shift (I : Q → Finset E) (b : ℝ) (C lam : E → ℝ) (e : E) :
    HasDerivAt (fun x => dual I b C (shift lam e x))
      (C e - load I (expWeight I b lam) e) 0 := by
  have hp (q : Q) : HasDerivAt (fun x => price I (shift lam e x) q)
      (if e ∈ I q then 1 else 0) 0 := by
    simp_rw [price_shift]
    by_cases he : e ∈ I q
    · simpa [he] using (hasDerivAt_id (0 : ℝ)).const_add (price I lam q)
    · simpa [he] using hasDerivAt_const (0 : ℝ) (price I lam q)
  have hw (q : Q) : HasDerivAt (fun x => expWeight I b (shift lam e x) q)
      (if e ∈ I q then -expWeight I b lam q else 0) 0 := by
    have h := (hp q).neg.exp.const_mul b
    by_cases he : e ∈ I q <;> simpa [expWeight, Pi.neg_apply, he] using h
  have hl (f : E) : HasDerivAt (fun x => C f * shift lam e x f)
      (if f = e then C f else 0) 0 := by
    by_cases hf : f = e
    · simpa [shift, hf] using ((hasDerivAt_id (0 : ℝ)).const_add (lam f)).const_mul (C f)
    · simpa [shift, hf] using hasDerivAt_const (0 : ℝ) (C f * lam f)
  have h := (HasDerivAt.fun_sum (u := univ) (fun q _ => hw q)).add
    (HasDerivAt.fun_sum (u := univ) (fun f _ => hl f))
  have hs : (∑ q, if e ∈ I q then -expWeight I b lam q else 0) =
      -load I (expWeight I b lam) e := by
    unfold load
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases he : e ∈ I q <;> simp [he]
  rw [hs] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have hd : -load I (expWeight I b lam) e + C e = C e - load I (expWeight I b lam) e := by ring
  rw [hd] at h
  exact h

/-- Coordinate optimality obtained from the actual finite minimizer:
loads are feasible and every positive coordinate is saturated. -/
theorem exists_dual_solution (I : Q → Finset E) {b : ℝ} (hb : 0 ≤ b)
    (C : E → ℝ) (hC : ∀ e, 0 < C e) :
    ∃ lam : E → ℝ, (∀ e, 0 ≤ lam e) ∧
      (∀ e, load I (expWeight I b lam) e ≤ C e) ∧
      (∀ e, 0 < lam e → load I (expWeight I b lam) e = C e) := by
  obtain ⟨lam,hlam,hm⟩ := exists_minimizer I hb C hC
  have hmin (e : E) : IsMinOn (fun x => dual I b C (shift lam e x)) (Set.Ici (-lam e)) 0 := by
    intro x hx
    change dual I b C (shift lam e 0) ≤ dual I b C (shift lam e x)
    change -lam e ≤ x at hx
    simpa only [shift_zero] using hm (shift lam e x) (fun f => by
      by_cases hf : f = e
      · simp only [shift, if_pos hf]
        simpa only [hf] using (show 0 ≤ lam e + x by linarith [hx])
      · simpa only [shift, if_neg hf, add_zero] using hlam f)
  refine ⟨lam,hlam,fun e => ?_,fun e he => ?_⟩
  · have hn := deriv_nonneg_of_right_min (hasDerivAt_dual_shift I b C lam e)
      (fun x hx => hmin e (show -lam e ≤ x by linarith [hlam e]))
    linarith
  · have hz := ((hmin e).isLocalMin (Ici_mem_nhds (by linarith : -lam e < 0))).hasDerivAt_eq_zero
      (hasDerivAt_dual_shift I b C lam e)
    linarith

end
end Gibbs713.FiniteDual
