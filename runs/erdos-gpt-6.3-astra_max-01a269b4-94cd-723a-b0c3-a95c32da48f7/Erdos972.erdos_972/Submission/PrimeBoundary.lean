import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A continuous boundary value for the Dirichlet series on primes. -/

noncomputable section
namespace Erdos972.Analytic

open Complex ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

private def higher (n : ℕ) := if n.Prime then 0 else vonMangoldt n

def coeff (n : ℕ) := if n.Prime then Real.log n else 0

lemma coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  unfold coeff
  split
  next h => exact Real.log_nonneg (by exact_mod_cast h.one_le)
  exact le_rfl

private lemma split_coeff (n : ℕ) : vonMangoldt n - higher n = coeff n := by
  by_cases hn : n.Prime
  · simp [higher, coeff, hn, vonMangoldt_apply_prime hn]
  · simp [higher, coeff, hn]

private lemma trivial_class : vonMangoldt.residueClass (1 : ZMod 1) = fun n => vonMangoldt n := by
  ext n
  rw [vonMangoldt.residueClass, Set.indicator_of_mem]
  exact Subsingleton.elim (α := ZMod 1) _ _

private lemma higher_sum : Summable fun n : ℕ => higher n / n := by
  have h := vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 1)
  rw [trivial_class] at h
  exact h

def decay (a : ℝ) (n : ℕ) := Real.exp (-a * Real.log n)

def weight (a : ℝ) (n : ℕ) := coeff n / n * decay a n

lemma weight_nonneg (a : ℝ) (n : ℕ) : 0 ≤ weight a n :=
  mul_nonneg (div_nonneg (coeff_nonneg n) (Nat.cast_nonneg _)) (Real.exp_pos _).le

lemma decay_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : decay a n ≤ 1 := by
  by_cases hn : n = 0
  · simp [decay, hn]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)))

def osc (u : ℝ) : ℂ := exp (u * I)

@[simp] lemma norm_osc (u : ℝ) : ‖osc u‖ = 1 := norm_exp_ofReal_mul_I u

@[fun_prop] lemma continuous_osc : Continuous osc := by unfold osc; fun_prop

lemma osc_add (v w : ℝ) : osc (v+w) = osc v * osc w := by
  rw [osc, ofReal_add, add_mul, exp_add]; rfl

private def term (f : ℕ → ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (↑(f n / n) : ℂ) * exp ((1 - s) * (Real.log n : ℂ))

private lemma term_eq (f : ℕ → ℝ) (s : ℂ) :
    LSeries.term (fun n => (f n : ℂ)) s = term f s := by
  ext1 n
  rw [LSeries.term_def, term]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [if_neg hn, ofReal_div, ofReal_natCast, sub_mul, one_mul, exp_sub,
    ← ofReal_exp, Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hn), ofReal_natCast,
    ofReal_log (Nat.cast_nonneg _), ofReal_natCast, cpow_def_of_ne_zero hn', mul_comm s]
  field_simp

private lemma norm_term (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (s : ℂ) (n : ℕ) :
    ‖term f s n‖ = f n / n * decay (s.re - 1) n := by
  rw [term, norm_mul, Complex.norm_of_nonneg (div_nonneg (hf _) (Nat.cast_nonneg _)), norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, sub_re, one_re, mul_zero, sub_zero, neg_sub, decay]

private lemma higher_bound {s : ℂ} (hs : 1 ≤ s.re) (n : ℕ) :
    ‖term higher s n‖ ≤ higher n / n := by
  have hn (i : ℕ) : 0 ≤ higher i := by
    unfold higher
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg
  rw [norm_term higher hn]
  exact mul_le_of_le_one_right (div_nonneg (hn _) (Nat.cast_nonneg _))
    (decay_le (sub_nonneg.mpr hs) _)

private def G (s : ℂ) := vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) s -
  ∑' n, term higher s n

private lemma continuous_G : ContinuousOn G {s : ℂ | 1 ≤ s.re} := by
  refine (vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).sub
    (continuousOn_tsum (f := fun n s => term higher s n) ?_ higher_sum ?_)
  · intro n; unfold term; fun_prop
  · exact fun n _ hs => higher_bound hs n

private lemma G_eq {s : ℂ} (hs : 1 < s.re) :
    HasSum (term coeff s) (G s + 1/(s-1)) := by
  have h₁ : HasSum (term (vonMangoldt ·) s) (LSeries (fun n => (vonMangoldt n : ℂ)) s) := by
    rw [← term_eq]
    exact Summable.hasSum (LSeriesSummable_vonMangoldt hs)
  have h₂ : Summable (term higher s) :=
    Summable.of_norm_bounded higher_sum (higher_bound hs.le)
  have h₃ := vonMangoldt.eqOn_LFunctionResidueClassAux (a := (1 : ZMod 1))
    isUnit_one (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only [trivial_class, Nat.totient_one, Nat.cast_one, inv_one] at h₃
  rw [G, h₃, sub_right_comm, sub_add_cancel]
  refine (h₁.sub h₂.hasSum).congr_fun fun n => ?_
  simp only [term, ← sub_mul, ← ofReal_sub, ← sub_div, split_coeff]

def boundary (a t : ℝ) := G (1 + (a : ℂ) + t * I)

lemma continuous_boundary : Continuous (fun z : ℝ × ℝ => boundary (max z.1 0) z.2) := by
  refine continuous_G.comp_continuous (f := fun z : ℝ × ℝ =>
    1 + (↑(max z.1 0) : ℂ) + z.2 * I) (by fun_prop) ?_
  intro z
  simp

lemma boundary_sum {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasSum (fun n => (weight a n : ℂ) * osc (-t * Real.log n))
      (boundary a t + 1/((a:ℂ) + t*I)) := by
  have hs : 1 < (1 + (a : ℂ) + t * I).re := by simpa
  have h := G_eq hs
  rw [show 1 + (a:ℂ) + t*I - 1 = a + t*I by ring] at h
  refine h.congr_fun fun n => ?_
  simp only [term, weight, decay, osc, ofReal_mul, ofReal_neg, ofReal_exp,
    mul_assoc, ← exp_add]
  ring_nf

lemma weight_sum {a : ℝ} (ha : 0 < a) : Summable (weight a) := by
  have h := (boundary_sum ha 0).summable.norm
  simpa only [norm_mul, norm_osc, mul_one, Complex.norm_of_nonneg (weight_nonneg _ _)] using h

end Erdos972.Analytic
