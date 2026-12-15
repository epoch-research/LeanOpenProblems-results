import Submission.Tilt
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Exceptional log-slopes and Fourier decay

On any compact subinterval of the positive half-line, every probability law
whose Fourier transform is `O(1/log²)` gives zero measure to the set of
log-slopes for which only finitely many prime pairs occur.
-/

noncomputable section
namespace Erdos972.Spectral
open MeasureTheory Filter Polynomial
open scoped Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a C D ε : ℝ}

private lemma approach (ha : 0 < a) (haC : a ≤ C) (hc : ∀ᵐ x ∂μ, x ∈ Set.Icc a C)
    {s : Set ℝ} (hs : MeasurableSet s) (he : 0 < ε) :
    ∃ (p : ℝ[X]) (b : ℝ), (∀ x, 0 < p.eval (Real.cos (b*x))) ∧
      (∫ x, |s.indicator (fun _ => (1:ℝ)) x - p.eval (Real.cos (b*x))| ∂μ) ≤ 3*ε := by
  let f := s.indicator (fun _ => (1:ℝ))
  have hi : Integrable f μ := (integrable_const 1).indicator hs
  obtain ⟨g,_,hgf,hg,hgi⟩ := hi.exists_hasCompactSupport_integral_sub_le he
  let b := Real.pi / C
  have hC := ha.trans_le haC
  have hb : 0 < b := by unfold b; positivity
  let h (u : ℝ) := |g (Real.arccos u / b)|
  have hh : Continuous h := by unfold h; fun_prop
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 h hh.continuousOn ε he
  let q := p + Polynomial.C ε
  have hq (x : ℝ) : h (Real.cos (b*x)) < q.eval (Real.cos (b*x)) ∧
      q.eval (Real.cos (b*x)) < h (Real.cos (b*x)) + 2*ε := by
    have ht := abs_lt.mp (hp _ (Real.cos_mem_Icc (b*x)))
    unfold q
    rw [eval_add,eval_C]
    constructor <;> linarith only [ht.1,ht.2]
  refine ⟨q,b,fun x => lt_of_le_of_lt (abs_nonneg _) (hq x).1,?_⟩
  have hj := hi.sub hgi
  have h₁ : (∫ x, |f x - q.eval (Real.cos (b*x))| ∂μ) ≤
      ∫ x, ‖f x-g x‖ + 2*ε ∂μ := by
    refine integral_mono_ae (hi.sub (poly_int q b)).abs (hj.norm.add (integrable_const _)) ?_
    filter_upwards [hc] with x hx
    have h₀ : h (Real.cos (b*x)) = |g x| := by
      have h₂ := mul_le_mul_of_nonneg_left hx.2 hb.le
      have h₃ : b*C = Real.pi := div_mul_cancel₀ _ hC.ne'
      unfold h
      rw [Real.arccos_cos (mul_nonneg hb.le (ha.le.trans hx.1)) (by linarith),
        mul_div_cancel_left₀ _ hb.ne']
    have hfn : 0 ≤ f x := by unfold f; simp [Set.indicator]; split <;> norm_num
    change |f x - q.eval (Real.cos (b*x))| ≤ ‖f x-g x‖ + 2*ε
    rw [Real.norm_eq_abs]
    refine (abs_sub_le _ |g x| _).trans (add_le_add ?_ ?_)
    · simpa only [abs_of_nonneg hfn] using abs_abs_sub_abs_le_abs_sub (f x) (g x)
    · rw [← h₀,abs_of_neg (sub_neg.mpr (hq x).1)]
      linarith only [(hq x).2]
  refine h₁.trans ?_
  erw [integral_add hj.norm (integrable_const _),integral_const,probReal_univ,one_smul]
  exact le_trans (add_le_add hgf le_rfl) (le_of_eq (by ring))

private lemma bad_null (ha : 0 < a) (haC : a ≤ C) (hc : ∀ᵐ x ∂μ, x ∈ Set.Icc a C)
    (hD : 0 ≤ D) (h : ∀ t ≥ 2, ‖transform μ t‖ ≤ D/(Real.log t)^2) (N : ℕ) :
    μ {x | bad N x} = 0 := by
  obtain ⟨r,hr,h₀⟩ := weighted_success ha haC hc hD h
  let s := {x | bad N x}
  have hs : MeasurableSet s := bad_meas N
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply le_of_mul_le_mul_left _ hr
  rw [mul_zero]
  refine le_of_forall_pos_le_add fun e he => ?_
  let ε := e / (3*(1+r))
  obtain ⟨p,b,hp,hb⟩ := approach ha haC hc hs (show 0 < ε by unfold ε; positivity)
  let f := s.indicator (fun _ => (1:ℝ))
  let g (x : ℝ) := p.eval (Real.cos (b*x))
  have hi : Integrable f μ := (integrable_const 1).indicator hs
  have hj : Integrable g μ := poly_int p b
  have h₁ : μ.real s - (∫ x, g x ∂μ) ≤ 3*ε := by
    have hf : (∫ x, f x ∂μ) = μ.real s := integral_indicator_one hs
    rw [← hf,← integral_sub hi hj]
    exact ((le_abs_self _).trans abs_integral_le_integral_abs).trans hb
  have h₂ : (∫ x in sᶜ, g x ∂μ) ≤ 3*ε := by
    rw [← integral_indicator hs.compl]
    refine le_trans (integral_mono (hj.indicator hs.compl) (hi.sub hj).abs ?_) hb
    intro x
    change sᶜ.indicator g x ≤ |f x - g x|
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      exact abs_nonneg _
    · unfold f
      rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ sᶜ from hx),zero_sub,abs_neg]
      exact le_abs_self _
  have h₃ : r*(∫ x, g x ∂μ) ≤ ∫ x in sᶜ, g x ∂μ := h₀ _ _ _ hp
  have he' : ε * (3*(1+r)) = e := div_mul_cancel₀ _ (by positivity)
  change r * μ.real s ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ hr.le,h₂,h₃,he']

/-- A metric version for possibly singular slope measures. -/
theorem ae_log_prime_pairs (ha : 0 < a) (haC : a ≤ C) (hc : ∀ᵐ x ∂μ, x ∈ Set.Icc a C)
    (hD : 0 ≤ D) (h : ∀ t ≥ 2, ‖transform μ t‖ ≤ D/(Real.log t)^2) :
    ∀ᵐ x ∂μ, {p : ℕ | p.Prime ∧ Nat.Prime ⌊Real.exp x*p⌋₊}.Infinite := by
  have h₀ : ∀ᵐ x ∂μ, ∀ N, ¬bad N x := ae_all_iff.mpr fun N => by
    rw [ae_iff]
    simpa using bad_null ha haC hc hD h N
  filter_upwards [h₀] with x hx
  rw [Set.infinite_iff_exists_gt]
  intro b
  have hh := hx (b+1)
  unfold bad at hh
  push Not at hh
  obtain ⟨p,hp,h₁,h₂⟩ := hh
  exact ⟨p,⟨h₁,h₂⟩,hp⟩

end Erdos972.Spectral
