import Submission.MixedLog
import Submission.PN

/-!
# A sharp subinterval estimate for the mixed weight

The PNT with an affine error, `|ψ(u)-u| ≤ δ u + C`, is useful at *all*
quotients of both endpoints, even when one endpoint is tiny. The additive
constant costs a fixed multiple of the full mass `∑ H`. This and the
small-prime error from `MixedLog` are absorbed by applying the resulting
inequality first on the full interval. Mertens' product estimate contributes
the ratio of logarithms needed to obtain the leading constant 1.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Finset Real Filter
open scoped Chebyshev
namespace Mixed

/-- Specialize SW to modulus one and add in the higher prime powers. -/
private lemma psi_large {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, |ψ u - u| ≤ δ*u := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [sw 1 0, eventually_gt_atTop 1,
      tendsto_log_atTop.eventually (eventually_ge_atTop (2/δ)),
      tendsto_sqrt_atTop.eventually (eventually_ge_atTop (2*C/δ))] with u hs hu hl ht
  have hu0 : 0 < u := by linarith
  have hθ : |θ u - u| ≤ u / log u := by
    have he : pr 0 u = Nat.primesLE ⌊u⌋₊ := by
      apply filter_true_of_mem
      intro p hp
      exact Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
    rw [Chebyshev.theta_eq_sum_primesLE, ← he]
    simpa [Nat.modEq_one] using hs 1 1 (by norm_num) (by simp) (Nat.coprime_one_left _)
  have h₁ : u / log u ≤ δ/2*u := by
    rw [div_le_iff₀ (log_pos hu)]
    rw [div_le_iff₀ hδ] at hl
    linarith [mul_le_mul_of_nonneg_right hl hu0.le]
  have h₂ : ψ u - θ u ≤ δ/2*u := by
    apply (hC u).trans
    rw [div_le_iff₀ hδ] at ht
    have ht' := mul_le_mul_of_nonneg_left ht (sqrt_nonneg u)
    rw [← mul_assoc (√u) (√u), mul_self_sqrt hu0.le] at ht'
    linarith
  rw [abs_sub_le_iff] at hθ ⊢
  constructor <;> linarith [Chebyshev.theta_le_psi u]

private lemma psi_affine {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → |ψ u - u| ≤ δ*u + C := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (psi_large hδ)
  have hC := add_nonneg (Chebyshev.psi_nonneg T) (abs_nonneg T)
  refine ⟨ψ T + |T|, hC, ?_⟩
  intro u hu
  rcases le_total T u with h|h
  · exact le_add_of_le_of_nonneg (hT u h) hC
  · rw [abs_sub_le_iff]
    constructor <;> linarith [Chebyshev.psi_mono h, le_abs_self T, Chebyshev.psi_nonneg u,
      Chebyshev.psi_nonneg T, abs_nonneg T, mul_nonneg hδ.le hu]

private lemma psi_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℕ) (D : Finset ℕ) (x a b : ℝ), 0 ≤ a → a ≤ b → b ≤ x →
      (∑ d ∈ seg x, mixWt z D d * (ψ (b/d) - ψ (a/d))) ≤
        (b-a + 2*δ*x) * (∑ d ∈ seg x, mixWt z D d / d) + C * ∑ d ∈ seg x, mixWt z D d := by
  obtain ⟨C, hC, hψ⟩ := psi_affine hδ
  refine ⟨2*C, by positivity, ?_⟩
  intro z D x a b ha hab hbx
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd ↦ ?_
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr (mem_seg.mp hd).1
  have h : ψ (b/d) - ψ (a/d) ≤ (b-a + 2*δ*x)/d + 2*C := by
    have ha' := (abs_sub_le_iff.mp (hψ _ (div_nonneg ha hd0.le))).2
    have hb' := (abs_sub_le_iff.mp (hψ _ (div_nonneg (ha.trans hab) hd0.le))).1
    have hx := div_le_div_of_nonneg_right hbx hd0.le
    have hy := div_le_div_of_nonneg_right (hab.trans hbx) hd0.le
    rw [add_div, sub_div, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hx hδ.le, mul_le_mul_of_nonneg_left hy hδ.le]
  refine (mul_le_mul_of_nonneg_left h (wt_nonneg z D d)).trans_eq ?_
  ring

/-- Below `x^(1-δ)` the trivial bound suffices; elsewhere `log n` is almost `log x`. -/
private lemma insert_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ (z : ℕ) (D : Finset ℕ) (s : Finset ℕ), (∀ n ∈ s, 0 < n) →
      (∑ n ∈ s, mixWt z D n) * ((1-δ)*log x) ≤
        (∑ n ∈ s, mixWt z D n * log n) + δ*x := by
  filter_upwards [(isLittleO_log_rpow_atTop hδ).bound hδ, eventually_gt_atTop 1] with x hl hx
  have hx0 : 0 < x := by linarith
  have hx' := log_pos hx
  rw [Real.norm_eq_abs, abs_of_pos hx', Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hx0 δ)] at hl
  let y := x ^ (1-δ)
  have hy : 0 < y := rpow_pos_of_pos hx0 _
  have hy' : y * log x ≤ δ*x := by
    calc
      _ ≤ y * (δ * x^δ) := mul_le_mul_of_nonneg_left hl hy.le
      _ = δ * (x^(1-δ) * x^δ) := by dsimp [y]; ring
      _ = δ*x := by rw [← rpow_add hx0, sub_add_cancel, rpow_one]
  intro z D s hs
  have hw (n : ℕ) (hn : n ∈ s) : mixWt z D n * ((1-δ)*log x) ≤
      mixWt z D n * log n + (if n ∈ seg y then log x else 0) := by
    have hn0 := hs n hn
    have hw0 := wt_nonneg z D n
    split
    · have hln : 0 ≤ log n := log_nonneg (Nat.one_le_cast.mpr hn0)
      have h₁ : (1-δ) * log x ≤ log x := by linarith [mul_nonneg hδ.le hx'.le]
      exact (mul_le_mul_of_nonneg_left h₁ hw0).trans
        ((mul_le_of_le_one_left hx'.le (wt_le_one z D n)).trans
          (le_add_of_nonneg_left (mul_nonneg hw0 hln)))
    · rename_i hn'
      have hyn : y ≤ (n:ℝ) := le_of_not_ge fun h ↦ hn' (mem_seg.mpr ⟨hn0, h⟩)
      rw [add_zero, ← log_rpow hx0]
      exact mul_le_mul_of_nonneg_left (log_le_log hy hyn) hw0
  rw [Finset.sum_mul]
  refine (sum_le_sum hw).trans ?_
  rw [sum_add_distrib, sum_ite_mem _ _ (fun _ ↦ log x), sum_const, nsmul_eq_mul]
  have hc : (#(s ∩ seg y) : ℝ) ≤ y := by
    refine (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans ?_
    rw [seg, Nat.card_Ioc, Nat.sub_zero]
    exact Nat.floor_le hy.le
  exact add_le_add_right ((mul_le_mul_of_nonneg_right hc hx'.le).trans hy') _

/-- Keep the constants multiplying the full mass until `log x` can absorb them.
This estimate itself does not yet require either Euler or Mertens. -/
private lemma preliminary {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ (z : ℕ) (D : Finset ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ x →
      (∑ n ∈ seg b \ seg a, mixWt z D n) * log x ≤
        (1+δ) * (b-a+2*δ*x) * (∑ d ∈ seg x, mixWt z D d / d) +
        2*δ * ((∑ n ∈ seg x, mixWt z D n) * log x) + δ*x := by
  obtain ⟨A, hA, hlog⟩ := log_majorant hδ
  obtain ⟨B, _, hpsi⟩ := psi_sum hδ
  filter_upwards [insert_log hδ, eventually_ge_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (((1+δ)*B + A) / δ))] with x hi hx hK
  intro z D a b ha hab hbx
  rw [div_le_iff₀ hδ] at hK
  have hsub : (∑ n ∈ seg b \ seg a, mixWt z D n) ≤ ∑ n ∈ seg x, mixWt z D n := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ ↦ wt_nonneg z D n)
    exact fun _ hn ↦ seg_subset hbx (mem_sdiff.mp hn).1
  have hv : 0 ≤ ∑ n ∈ seg x, mixWt z D n := sum_nonneg (fun n _ ↦ wt_nonneg z D n)
  have hu := hi z D (seg b \ seg a) fun _ hn ↦ (mem_seg.mp (mem_sdiff.mp hn).1).1
  linarith only [hu, hlog z D x a b hab hbx,
    mul_le_mul_of_nonneg_left (hpsi z D x a b ha hab hbx) (by positivity : 0 ≤ 1+δ),
    mul_le_mul_of_nonneg_left hsub hA, mul_le_mul_of_nonneg_right hK hv,
    mul_le_mul_of_nonneg_left hsub (mul_nonneg hδ.le (log_nonneg hx))]

/-- Multiply through by `log z`, insert the harmonic bound, and cancel `log x`.
All changes in the leading constant may be charged to the additive error. -/
private lemma normalize {x t δ U V F L Z : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) (htx : t ≤ x)
    (hz : 0 < Z) (hzx : Z ≤ L)
    (hh : F ≤ (1+δ)*L/Z)
    (hu : U * L ≤ (1+δ) * (t+2*δ*x) * F + 2*δ * (V * L) + δ*x) :
    U * Z ≤ t + 12*δ*x + 2*δ * (V * Z) := by
  have hx := ht.trans htx
  have hL := hz.trans_le hzx
  have hcoeff : (1+δ)^2 * (t+2*δ*x) ≤ t+11*δ*x := by
    have hsq : (1+δ)^2 ≤ 1+3*δ := by nlinarith
    calc
      _ ≤ (1+3*δ) * (t+2*δ*x) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = t + 3*δ*t + (1+3*δ)*(2*δ*x) := by ring
      _ ≤ t + 3*δ*x + 4*(2*δ*x) := by gcongr; linarith
      _ = _ := by ring
  rw [le_div_iff₀ hz] at hh
  rw [← mul_le_mul_iff_left₀ hL]
  linarith only [mul_le_mul_of_nonneg_right hu hz.le,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+δ)*(t+2*δ*x)),
    mul_le_mul_of_nonneg_right hcoeff hL.le,
    mul_le_mul_of_nonneg_left hzx (mul_nonneg hδ.le hx)]

/-- First apply the bound to the full interval. -/
private lemma full_bound {V x δ : ℝ} (hx : 0 ≤ x) (hδ : δ ≤ 1/12)
    (hV : V ≤ x + 12*δ*x + 2*δ*V) : V ≤ 4*x := by
  by_contra! hv
  have hv' : 0 ≤ V := by linarith
  linarith [mul_le_mul_of_nonneg_right hδ hx, mul_le_mul_of_nonneg_right hδ hv']

/-- The same estimate works for all endpoints, including the full interval. -/
lemma approx (he : MixEuler) (hp : MertProd) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ z : ℕ in atTop, ∀ x : ℝ, (z:ℝ) ≤ x → ∀ D : Finset ℕ, ∀ a b : ℝ,
      0 ≤ a → a ≤ b → b ≤ x →
      (∑ n ∈ seg b \ seg a, mixWt z D n) * log z ≤
        (b-a) + 12*δ*x + 2*δ * ((∑ n ∈ seg x, mixWt z D n) * log z) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (preliminary hδ)
  filter_upwards [hp δ hδ, eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X)] with z hm hz hXz
  intro x hx D a b ha hab hbx
  have hz' : (1:ℝ) < z := by exact_mod_cast hz
  have hzx := log_le_log (zero_lt_one.trans hz') hx
  exact normalize hδ hδ1 (sub_nonneg.mpr hab) ((sub_le_self b ha).trans hbx)
    (log_pos hz') hzx ((he x z hx D).trans (hm x hx))
    (hX x (hXz.trans hx) z D a b ha hab hbx)

end Mixed

/-- Uniform interval upper bound with leading constant arbitrarily close to one. -/
theorem mix_bound (he : MixEuler) (hp : MertProd) : MixBound := by
  intro ε hε
  let δ := min (ε/20) (1/12)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : δ ≤ ε/20 := min_le_left _ _
  have hδ' : δ ≤ 1/12 := min_le_right _ _
  filter_upwards [Mixed.approx he hp hδ (by linarith)] with z hz
  intro x hx D a b ha hab hbx
  have hx0 := (Nat.cast_nonneg z).trans hx
  have hfull := hz x hx D 0 x le_rfl hx0 le_rfl
  have hzero : seg 0 = ∅ := by simp [seg]
  rw [hzero, sdiff_empty, sub_zero] at hfull
  have hv := Mixed.full_bound hx0 hδ' hfull
  linarith only [hz x hx D a b ha hab hbx,
    mul_le_mul_of_nonneg_left hv hδ.le, mul_le_mul_of_nonneg_right hδε hx0,
    mul_nonneg hε.le (sub_nonneg.mpr hab)]

end E970
