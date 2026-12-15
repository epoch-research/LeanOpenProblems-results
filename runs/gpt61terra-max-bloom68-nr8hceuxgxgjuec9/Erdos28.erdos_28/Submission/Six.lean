import Submission.CapFiveFourier
import Submission.CapFiveDefect

/-!
# Six ordered representations for cofinite additive bases

For every set `A : Set ℕ` whose sumset has finite complement, this file
proves that arbitrarily large `n` have `6 ≤ sumRep A n`; equivalently,
`{n | 6 ≤ sumRep A n}` is infinite and the `ℕ∞` limsup is at least six.
`sumRep` counts ordered pairs and counts a diagonal pair once.
This is a known small-cap result, not the unboundedness conjecture.
No theorem from `Submission.Spec` is imported or used.

## Proof outline

Let `rₙ = sumRep A n` and `q(r) = 4r² - 24r + 25`, four times
`(r - 5/2)² - r`.  Under an eventual cap five, positivity holds
outside finitely many indices.  The even values 2 and 4 have defect −7,
while the odd values at most five have defect at most 5.  Parity shows
that odd-count indices are precisely the doubles of elements of `A`;
under a global cap their normalized Abel mass tends to zero.  Hence the
normalized Abel mean of `q(rₙ)` is eventually at most −5.

Conversely, Parseval and a circle L¹–L² triangle inequality yield a
lower bound on the normalized defect.  The normalized L¹ norm of the
geometric kernel tends to zero along radii tending to one; the proof in
`CapFiveFourier` uses clipping, dominated convergence, and a uniform L²
bound.  Consequently the normalized defect is eventually above −5 along
those radii.  The two bounds contradict one another.
-/
open Filter Set AdditiveCombinatorics MeasureTheory
open scoped Pointwise BigOperators Topology
open Erdos28CapFiveFourier Erdos28CapFiveDefect
noncomputable section
namespace Erdos28Six

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

open scoped Classical in
def coeff (A : Set ℕ) (ρ : ℝ) (n : ℕ) : ℂ :=
  if n ∈ A then (ρ : ℂ)^n else 0

def geomCoeff (ρ : ℝ) (n : ℕ) : ℂ := (ρ : ℂ)^n

def varCoeff (A : Set ℕ) (ρ : ℝ) (n : ℕ) : ℂ :=
  ((sumRep A n : ℂ) - 5/2) * (ρ : ℂ)^n

lemma coeff_summable (A : Set ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun n => ‖coeff A ρ n‖) := by
  classical
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (geom_coeff_summable ρ h0 h1)
  dsimp [coeff]
  split_ifs <;> simp

/-- Cauchy product agrees with ordered representation counts. -/
lemma coeff_conv (A : Set ℕ) (ρ : ℝ) (n : ℕ) :
    conv (coeff A ρ) (coeff A ρ) n = (sumRep A n : ℂ) * (ρ : ℂ)^n := by
  classical
  unfold conv
  have he : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff A ρ p.1 * coeff A ρ p.2 =
        if p.1 ∈ A ∧ p.2 ∈ A then (ρ : ℂ)^n else 0 := by
    intro ⟨a,b⟩ hab
    have hab' : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    dsimp [coeff]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
      simp [ha, hb, ← pow_add, hab']
  rw [Finset.sum_congr rfl he]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [sumRep_def]

/-- Boolean coefficients: Parseval's squared L² norm is the real source Abel sum. -/
lemma source_integral (A : Set ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    (∫ x : Erdos28CapFiveFourier.Circle, ‖series (coeff A ρ) x‖^2 ∂μ) =
      sourceAbel A (ρ^2) := by
  classical
  rw [series_parseval _ (coeff_summable A ρ h0 h1)]
  unfold sourceAbel
  apply tsum_congr
  intro n
  by_cases hn : n ∈ A
  · simp only [coeff, hn, if_true, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  · simp [coeff, hn]

lemma var_summable (A : Set ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun n => ‖varCoeff A ρ n‖) := by
  have hc := coeff_summable A ρ h0 h1
  have hg := geom_coeff_summable ρ h0 h1
  have hd := (hg.mul_left ‖(5/2 : ℂ)‖)
  have hs : Summable (fun n => ‖(5/2 : ℂ) * geomCoeff ρ n‖) := by
    simpa only [norm_mul, geomCoeff] using hd
  have hv := (conv_summable _ _ hc hc).add hs
  apply Summable.of_norm_bounded hv
  intro n
  have ht := norm_sub_le (conv (coeff A ρ) (coeff A ρ) n) ((5/2 : ℂ)*geomCoeff ρ n)
  simpa [coeff_conv, geomCoeff, varCoeff, sub_mul] using ht

lemma var_series (A : Set ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    series (varCoeff A ρ) =
      series (coeff A ρ) * series (coeff A ρ) - ((5/2 : ℂ) • kernel ρ) := by
  have hc := coeff_summable A ρ h0 h1
  have hg := geom_coeff_summable ρ h0 h1
  have hp := conv_summable _ _ hc hc
  have hs : Summable (fun n => ‖(5/2 : ℂ) * geomCoeff ρ n‖) := by
    simpa only [norm_mul, geomCoeff] using (hg.mul_left ‖(5/2 : ℂ)‖)
  have hf : varCoeff A ρ = fun n =>
      conv (coeff A ρ) (coeff A ρ) n - (5/2 : ℂ)*geomCoeff ρ n := by
    funext n
    rw [coeff_conv]
    simp [varCoeff, geomCoeff, sub_mul]
  rw [hf, series_sub _ _ hp hs]
  change series (conv (coeff A ρ) (coeff A ρ)) -
    series (fun n => (5/2 : ℂ) * (ρ : ℂ)^n) =
      series (coeff A ρ) * series (coeff A ρ) - (5/2 : ℂ) • series (fun n => (ρ : ℂ)^n)
  rw [series_const_mul _ _ hg, ← series_mul _ _ hc hc]

/-- The variance term is a coefficient square by Parseval. -/
lemma variance_integral (A : Set ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    (∫ x : Erdos28CapFiveFourier.Circle,
        ‖(series (coeff A ρ) * series (coeff A ρ) - ((5/2 : ℂ) • kernel ρ)) x‖^2 ∂μ) =
      ∑' n : ℕ, ((sumRep A n : ℝ) - 5/2)^2 * (ρ^2)^n := by
  rw [← var_series A ρ h0 h1, series_parseval _ (var_summable A ρ h0 h1)]
  apply tsum_congr
  intro n
  have he : varCoeff A ρ n = ((((sumRep A n : ℝ)-5/2) * ρ^n : ℝ) : ℂ) := by
    simp only [varCoeff, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_pow]
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- L¹–L² triangle inequality, now expressed solely in terms of coefficients. -/
lemma source_variance_triangle (A : Set ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    sourceAbel A (ρ^2) ≤
      Real.sqrt (∑' n : ℕ, ((sumRep A n : ℝ) - 5/2)^2 * (ρ^2)^n) +
      (5/2 : ℝ) * ∫ x : Erdos28CapFiveFourier.Circle, ‖kernel ρ x‖ ∂μ := by
  let f := series (coeff A ρ)
  let g : C(Erdos28CapFiveFourier.Circle, ℂ) := (5/2 : ℂ) • kernel ρ
  have h := l1_l2_square_minus f g
  have hg : (∫ x : Erdos28CapFiveFourier.Circle, ‖g x‖ ∂μ) =
      (5/2 : ℝ) * ∫ x : Erdos28CapFiveFourier.Circle, ‖kernel ρ x‖ ∂μ := by
    have hn : ‖(5/2 : ℂ)‖ = (5/2 : ℝ) := by norm_num
    simp only [g, ContinuousMap.smul_apply, norm_smul, hn]
    exact integral_const_mul _ _
  change (∫ x : Erdos28CapFiveFourier.Circle, ‖series (coeff A ρ) x‖^2 ∂μ) ≤
    Real.sqrt (∫ x : Erdos28CapFiveFourier.Circle,
      ‖(series (coeff A ρ) * series (coeff A ρ) - ((5/2 : ℂ) • kernel ρ)) x‖^2 ∂μ) +
      ∫ x : Erdos28CapFiveFourier.Circle, ‖g x‖ ∂μ at h
  rw [source_integral A ρ h0 h1, variance_integral A ρ h0 h1, hg] at h
  exact h

/-- Algebraic identification of the normalized integer defect with the
centered Fourier variance minus the square of the source Abel sum. -/
lemma defect_variance_identity (A : Set ℕ) (K : ℕ) (ρ : ℝ)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hcap : ∀ n, sumRep A n ≤ K) :
    defectAbel A (ρ^2) = 4 * (1-ρ^2) *
      ((∑' n : ℕ, ((sumRep A n : ℝ) - 5/2)^2 * (ρ^2)^n) -
        (sourceAbel A (ρ^2))^2) := by
  let t : ℝ := ρ^2
  have ht0 : 0 ≤ t := sq_nonneg ρ
  have ht1 : t < 1 := by dsimp [t]; nlinarith
  let v : ℕ → ℝ := fun n => ((sumRep A n : ℝ) - 5/2)^2 * t^n
  let r : ℕ → ℝ := fun n => (sumRep A n : ℝ) * t^n
  let d : ℕ → ℝ := fun n => (defect (sumRep A n) : ℝ) * t^n
  have hd : Summable d := summable_defect A K t ht0 ht1 hcap
  have hr : Summable r := summable_rep A K t ht0 ht1 hcap
  have hid (n : ℕ) : d n = 4*(v n-r n) := by
    dsimp [d, v, r, defect]
    push_cast
    ring
  have hv : Summable v := by
    have hsum := (hd.mul_left (1/4 : ℝ)).add hr
    have he : v = fun n => (1/4 : ℝ)*d n + r n := by
      funext n
      rw [hid]
      ring
    rw [he]
    exact hsum
  have hsum : (∑' n, d n) = 4*((∑' n, v n) - (∑' n, r n)) := by
    simp_rw [hid, tsum_mul_left, Summable.tsum_sub hv hr]
  have hsq : (∑' n, r n) = (sourceAbel A t)^2 :=
    (sourceAbel_square A t ht0 ht1).symm
  change (1-t)*(∑' n, d n) = 4*(1-t)*((∑' n, v n)-(sourceAbel A t)^2)
  rw [hsum, hsq]
  ring

/-- The Fourier estimate gives a quantitative lower bound on the defect
for any globally capped representation function. -/
lemma defect_lower_bound (A : Set ℕ) (K : ℕ) (ρ : ℝ)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hcap : ∀ n, sumRep A n ≤ K) :
    -(20*((K : ℝ)+1)) *
      (Real.sqrt (1-ρ^2) * ∫ x : Erdos28CapFiveFourier.Circle, ‖kernel ρ x‖ ∂μ) ≤
      defectAbel A (ρ^2) := by
  classical
  let E := sourceAbel A (ρ^2)
  let D := ∑' n : ℕ, ((sumRep A n : ℝ)-5/2)^2 * (ρ^2)^n
  let I := ∫ x : Erdos28CapFiveFourier.Circle, ‖kernel ρ x‖ ∂μ
  let η := Real.sqrt (1-ρ^2)
  let W := η * E
  let Z := η * Real.sqrt D
  let B := η * ((5/2 : ℝ)*I)
  have ht : 0 ≤ 1-ρ^2 := by nlinarith
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hη2 : η^2 = 1-ρ^2 := Real.sq_sqrt ht
  have hE : 0 ≤ E := by
    unfold E sourceAbel
    apply tsum_nonneg
    intro n
    split_ifs <;> positivity
  have hD : 0 ≤ D := by
    unfold D
    apply tsum_nonneg
    intro n
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg ρ) n)
  have hI : 0 ≤ I := integral_nonneg (fun x => norm_nonneg _)
  have hW : 0 ≤ W := mul_nonneg hη hE
  have hZ : 0 ≤ Z := mul_nonneg hη (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have htri : W ≤ Z+B := by
    have h := source_variance_triangle A ρ h0 h1
    change E ≤ Real.sqrt D + (5/2 : ℝ)*I at h
    have hh := mul_le_mul_of_nonneg_left h hη
    dsimp [W,Z,B]
    nlinarith
  have hW2 : W^2 ≤ (K : ℝ) := by
    have h := sourceAbel_square_bound A K (ρ^2) (sq_nonneg ρ) (by nlinarith) hcap
    change (1-ρ^2)*E^2 ≤ K at h
    dsimp [W]
    rw [mul_pow, hη2]
    exact h
  have hWbound : W ≤ (K : ℝ)+1 := by nlinarith [sq_nonneg (W-1)]
  have hZ2 : Z^2 = (1-ρ^2)*D := by
    dsimp [Z]
    rw [mul_pow, hη2, Real.sq_sqrt hD]
  have hW2eq : W^2 = (1-ρ^2)*E^2 := by
    dsimp [W]
    rw [mul_pow, hη2]
  have hdef : defectAbel A (ρ^2) = 4*(Z^2-W^2) := by
    rw [defect_variance_identity A K ρ h0 h1 hcap, hZ2, hW2eq]
    change 4*(1-ρ^2)*(D-E^2) = _
    ring
  have hpre : -(8*((K : ℝ)+1))*B ≤ 4*(Z^2-W^2) := by
    by_cases hz : Z ≤ W
    · have hprod : 0 ≤ (Z+B-W)*(Z+W) :=
        mul_nonneg (by linarith) (by linarith)
      have hbnd : B*(Z+W) ≤ B*(2*((K : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hB
      nlinarith
    · have hk : 0 ≤ (K : ℝ)+1 := by positivity
      have hbnd : 0 ≤ 8*((K : ℝ)+1)*B := by positivity
      have hz' : W ≤ Z := le_of_not_ge hz
      nlinarith
  rw [hdef]
  dsimp [B] at hpre
  nlinarith

/-- For globally capped counts, the normalized defect has asymptotic
lower bound zero along the explicit radii `radius n ^ 2`. -/
theorem bounded_defect_lower_eventually (A : Set ℕ) (K : ℕ)
    (hcap : ∀ n, sumRep A n ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, -ε < defectAbel A ((radius n)^2) := by
  let e : ℝ := ε/(20*((K : ℝ)+1))
  have he : 0 < e := by dsimp [e]; positivity
  have hpos : 0 < 20*((K : ℝ)+1) := by positivity
  have heq : 20*((K : ℝ)+1)*e = ε := by
    dsimp [e]
    field_simp
  filter_upwards [normalized_kernel_l1_small e he] with n hnsmall
  have hlower := defect_lower_bound A K (radius n) (radius_nonneg n) (radius_lt_one n) hcap
  have h := mul_lt_mul_of_pos_left hnsmall hpos
  rw [heq] at h
  linarith

/-- A global cap supplies the explicit Fourier--Abel lower certificate. -/
theorem bounded_defect_certificate (A : Set ℕ) (K : ℕ)
    (hcap : ∀ n, sumRep A n ≤ K) :
    ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 1-δ < t ∧ t < 1 ∧ -5 < defectAbel A t := by
  intro δ hδ
  have hs := bounded_defect_lower_eventually A K hcap 5 (by norm_num)
  have htend : Tendsto (fun n => (radius n)^2) atTop (𝓝 1) := by
    simpa using radius_tendsto.pow 2
  have hclose : ∀ᶠ n in atTop, 1-δ < (radius n)^2 :=
    (tendsto_order.mp htend).1 (1-δ) (by linarith)
  obtain ⟨n, hnclose, hnsmall⟩ := (hclose.and hs).exists
  refine ⟨(radius n)^2, hnclose, ?_, hnsmall⟩
  have hn0 := radius_nonneg n
  have hn1 := radius_lt_one n
  nlinarith

/-- Every cofinite additive basis has arbitrarily large targets with at
least six **ordered** representations. This is a small-cap partial result,
not the Erdős–Turán unboundedness conjecture. -/
theorem cofinite_basis_six_arbitrarily_large (A : Set ℕ) (hcof : (A+A)ᶜ.Finite) :
    ∀ T : ℕ, ∃ n ≥ T, 6 ≤ sumRep A n := by
  intro T
  by_contra hn
  have hcap : ∀ n, T ≤ n → sumRep A n ≤ 5 := by
    intro n hT
    by_contra hh
    exact hn ⟨n, hT, by omega⟩
  let K := max 5 T
  have hg : ∀ n, sumRep A n ≤ K := global_cap_of_eventual A T 5 hcap
  have hc := bounded_defect_certificate A K hg
  obtain ⟨n, hnT, hn6⟩ := six_from_abel_defect_certificate A hcof hc T
  exact hn ⟨n, hnT, hn6⟩

/-- There are infinitely many such targets. -/
theorem cofinite_basis_six_infinitely_often (A : Set ℕ) (hcof : (A+A)ᶜ.Finite) :
    {n : ℕ | 6 ≤ sumRep A n}.Infinite := by
  intro hf
  obtain ⟨M, hM⟩ := hf.bddAbove
  obtain ⟨n, hn, hrep⟩ := cofinite_basis_six_arbitrarily_large A hcof (M+1)
  have hbound := hM (show n ∈ {n : ℕ | 6 ≤ sumRep A n} from hrep)
  omega

/-- The `ENat` limsup formulation matching the specification's semantics. -/
theorem limsup_ge_six (A : Set ℕ) (hcof : (A+A)ᶜ.Finite) :
    (6 : ℕ∞) ≤ limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop := by
  apply le_limsup_of_frequently_le'
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hrep⟩ := cofinite_basis_six_arbitrarily_large A hcof N
  exact ⟨n, hn, ENat.natCast_le_natCast.mpr hrep⟩

/- Regression checks for ordered-pair semantics: reversals count twice,
while the diagonal representation counts only once. -/
example (n : ℕ) : sumRep (Set.univ : Set ℕ) n = n+1 := by
  classical
  simp [sumRep_def]

example : sumRep ({0,1} : Set ℕ) 1 = 2 := by
  classical
  have h : Finset.HasAntidiagonal.antidiagonal 1 =
      ({(0,1), (1,0)} : Finset (ℕ × ℕ)) := by
    ext ⟨a,b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [sumRep_def, h]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

example : sumRep ({0,1} : Set ℕ) 2 = 1 := by
  classical
  have h : Finset.HasAntidiagonal.antidiagonal 2 =
      ({(0,2), (1,1), (2,0)} : Finset (ℕ × ℕ)) := by
    ext ⟨a,b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [sumRep_def, h]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

#print axioms cofinite_basis_six_arbitrarily_large
#print axioms cofinite_basis_six_infinitely_often
#print axioms limsup_ge_six
#print axioms bounded_defect_lower_eventually
#print axioms bounded_defect_certificate
#print axioms defect_lower_bound
#print axioms source_variance_triangle
#print axioms defect_variance_identity
#print axioms coeff_conv
#print axioms source_integral
#print axioms variance_integral
end Erdos28Six
