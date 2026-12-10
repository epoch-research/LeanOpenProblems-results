import Submission.Proof.MomentTowerConvolution
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Bounded polynomial errors and unitriangular inversion at every order

A polynomial on each finite test prefix suffices. The budget is chosen
**before** that prefix. In particular a finite square sum can be padded to
the last knot without exchanging infinite sums of polynomial coefficients.
-/
namespace Erdos970.Research.Brun.Edge.Parity.Tower
open Finset Real Polynomial
open scoped Polynomial ArithmeticFunction
noncomputable section

/-- Polynomial model on `[0,U]`, with error independent of `U`. -/
def Fits (k : ℕ) (f : ℝ → ℝ) : Prop := ∃ B : ℝ, ∀ U : ℝ, ∃ P : ℝ[X],
    P.natDegree ≤ k ∧ ∀ u, 0 ≤ u → u ≤ U → |f u - P.eval u| ≤ B

theorem Fits.bdd {k : ℕ} {f : ℝ → ℝ} (B : ℝ) (h : ∀ u, 0 ≤ u → |f u| ≤ B) : Fits k f :=
  ⟨B, fun _ => ⟨0, by simp, fun u hu _ => by simpa using h u hu⟩⟩

theorem Fits.mono {j k : ℕ} {f : ℝ → ℝ} (h : Fits j f) (hjk : j ≤ k) : Fits k f := by
  obtain ⟨B,h⟩ := h
  exact ⟨B, fun U => by obtain ⟨P,hP,e⟩ := h U; exact ⟨P,hP.trans hjk,e⟩⟩

theorem Fits.close {k : ℕ} {f g : ℝ → ℝ} (hg : Fits k g) (B : ℝ)
    (h : ∀ u, 0 ≤ u → |f u - g u| ≤ B) : Fits k f := by
  obtain ⟨A,hg⟩ := hg
  refine ⟨B+A, fun U => ?_⟩
  obtain ⟨P,hP,e⟩ := hg U
  exact ⟨P,hP,fun u hu hu' => (abs_sub_le ..).trans (add_le_add (h u hu) (e u hu hu'))⟩

theorem Fits.add {k : ℕ} {f g : ℝ → ℝ} (hf : Fits k f) (hg : Fits k g) :
    Fits k (fun u => f u + g u) := by
  obtain ⟨A,hf⟩ := hf; obtain ⟨B,hg⟩ := hg
  refine ⟨A+B, fun U => ?_⟩
  obtain ⟨P,hP,ep⟩ := hf U; obtain ⟨Q,hQ,eq⟩ := hg U
  refine ⟨P+Q,natDegree_add_le_of_degree_le hP hQ,fun u hu hu' => ?_⟩
  rw [eval_add, show f u + g u - (P.eval u + Q.eval u) = (f u - P.eval u)+(g u - Q.eval u) by ring]
  exact (abs_add_le ..).trans (add_le_add (ep u hu hu') (eq u hu hu'))

theorem Fits.mulConst {k : ℕ} {f : ℝ → ℝ} (hf : Fits k f) (c : ℝ) :
    Fits k (fun u => c * f u) := by
  obtain ⟨A,hf⟩ := hf
  refine ⟨|c| * A, fun U => ?_⟩
  obtain ⟨P,hP,ep⟩ := hf U
  refine ⟨C c * P,(natDegree_C_mul_le ..).trans hP,fun u hu hu' => ?_⟩
  rw [eval_mul, eval_C, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (ep u hu hu') (abs_nonneg _)

theorem Fits.sub {k : ℕ} {f g : ℝ → ℝ} (hf : Fits k f) (hg : Fits k g) :
    Fits k (fun u => f u - g u) := by simpa [sub_eq_add_neg] using hf.add (hg.mulConst (-1))

theorem fits_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Fits k (f i)) : Fits k (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction with
  | empty => exact Fits.bdd 0 (by simp)
  | @insert i s hi ih => simpa [sum_insert hi] using
      (hf i (mem_insert_self ..)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem fits_basis (j : ℕ) : Fits j (basis j) := by
  refine ⟨0, fun U => ⟨C ((j.factorial:ℝ)⁻¹) * X^j, natDegree_C_mul_X_pow_le _ _, fun u _ _ => ?_⟩⟩
  simp only [eval_mul, eval_C, eval_pow, eval_X, basis, div_eq_mul_inv]
  rw [mul_comm]; simp

theorem mul_basis (j : ℕ) (u : ℝ) : u * basis j u = ((j:ℝ)+1) * basis (j+1) u := by
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  simp only [basis, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

/-- Invert the whole triangular system. `c` is the density in log height,
not an estimate for the sharp counting function. -/
theorem invert_all (a : ℕ → ℝ) (c A : ℝ) (mass : ∀ u, ∑ n ∈ upTo u, |a n| ≤ A * exp u)
    (base : Fits 0 (fun u => moment a 0 u - c * basis 1 u))
    (image : ∀ j, Fits (j+1) (fun u => moment (divSum a) j u - c * basis (j+2) u))
    (j : ℕ) : Fits j (fun u => moment a j u - c * basis (j+1) u) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact base
    | succ j =>
      have prev (i) (hi : i ∈ range (j+1)) : Fits (j+1) (moment a i) := by
        have ht := mem_range.mp hi
        have h := ((ih i ht).mono ht.le).add (((fits_basis (i+1)).mono ht).mulConst c)
        simpa using h
      have hs := fits_sum (range (j+1)) (fun i u => coeff j i * moment a i u)
        (fun i hi => (prev i hi).mulConst _)
      apply ((image j).sub hs).close (2*A)
      intro u _
      convert invert_step a j (mass u) using 2; ring

/-- Bounded-error Mertens at a real log height, with the floor retained. -/
theorem mangoldt_base {u : ℝ} (hu : 0 ≤ u) : |moment (fun n => Λ n) 0 u - u| ≤ log 4 + 6 := by
  let N := ⌊exp u⌋₊
  have hn : 1 ≤ N := (Nat.one_le_floor_iff _).mpr (one_le_exp_iff.mpr hu)
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hN : (0:ℝ) < N := zero_lt_one.trans_le hnR
  have hlo := log_le_log hN (Nat.floor_le (exp_pos u).le)
  rw [log_exp] at hlo
  have hlt : exp u < (N:ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi := log_le_log (exp_pos u) (hlt.le.trans (show (N:ℝ) + 1 ≤ 2*N by linarith))
  rw [log_exp, log_mul (by norm_num) hN.ne'] at hhi
  have hs := sum_Ioc_consecutive (fun n : ℕ => Λ n / (n:ℝ)) (Nat.zero_le 1) hn
  have hm := HighTail.mangoldt_interval_estimate (u := 1) le_rfl hn
  simp only [Nat.cast_one, log_one, sub_zero] at hm
  have htop : moment (fun n => Λ n) 0 u = ∑ n ∈ Ioc 1 N, Λ n / (n:ℝ) := by
    simpa [moment,upTo,N] using hs.symm
  rw [htop, abs_le] at *
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  constructor <;> linarith

private def logLow (j : ℕ) (u : ℝ) :=
  (∑ i ∈ range (j+1), (coeff j i * ((i:ℝ)+1)) * basis (i+1) u) -
    ((j:ℝ)+1) * ∑ i ∈ range (j+2), coeff (j+1) i * basis i u

private theorem logLow_fits (j : ℕ) : Fits (j+1) (logLow j) :=
  (fits_sum _ _ (fun i hi => ((fits_basis (i+1)).mono (mem_range.mp hi)).mulConst _)).sub
    ((fits_sum _ _ (fun i hi => ((fits_basis i).mono (Nat.le_of_lt_succ (mem_range.mp hi))).mulConst _)).mulConst _)

private theorem logLow_eq (j : ℕ) (u : ℝ) :
    u * harmonicPoly j u - ((j:ℝ)+1) * harmonicPoly (j+1) u - basis (j+2) u = logLow j u := by
  unfold harmonicPoly main logLow
  rw [mul_add u, mul_add ((j:ℝ)+1), mul_sum]
  simp_rw [show ∀ b : ℝ, ∀ i, u*(b*basis i u) = (b*((i:ℝ)+1))*basis (i+1) u by
    intro b i; rw [← mul_assoc, mul_comm u b, mul_assoc, mul_basis]; ring]
  rw [mul_basis]; simp only [Nat.cast_add, Nat.cast_one]; ring

theorem mangoldt_image_fits (j : ℕ) :
    Fits (j+1) (fun u => moment (divSum (fun n => Λ n)) j u - basis (j+2) u) := by
  apply (logLow_fits j).close (2+((j:ℝ)+1)*2)
  intro u hu
  rw [mangoldt_image, ← logLow_eq]
  have h₁ : |u * (H j u - harmonicPoly j u)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hu]
    have h := mul_le_mul_of_nonneg_left (harmonic_error j hu) hu
    have hle := (add_one_le_exp u)
    rw [exp_neg] at h
    calc _ ≤ _ := h
         _ = 2*(u/exp u) := by ring
         _ ≤ 2*1 := mul_le_mul_of_nonneg_left ((div_le_one (exp_pos u)).mpr (by linarith)) (by norm_num)
         _ = _ := by ring
  have h₂ : |((j:ℝ)+1) * (H (j+1) u - harmonicPoly (j+1) u)| ≤ ((j:ℝ)+1)*2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (harmonic_error _ hu).trans (by linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hu)])
  calc
    _ = |u * (H j u - harmonicPoly j u) + -(((j:ℝ)+1) * (H (j+1) u - harmonicPoly (j+1) u))| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (by rw [abs_neg]; exact add_le_add h₁ h₂)

/-- Each Mangoldt moment has the same principal term as the harmonic moment. -/
theorem mangoldt_fits (j : ℕ) : Fits j (fun u => moment (fun n => Λ n) j u - basis (j+1) u) := by
  apply (by simpa using invert_all (fun n => Λ n) 1 (log 4 + 4) mangoldt_prefix (j := j))
  · exact Fits.bdd _ (fun _ hu => mangoldt_base hu)
  · exact mangoldt_image_fits

end
end Erdos970.Research.Brun.Edge.Parity.Tower
