import Submission.Proof.Work32.ModeSupport
import Submission.Proof.Work7.RowPoisson
import Submission.Proof.Work25.PoissonBox

/-! Physical smooth discrepancy on the actual ordered marker pairs. -/

noncomputable section
namespace Physical32
open Finset Real Erdos970.Work25 Smooth7 MarkerBox32 MarkerFold32
open scoped ArithmeticFunction.Moebius FourierTransform SchwartzMap

def sigma (X H : ℝ) (k : Tag) (d : ℕ) : Finset ℤ :=
  (rowModes (H^(1/100 : ℝ)*log X) (X/((d:ℝ)*edge k.1*edge k.2))).erase 0

def mode (A : ℤ) (X : ℕ) (d : ℕ) (h : ℤ) (p q : ℕ) : ℂ :=
  rowMode (𝓕 cw) ((X:ℝ)/((d:ℝ)*p*q)) (-(A:ℝ)/((d:ℝ)*p*q)) h

def offset (A : ℤ) (X d p q : ℕ) : ℝ :=
  Smooth7.rowMass A X (d*p*q) - mass*((X:ℝ)/(d*p*q:ℕ))

def err (A : ℤ) (X : ℕ) (H : ℝ) (I J : Finset ℕ) : ℝ :=
  ∑ p ∈ I, ∑ q ∈ J, ∑ d ∈ products X H (tag p q) with ¬q ∣ d,
    (μ d : ℝ) * offset A X d p q

def CW : ℝ := 4^8 * (2 * rowBound (𝓕 cw) (8+2))

lemma CW_nonneg : 0 ≤ CW := mul_nonneg (by positivity) (mul_nonneg (by norm_num) (rowBound_nonneg ..))

private lemma tail_resize {U : ℝ} (hU : 0 ≤ U) :
    2 * rowBound (𝓕 cw) (8+2) / (1+U/4)^8 ≤ CW / (1+U)^8 := by
  have eq : CW / (4*(1+U/4))^8 = 2*rowBound (𝓕 cw) (8+2)/(1+U/4)^8 := by
    rw [mul_pow, CW, mul_comm (4^8 : ℝ) (2*_)]
    rw [mul_comm (4^8 : ℝ) ((1+U/4)^8)]
    exact mul_div_mul_right _ _ (by norm_num : (4:ℝ)^8 ≠ 0)
  rw [← eq]
  apply div_le_div_of_nonneg_left CW_nonneg (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 8

theorem tau_bound {k : Tag} {d p q : ℕ} {X : ℝ} (hX : 0 ≤ X) (hd : 0 < d)
    (hp : p ∈ Ico (edge k.1) (2*edge k.1)) (hq : q ∈ Ico (edge k.2) (2*edge k.2)) :
    X/((d:ℝ)*edge k.1*edge k.2) ≤ 4*(X/((d:ℝ)*p*q)) := by
  have hp₀ : 0 < p := (edge_pos _).trans_le (mem_Ico.mp hp).1
  have hq₀ : 0 < q := (edge_pos _).trans_le (mem_Ico.mp hq).1
  have ep : 0 < ((edge k.1:ℕ):ℝ) := Nat.cast_pos.mpr (edge_pos _)
  have eq : 0 < ((edge k.2:ℕ):ℝ) := Nat.cast_pos.mpr (edge_pos _)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have pq : ((p:ℝ)*q) ≤ (2*(edge k.1:ℝ))*(2*(edge k.2:ℝ)) := by
    exact_mod_cast Nat.mul_le_mul (mem_Ico.mp hp).2.le (mem_Ico.mp hq).2.le
  calc
    _ = (X*d)*((p:ℝ)*q) := by ring
    _ ≤ (X*d)*((2*(edge k.1:ℝ))*(2*(edge k.2:ℝ))) := by gcongr
    _ = _ := by ring

/-- The discarded physical error, *after* extracting the zero mode from the same
signed finite row. Uniformly controlled on full dyads (hence on their filtered axes). -/
theorem tail_bound {X : ℕ} {H : ℝ} {k : Tag} {d p q : ℕ} (A : ℤ) (hX : 0 < X)
    (hd : 0 < d) (hU : 0 ≤ H^(1/100 : ℝ)*log X)
    (hp : p ∈ Ico (edge k.1) (2*edge k.1)) (hq : q ∈ Ico (edge k.2) (2*edge k.2)) :
    ‖(offset A X d p q : ℂ) - ∑ h ∈ sigma X H k d, mode A X d h p q‖ ≤
      CW/(1+H^(1/100 : ℝ)*log X)^8 := by
  have hp₀ : 0 < p := (edge_pos _).trans_le (mem_Ico.mp hp).1
  have hq₀ : 0 < q := (edge_pos _).trans_le (mem_Ico.mp hq).1
  let τ := (X:ℝ)/((d:ℝ)*edge k.1*edge k.2)
  let U := H^(1/100 : ℝ)*log X
  have posP : 0 < (edge k.1 : ℝ) := Nat.cast_pos.mpr (edge_pos _)
  have posQ : 0 < (edge k.2 : ℝ) := Nat.cast_pos.mpr (edge_pos _)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hn : 0 < d*p*q := by positivity
  have hτ4 : τ ≤ 4*((X:ℝ)/(d*p*q:ℕ)) := by
    simpa only [τ, Nat.cast_mul] using tau_bound (Nat.cast_nonneg X) hd hp hq
  have htail := Smooth7.rowMass_truncated_dyadic_neg A hX hn hU hτ4 8 (rowModes U τ)
    (fun _ hh ↦ (mem_rowModes hτ).mpr hh)
  apply le_trans _ (tail_resize hU)
  simpa only [sigma, mode, offset, Complex.ofReal_sub, Nat.cast_mul, U, τ] using htail

/-- The exact two conclusions required for one *retained*, nonzero mode. The coefficient
`C` is absolute (the Schwartz window is fixed). -/
def ModeBounds (C : ℝ) (A : ℤ) (X : ℕ) (H : ℝ) (I J : Finset ℕ) : Prop :=
  ∀ k ∈ tags I J, ∀ d ∈ products X H k, ∀ h ∈ sigma X H k d,
    |(h:ℝ)| ≤ H^(1/50 : ℝ)*log X ∧ ‖pairSum I J k d (mode A X d h)‖ ≤
      C*(edge k.1:ℝ)*edge k.2*(1/|(h:ℝ)|)*H^(-(1/100):ℝ)*(log X)^(-8:ℝ)

/-- Sum the signed *physical* Möbius remainders, taking absolute values only after the
marker pooling. The zero mode is exactly `mass * X / (d*p*q)`. -/
theorem abs_err_le_of_modes {C H : ℝ} (A : ℤ) (X : ℕ) (I J : Finset ℕ)
    (hX : 0<X) (hL : 1000 ≤ log X) (hH : 1 ≤ H) (hcap : H ≤ (X:ℝ)^(1/1000:ℝ))
    (hI : ∀p∈I, TopBand X p) (hJ : ∀q∈J, LowBand X q) (hC : 0 ≤ C)
    (hb : ModeBounds C A X H I J) :
    |err A X H I J| ≤ 9*(3*C + CW)*X/(log X)^4 := by
  let w (_ : Tag) (d : ℕ) : ℝ := μ d
  let g (_ : Tag) := mode A X
  let e (k : Tag) (d p q : ℕ) := (offset A X d p q : ℂ) - ∑ h ∈ sigma X H k d, mode A X d h p q
  have hX' : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hI' : ∀p∈I, p≠0 := fun p hp ↦ by exact_mod_cast ((rpow_pos_of_pos hX' _).trans_le (hI p hp).1).ne'
  have hJ' : ∀q∈J, q≠0 := fun p hp ↦ by exact_mod_cast ((rpow_pos_of_pos hX' _).trans_le (hJ p hp).1).ne'
  have hw (k) (_ : k ∈ tags I J) (d) (_ : d ∈ products X H k) : ‖w k d‖ ≤ 1 := by
    rw [Real.norm_eq_abs]; dsimp only [w]; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  have hf (k) (hk : k ∈ tags I J) (d) (hd : d ∈ products X H k) (h) (hh : h∈sigma X H k d) :
      h≠0 ∧ |(h:ℝ)| ≤ H^(1/50 : ℝ)*log X := ⟨(mem_erase.mp hh).1, (hb k hk d hd h hh).1⟩
  have ht (k) (_ : k ∈ tags I J) (d) (hd : d ∈ products X H k) p (hp : p ∈ fiber I k.1)
      q (hq : q ∈ clean J k.2 d) : ‖e k d p q‖ ≤ CW/(1+H^(1/100:ℝ)*log X)^8 := by
    exact tail_bound A hX (ModeSupport32.product_pos hd) (by positivity)
      (fiber_subset_Ico hI' _ hp) (fiber_subset_Ico hJ' _ (mem_filter.mp hq).1)
  have hh := MarkerFold32.pair_error_le I J w (sigma X H) (j := 8) (by decide) hX' hL hH hcap
    hI hJ hC CW_nonneg hw hf g e (fun k hk d hd h hmem ↦ (hb k hk d hd h hmem).2) ht
  simp only [e, g, add_sub_cancel] at hh
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simpa only [err, Complex.ofReal_sum, Complex.ofReal_mul, w, Complex.real_smul] using hh

end Physical32
