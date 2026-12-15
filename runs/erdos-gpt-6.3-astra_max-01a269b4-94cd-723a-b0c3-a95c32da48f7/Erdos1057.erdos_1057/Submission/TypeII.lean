import Submission.LabelSupport

/-!
# Reduction to Type II with rough labels

This version specifies only size, support and normalization of the labels
in addition to one bilinear estimate. In particular, the proof of the Type I
estimates is uniform over the admissible weights.
-/

namespace Erdos1057
open Finset Filter
open scoped Topology

/-- Size and support are part of `FactorLabels`. The weights can be signed. -/
def HasTypeII (a l k n : ℕ) : Prop :=
  let X := n^(20*l)
  let U := n^l
  ∃ (P : ℕ) (C : ℝ) (v : FactorLabels (U^2) X (n^a) P k C) (w : ℕ → ℝ),
    P^1000 ≤ n ∧ P^100 * (n*v.A*v.J + U^2) ≤ X ∧
    (∀ z, (w z:ℂ) = v.weight z) ∧ TypeII U X w

set_option exponentiation.threshold 1024 in
lemma weight_cap {D X Y P k n z : ℕ} {C : ℝ}
    (v : FactorLabels D X Y P k C) (hp : P^1000 ≤ n)
    (hd : (z-1).divisors.card ^ ((2*k+2)*2) ≤ n)
    {r : ℝ} (hr : (r:ℂ) = v.weight z) :
    10000 * r * Real.log X ≤ (n:ℝ) := by
  have hp1 : 1 ≤ P := (by decide : 1 ≤ 10000).trans v.hP
  have hpl : (10000:ℝ) ≤ P := by exact_mod_cast v.hP
  have hlog : Real.log X ≤ (P:ℝ) := by linarith only [v.hlog]
  have hC : C^2 ≤ P := by
    refine le_trans ?_ v.hmoment
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by
      linarith only [Real.log_natCast_nonneg X]))
  have h := v.pointwise z
  rw [← hr, Complex.norm_real, Real.norm_eq_abs] at h
  let b : ℝ := ((z-1).divisors.card:ℝ)^(2*k+2)
  have hb : 0 ≤ b := by unfold b; positivity
  have hbn : b^2 ≤ (n:ℝ) := by
    unfold b
    rw [← pow_mul]
    exact_mod_cast hd
  have hpn : ((P:ℝ)^3)^2 ≤ (n:ℝ) := by
    rw [← pow_mul]
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr ((Nat.pow_le_pow_right hp1 (by decide : 3*2 ≤ 1000)).trans hp)
  calc
    _ ≤ 10000 * |r| * Real.log X := by gcongr; exact le_abs_self r
    _ ≤ P * ((P:ℝ)*b) * P := by
      have h' : |r| ≤ P*b := h.trans (mul_le_mul_of_nonneg_right hC hb)
      gcongr
    _ = (P:ℝ)^3*b := by ring
    _ ≤ n := by nlinarith only [hpn,hbn,sq_nonneg ((P:ℝ)^3-b)]

theorem product_of_typeII (a l k : ℕ) :
    ∀ᶠ n in atTop, HasTypeII a l k n → HasProductEstimate a l n := by
  filter_upwards [divisor_small (20*l) ((2*k+2)*2), divisor_small (20*l) 1]
    with n hdiv ht
  rintro ⟨P,C,v,w,hp,hAJ,hw,hII⟩
  have ht' : ∀ d : ℕ, d ≤ (n^l)^2 → d.divisors.card ≤ n := fun d hd => by
    simpa using ht d (hd.trans v.hDX)
  refine ⟨w,v.data n ht',hw,?_,?_,v.data_loss n ht' hAJ,hII⟩
  · intro z hz
    exact weight_cap v hp (hdiv _ ((Nat.sub_le z 1).trans (mem_Ioc.mp hz).2)) (hw z)
  · intro z hz hwz
    refine v.smooth (mem_Ioc.mp hz).2 ?_
    rw [← hw]
    exact_mod_cast hwz.ne'

/-- A fixed divisor majorant at each precision suffices. -/
theorem carmichael_of_typeII {a : ℕ} (ha : 1000000 ≤ a)
    (h : ∀ M : ℕ, ∃ l k : ℕ, M ≤ l ∧ ∀ᶠ n in atTop, HasTypeII a l k n) :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  apply carmichael_of_products ha
  intro M
  obtain ⟨l,k,hl,hw⟩ := h M
  exact ⟨l,hl,hw.mp (product_of_typeII a l k)⟩

end Erdos1057
