import Submission.Proof.Short127Period
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! A conductor-explicit comparison between a harmonic character sum and `L(1,χ)`.
Only values on the real axis at and to the right of 1 are used. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter
open scoped Topology
noncomputable section

/-- Exact Abel telescope for a decreasing nonnegative scalar weight. -/
theorem abel_cap {w : ℕ → ℝ} {z : ℕ → ℂ} {B : ℝ} (wpos : ∀ i, 0 ≤ w i)
    (wa : Antitone w) (part : ∀ i, ‖∑ j ∈ range i, z j‖ ≤ B) (n : ℕ) :
    ‖∑ i ∈ range n, w i • z i‖ ≤ w 0 * B := by
  have bp : 0 ≤ B := (norm_nonneg _).trans (part 0)
  rw [sum_range_by_parts]; apply (norm_sub_le ..).trans
  have term (i : ℕ) : ‖(w (i+1)-w i) • ∑ j ∈ range (i+1), z j‖ ≤ (w i-w (i+1))*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (wa i.le_succ)),neg_sub]
    exact mul_le_mul_of_nonneg_left (part _) (sub_nonneg.mpr (wa i.le_succ))
  have h₁ : ‖w (n-1) • ∑ j∈range n,z j‖ ≤ w (n-1)*B := by
    rw [norm_smul,Real.norm_of_nonneg (wpos _)]; exact mul_le_mul_of_nonneg_left (part _) (wpos _)
  have h₂ := norm_sum_le_of_le (range (n-1)) fun (i : ℕ) _ => term i
  have tel : (∑ i∈range (n-1), (w i-w (i+1))*B)=(w 0-w (n-1))*B := by
    rw [← sum_mul]; congr 1
    induction n-1 with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  rw [tel] at h₂; linarith only [h₁,h₂]

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Weight times character on the positive integers. No term at 0. -/
def block (w : ℕ → ℝ) (m n : ℕ) : ℂ := ∑ k ∈ Ioc m n, w k • χ k

theorem block_cap {w : ℕ → ℝ} (hχ : χ ≠ 1) (m n : ℕ)
    (wp : ∀ i ≥ m+1, 0 ≤ w i) (wa : AntitoneOn w (Set.Ici (m+1))) :
    ‖block χ w m n‖ ≤ w (m+1)*(2*q) := by
  let z := fun i : ℕ => χ ((m+1+i:ℕ):ZMod q)
  let W := fun i : ℕ => w (m+1+i)
  have hpart (i : ℕ) : ‖∑ j ∈ range i,z j‖ ≤ 2*q := by
    simpa [z,χ.sum_eq_zero_of_ne_one hχ] using Short127.period_prefix χ χ.norm_le_one (m+1) i
  have h := abel_cap (w:=W) (fun _ => wp _ (by omega))
    (fun a b hab => wa (by simp) (by simp) (by omega)) hpart (n-m)
  have eqn : block χ w m n = ∑ i∈range (n-m), W i • z i := by
    unfold block
    apply sum_nbij' (fun k : ℕ => k-(m+1)) (fun i : ℕ => m+1+i)
    · intro k hk; simp only [mem_Ioc] at hk; exact mem_range.mpr (by omega)
    · intro i hi; simp only [mem_range] at hi; exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro k hk; simp only [mem_Ioc] at hk; omega
    · intro i _; omega
    · intro k hk; dsimp only [W,z]; simp only [mem_Ioc] at hk; rw [show m+1+(k-(m+1))=k by omega]
  rw [eqn]; exact h

def lpartial (s : ℝ) (n : ℕ) : ℂ := block χ (fun k => (k:ℝ)^(-s)) 0 n

theorem lpartial_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (lpartial χ s) atTop (𝓝 (χ.LFunction s)) := by
  have hc : 1<(s:ℂ).re := hs
  rw [χ.LFunction_eq_LSeries hc]
  have lim := (χ.LSeriesSummable_of_one_lt_re hc).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply lim.congr; intro n
  change (∑ k∈range (n+1), LSeries.term _ _ k)=_
  rw [Nat.range_succ_eq_Icc_zero,Icc_eq_cons_Ioc (Nat.zero_le _),sum_cons,LSeries.term_zero,zero_add]
  refine sum_congr rfl fun k hk => ?_
  have kp := (mem_Ioc.mp hk).1
  simp only [LSeries.term_of_ne_zero kp.ne',Complex.real_smul,
    Complex.ofReal_cpow (Nat.cast_nonneg k),Complex.ofReal_natCast,Complex.ofReal_neg,Complex.cpow_neg,div_eq_mul_inv,mul_comm]

private theorem lpartial_sub {s : ℝ} (hs : 1 ≤ s) (hχ : χ ≠ 1) {m n : ℕ} (le : m≤n) :
    ‖lpartial χ s n-lpartial χ s m‖ ≤ (m+1:ℕ) ^ (-s) * (2*(q:ℝ)) := by
  let w := fun k : ℕ => (k:ℝ)^(-s)
  have eqn := sum_Ioc_consecutive (fun k : ℕ => w k • χ k) (Nat.zero_le m) le
  have hab : lpartial χ s n-lpartial χ s m=block χ w m n := by unfold lpartial block; dsimp only [w] at *; rw [← eqn]; abel
  rw [hab]; apply block_cap χ hχ
  · intro _ _; exact rpow_nonneg (Nat.cast_nonneg _) _
  · intro a ha b _ hab; exact rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (show 0<a from lt_of_lt_of_le (Nat.succ_pos _) ha)) (Nat.cast_le.mpr hab) (by linarith)

theorem L_right_error (hχ : χ≠1) {s : ℝ} (hs : 1<s) (m : ℕ) :
    ‖χ.LFunction s - lpartial χ s m‖ ≤ 2*q/(m+1:ℕ) := by
  apply le_of_tendsto ((lpartial_tendsto χ hs).sub_const _).norm
  filter_upwards [eventually_ge_atTop m] with n hn
  refine (lpartial_sub χ hs.le hχ hn).trans ?_
  rw [div_eq_mul_inv,mul_comm (2*(q:ℝ)),←rpow_neg_one]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m+1 by omega)) (by linarith)) (by positivity)

/-- Uniform `O(q/y)` truncation down to `s=1`. This compares with the
continued L-function, not a conditionally summable `tsum` at the endpoint. -/
theorem L_one_error (hχ : χ ≠ 1) (m : ℕ) :
    ‖χ.LFunction 1 - block χ (fun k => (k:ℝ)⁻¹) 0 m‖ ≤ 2*q/(m+1:ℕ) := by
  have cont : ContinuousAt (fun s : ℝ => lpartial χ s m) 1 := by
    unfold lpartial block; apply tendsto_finsetSum; intro k hk
    have hp : (0:ℝ)<k := Nat.cast_pos.mpr (mem_Ioc.mp hk).1
    change ContinuousAt (fun s : ℝ => ((k:ℝ)^(-s)) • χ k) 1
    fun_prop (disch := positivity)
  have lc := (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
  have at1 : ContinuousAt (fun s : ℝ => χ.LFunction s) 1 := by
    have d : ContinuousAt χ.LFunction ((1:ℝ):ℂ) := by simpa using lc
    exact ContinuousAt.comp (g:=χ.LFunction) (f:=Complex.ofReal) d Complex.continuous_ofReal.continuousAt
  have lim := ((at1.sub cont).norm).continuousWithinAt (s:=Set.Ioi 1)
  have bd := le_of_tendsto lim (eventually_mem_nhdsWithin.mono fun _ hs => L_right_error χ hχ hs m)
  simpa [lpartial,Complex.ofReal_one,rpow_neg_one] using bd

end
end Erdos970.Research.SmallAP128
