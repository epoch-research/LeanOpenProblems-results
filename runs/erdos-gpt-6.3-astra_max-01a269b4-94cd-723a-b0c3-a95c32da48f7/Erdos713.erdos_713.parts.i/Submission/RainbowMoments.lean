import Mathlib

/-! Arc weights and moments of the normalized adjacency matrix. -/

open Finset Function Matrix
namespace EP713.Rainbow
noncomputable section
open scoped Classical

variable {V A : Type} [Fintype A] (s : A → V) (r : A → A)

def out (v : V) : Finset A := {a | s a = v}

@[simp] lemma mem_out {a : A} {v : V} : a ∈ out s v ↔ s a = v := by simp [out]

def rootDeg (v : V) : ℝ := Real.sqrt (#(out s v) : ℝ)

def prob (a : A) : ℝ := (#(out s (s a)) : ℝ)⁻¹

def weight (a : A) : ℝ := (rootDeg s (s a))⁻¹ * (rootDeg s (s (r a)))⁻¹

def step (a : A) := Matrix.single (s a) (s (r a)) (weight s r a)

def adj : Matrix V V ℝ := ∑ a, step s r a

lemma rootDeg_sq (v : V) : rootDeg s v ^ 2 = (#(out s v) : ℝ) := by
  exact Real.sq_sqrt (by positivity)

lemma rootDeg_src_pos (a : A) : 0 < rootDeg s (s a) := by
  apply Real.sqrt_pos_of_pos
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨a, (mem_out _).mpr rfl⟩)

lemma prob_nn (a : A) : 0 ≤ prob s a := by unfold prob; positivity

lemma weight_nn (a : A) : 0 ≤ weight s r a := by unfold weight rootDeg; positivity

lemma weight_sq (a : A) : weight s r a ^ 2 = prob s a * prob s (r a) := by
  simp only [weight, mul_pow, inv_pow, rootDeg_sq, prob]

lemma sum_prob (v : V) : ∑ a ∈ out s v, prob s a ≤ 1 := by
  calc
    _ = ∑ _a ∈ out s v, (#(out s v) : ℝ)⁻¹ := by
      apply sum_congr rfl; intro a ha; rw [prob, (mem_out _).mp ha]
    _ ≤ 1 := by
      rw [sum_const, nsmul_eq_mul]
      by_cases h : (#(out s v) : ℝ) = 0
      · simp [h]
      · rw [mul_inv_cancel₀ h]

lemma adj_symm (hr : Involutive r) : (adj s r)ᵀ = adj s r := by
  rw [adj, Matrix.transpose_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (hr.toPerm r) (step s r))
  apply sum_congr rfl; intro a _
  change (step s r a)ᵀ = step s r (r a)
  simp only [step, transpose_single, weight, hr a, mul_comm]

variable [Fintype V]

lemma adj_fixed : adj s r *ᵥ rootDeg s = rootDeg s := by
  funext v
  rw [adj, Matrix.sum_mulVec, Finset.sum_apply]
  calc
    _ = ∑ _a ∈ out s v, (rootDeg s v)⁻¹ := by
      rw [out, sum_filter]
      apply sum_congr rfl; intro a _
      rw [step, single_mulVec, update_apply]
      by_cases h : s a = v
      · rw [if_pos h.symm, if_pos h, weight, mul_assoc,
          inv_mul_cancel₀ (rootDeg_src_pos s (r a)).ne', mul_one, h]
      · rw [if_neg (Ne.symm h), if_neg h]; rfl
    _ = rootDeg s v := by
      rw [sum_const, nsmul_eq_mul, ← rootDeg_sq, sq, mul_assoc]
      by_cases h : rootDeg s v = 0
      · simp [h]
      · rw [mul_inv_cancel₀ h, mul_one]

lemma pow_fixed (k : ℕ) : (adj s r ^ k) *ᵥ rootDeg s = rootDeg s := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, adj_fixed, ih]

/-- Closed walks of length `2*k`, counted with the arc weights. -/
def mom (k : ℕ) : ℝ := (adj s r ^ (2*k)).trace

lemma mom_zero : mom s r 0 = Fintype.card V := by simp [mom]

variable (hr : Involutive r)
include hr

lemma pow_symm (k : ℕ) (u v : V) : (adj s r ^ k) u v = (adj s r ^ k) v u := by
  change (adj s r ^ k)ᵀ v u = _
  rw [transpose_pow, adj_symm s r hr]

lemma trace_pow (k l : ℕ) :
    (adj s r ^ (k+l)).trace = ∑ v, ∑ u, (adj s r ^ k) v u * (adj s r ^ l) v u := by
  rw [pow_add, Matrix.trace]
  apply sum_congr rfl; intro v _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply sum_congr rfl; intro u _
  rw [pow_symm s r hr l u v]

lemma mom_sqsum (k : ℕ) :
    mom s r k = ∑ v, ∑ u, (adj s r ^ k) v u ^ 2 := by
  simp only [mom, two_mul, trace_pow s r hr, sq]

lemma mom_lower [Nonempty A] (k : ℕ) : 1 ≤ mom s r k := by
  have hpos : 0 < ∑ u, rootDeg s u ^ 2 := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact sum_pos' (fun u _ => sq_nonneg _) ⟨s a, mem_univ _, pow_pos (rootDeg_src_pos s a) _⟩
  apply le_of_mul_le_mul_right _ hpos
  rw [one_mul, mom_sqsum s r hr, Finset.sum_mul]
  apply sum_le_sum; intro v _
  have he : ∑ u, (adj s r ^ k) v u * rootDeg s u = rootDeg s v :=
    congrFun (pow_fixed s r k) v
  rw [← he]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

lemma mom_logconvex (k : ℕ) :
    mom s r (k+1) ^ 2 ≤ mom s r k * mom s r (k+2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
    (fun vu => (adj s r ^ k) vu.1 vu.2) (fun vu => (adj s r ^ (k+2)) vu.1 vu.2)
  simp only [Fintype.sum_prod_type] at h
  rw [mom_sqsum s r hr k, mom_sqsum s r hr (k+2), mom, show 2*(k+1) = k+(k+2) by omega,
    trace_pow s r hr]
  exact h

variable [Nonempty A]

/-- A bound on the last ratio propagates backwards by log-convexity. -/
lemma mom_ratio {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (hlast : mom s r (k+1) ≤ c * mom s r k) :
    mom s r (k+1) ≤ c^(k+1) * Fintype.card V := by
  induction k with
  | zero => simpa [mom_zero] using hlast
  | succ k ih =>
    have hk := (zero_lt_one.trans_le (mom_lower s r hr k))
    have hk1 := (zero_lt_one.trans_le (mom_lower s r hr (k+1)))
    have hprev : mom s r (k+1) ≤ c * mom s r k := by
      apply le_of_mul_le_mul_right _ hk1
      calc
        _ = mom s r (k+1) ^ 2 := (sq _).symm
        _ ≤ _ := mom_logconvex s r hr k
        _ ≤ mom s r k * (c * mom s r (k+1)) := mul_le_mul_of_nonneg_left hlast hk.le
        _ = _ := by ring
    rw [pow_succ', mul_assoc]
    exact hlast.trans (mul_le_mul_of_nonneg_left (ih hprev) hc)

/-- The lower estimate obtained by rooting a conflict by rotation and the
    upper estimate from Cauchy–Schwarz are incompatible. -/
lemma moment_contradiction {m b : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hsmall : (100 * (m : ℝ)^4 * (b+1 : ℝ)^2 * ε)^m * Fintype.card V < 1)
    {B : ℝ} (hlo : mom s r m ≤ (↑(2*m) : ℝ) * B)
    (hhi : B^2 ≤ (m * (b : ℝ) * ε * mom s r m) * mom s r (m-1)) : False := by
  let c := 100 * (m : ℝ)^4 * (b+1 : ℝ)^2 * ε
  have hC : (↑(2*m) : ℝ)^2 * (m * (b : ℝ) * ε) ≤ c := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hb' : (b : ℝ) ≤ (b+1 : ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) b]
    calc
      _ = 4 * (m : ℝ)^3 * b * ε := by push_cast; ring
      _ ≤ c := by unfold c; gcongr <;> norm_num
  have hpos := zero_lt_one.trans_le (mom_lower s r hr m)
  have hlast : mom s r m ≤ c * mom s r (m-1) := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = mom s r m ^ 2 := (sq _).symm
      _ ≤ ((↑(2*m) : ℝ) * B)^2 := pow_le_pow_left₀ hpos.le hlo _
      _ = (↑(2*m) : ℝ)^2 * B^2 := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hhi (sq_nonneg _)
      _ = (↑(2*m) : ℝ)^2 * (m * (b : ℝ) * ε) * mom s r (m-1) * mom s r m := by ring
      _ ≤ _ := by
        have := mom_lower s r hr (m-1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by linarith)) hpos.le
  have h := mom_ratio s r hr (c := c) (by unfold c; positivity) (m-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  exact (not_lt_of_ge ((mom_lower s r hr m).trans (h hlast))) hsmall

end
end EP713.Rainbow
