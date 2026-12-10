import Submission.E773.WignerLipschitz
import Submission.E773.TorsionKernel

/-! # Nearest-grid rounding of physical Wigner hits

One rounding map on the unit additive circle serves all signals, lags, and branches.
Its distance to the input is exactly `‖P • x‖ / P`, so it is genuinely nearest on
`torsionGrid P` (including ties). At mesh `P ≥ 16*K*N`, even the coarser error
`1/P` costs at most `1/(2*K)` for a normalized, box-supported physical Wigner slice.
-/

namespace E773.RoundHits14

noncomputable section

/-- Take the representative in `[0,1)`, round `P` times it to the nearest integer,
and project the resulting fraction back to the circle. -/
def roundT (P : ℕ) (x : T) : T :=
  ((round ((P : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)) : ℝ) / P : ℝ)

theorem nsmul_roundT {P : ℕ} (hP : 0 < P) (x : T) : P • roundT P x = 0 := by
  rw [roundT, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hP.ne'), AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

theorem roundT_mem_torsionGrid {P : ℕ} (hP : 0 < P) (x : T) : roundT P x ∈ torsionGrid P :=
  (mem_torsionGrid_iff hP).mpr (nsmul_roundT hP x)

private theorem grid_distance_lower {P : ℕ} (hP : 0 < P) (x : T) {y : T} (hy : P • y = 0) :
    ‖P • x‖ / (P : ℝ) ≤ ‖y - x‖ := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hP), mul_comm]
  simpa only [nsmul_sub, hy, zero_sub, norm_neg] using (norm_nsmul_le (a := y - x) (n := P))

/-- Exact quotient distance from `x` to its rounded point. -/
theorem norm_roundT_sub_eq {P : ℕ} (hP : 0 < P) (x : T) :
    ‖roundT P x - x‖ = ‖P • x‖ / (P : ℝ) := by
  refine le_antisymm ?_ (grid_distance_lower hP x (nsmul_roundT hP x))
  let r : ℝ := AddCircle.equivIco (1 : ℝ) 0 x
  let k := round ((P : ℝ) * r)
  have hr : (r : T) = x := AddCircle.coe_equivIco
  have hP' : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  change ‖(((k : ℝ) / P : ℝ) : T) - x‖ ≤ _
  calc
    _ = ‖(((k : ℝ) / P - r : ℝ) : T)‖ := by rw [AddCircle.coe_sub, hr]
    _ ≤ ‖(k : ℝ) / P - r‖ := QuotientAddGroup.norm_mk_le_norm
    _ = |((P : ℝ) * r - k) / P| := by
      rw [Real.norm_eq_abs, sub_div, mul_div_cancel_left₀ _ hP'.ne', abs_sub_comm]
    _ = _ := by
      rw [abs_div, abs_of_pos hP', ← hr, ← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq]

/-- The chosen point minimizes the distance over the *actual* finite torsion grid. -/
theorem roundT_nearest {P : ℕ} (hP : 0 < P) (x : T) {y : T} (hy : y ∈ torsionGrid P) :
    ‖roundT P x - x‖ ≤ ‖y - x‖ := by
  rw [norm_roundT_sub_eq hP]
  exact grid_distance_lower hP x ((mem_torsionGrid_iff hP).mp hy)

theorem roundT_of_nsmul_eq_zero {P : ℕ} (hP : 0 < P) {x : T} (hx : P • x = 0) :
    roundT P x = x := by
  apply sub_eq_zero.mp ∘ norm_eq_zero.mp
  rw [norm_roundT_sub_eq hP, hx, norm_zero, zero_div]

/-- Nearest-point error, including the wrap from the last cell to `0`. -/
theorem roundT_close_half {P : ℕ} (hP : 0 < P) (x : T) :
    ‖roundT P x - x‖ ≤ 1 / (2 * (P : ℝ)) := by
  rw [norm_roundT_sub_eq hP, ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg P)
  simpa only [abs_one] using AddCircle.norm_le_half_period (x := P • x) 1 one_ne_zero

/-- In the normalization used by the synchronization predicate. -/
theorem roundT_close {P : ℕ} (hP : 0 < P) (x : T) : ‖roundT P x - x‖ ≤ 1 / (P : ℝ) := by
  refine (roundT_close_half hP x).trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg P)

/-- Stability of a physical hit at *any* frequency within `1/P`. The lag is arbitrary:
no bound on `h` or pointwise bound on `f` is needed. -/
theorem W_hit_of_close {N K P : ℕ} (hN : 0 < N) (hK : 0 < K) (hP : 16 * K * N ≤ P)
    {f : RF} (hs : supp (box N) f) (h2 : l2sq N f ≤ 1) {h : ℤ} {x y : T}
    (hx : 1 / (K : ℝ) ≤ ‖W N f h x‖) (hxy : ‖y - x‖ ≤ 1 / (P : ℝ)) :
    1 / (2 * (K : ℝ)) ≤ ‖W N f h y‖ := by
  have ppos : 0 < (P : ℝ) := Nat.cast_pos.mpr ((by positivity : 0 < 16 * K * N).trans_le hP)
  have kpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hp' : 16 * (K : ℝ) * N ≤ P := by exact_mod_cast hP
  have herr : ‖W N f h x - W N f h y‖ ≤ 1 / (2 * (K : ℝ)) := calc
    _ ≤ 2 * Real.pi * N * ‖x - y‖ := W_lipschitz hs h2 h x y
    _ ≤ 2 * Real.pi * N * (1 / (P : ℝ)) := by rw [norm_sub_rev x y]; gcongr
    _ ≤ 8 * N / (P : ℝ) := by rw [mul_one_div]; gcongr; linarith [Real.pi_lt_four]
    _ ≤ _ := (div_le_div_iff₀ ppos (by positivity)).mpr (by linarith)
  rw [mul_comm (2 : ℝ), ← div_div] at herr ⊢
  linarith [norm_sub_norm_le (W N f h x) (W N f h y)]

/-- A physical hit survives canonical rounding on the common `P`-grid. -/
theorem W_roundT_hit {N K P : ℕ} (hN : 0 < N) (hK : 0 < K) (hP : 16 * K * N ≤ P)
    {f : RF} (hs : supp (box N) f) (h2 : l2sq N f ≤ 1) {h : ℤ} {x : T}
    (hx : 1 / (K : ℝ) ≤ ‖W N f h x‖) : 1 / (2 * (K : ℝ)) ≤ ‖W N f h (roundT P x)‖ :=
  W_hit_of_close hN hK hP hs h2 hx (roundT_close ((by positivity : 0 < 16 * K * N).trans_le hP) x)

/-- Witness form for an arbitrary common mesh; take `P := 16*K*N` and `hP := le_rfl`
for the fixed mesh. -/
theorem exists_grid_hit {N K P : ℕ} (hN : 0 < N) (hK : 0 < K) (hP : 16 * K * N ≤ P)
    {f : RF} (hs : supp (box N) f) (h2 : l2sq N f ≤ 1) {h : ℤ} {x : T}
    (hx : 1 / (K : ℝ) ≤ ‖W N f h x‖) :
    ∃ y : T, P • y = 0 ∧ ‖y - x‖ ≤ 1 / (P : ℝ) ∧ 1 / (2 * (K : ℝ)) ≤ ‖W N f h y‖ := by
  have hp := (by positivity : 0 < 16 * K * N).trans_le hP
  exact ⟨roundT P x, nsmul_roundT hp x, roundT_close hp x, W_roundT_hit hN hK hP hs h2 hx⟩

/- Physical sign changes

Change signs on the continuous hits *before* applying the common rounding map.
This does not require an odd tie-breaking rule for `roundT`.
-/

open scoped ComplexConjugate

/-- For a real signal, changing only the frequency sign conjugates the Wigner value. -/
theorem W_neg_frequency (N : ℕ) (f : RF) (h : ℤ) (x : T) :
    W N f h (-x) = conj (W N f h x) := by
  simp only [W, zsmul_neg, TorsionKernel.e_neg, map_div₀, map_sum, map_mul,
    Complex.conj_ofReal, map_natCast]

theorem norm_W_neg_frequency (N : ℕ) (f : RF) (h : ℤ) (x : T) :
    ‖W N f h (-x)‖ = ‖W N f h x‖ := by rw [W_neg_frequency, RCLike.norm_conj]

/-- Reflection of the physical input, not of the chosen grid point. -/
def reflect (f : RF) : RF := fun n => f (-n)

theorem neg_mem_box_iff {N : ℕ} {n : ℤ} : -n ∈ box N ↔ n ∈ box N := by
  simp only [box, Finset.mem_Icc]; omega

theorem supp_reflect {N : ℕ} {f : RF} (hs : supp (box N) f) : supp (box N) (reflect f) :=
  fun n hn => hs (-n) (fun hm => hn (neg_mem_box_iff.mp hm))

/-- Input supported on the positive interval may first be placed in the symmetric box. -/
theorem supp_box_of_pos {N : ℕ} {f : RF} (hs : supp (pos N) f) : supp (box N) f := by
  intro n hn
  apply hs n
  intro hpos
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hpos
  exact hn (Finset.mem_Icc.mpr ⟨by omega, hu⟩)

private theorem sum_box_neg {A : Type*} [AddCommMonoid A] (N : ℕ) (g : ℤ → A) :
    ∑ n ∈ box N, g (-n) = ∑ n ∈ box N, g n :=
  Finset.sum_equiv (Equiv.neg ℤ) (fun _ => neg_mem_box_iff.symm) (fun _ _ => rfl)

theorem l2sq_reflect (N : ℕ) (f : RF) : l2sq N (reflect f) = l2sq N f :=
  congrArg (fun a : ℝ => a / N) (sum_box_neg N (fun n => (f n)^2))

/-- Reindexing the symmetric box negates both the lag and frequency exactly,
with no support, normalization or positivity hypothesis. -/
theorem W_reflect (N : ℕ) (f : RF) (h : ℤ) (x : T) :
    W N (reflect f) h x = W N f (-h) (-x) := by
  unfold W
  apply congrArg (· / (N : ℂ))
  apply Finset.sum_equiv (Equiv.neg ℤ) (fun _ => neg_mem_box_iff.symm)
  intro n _
  simp only [reflect, Equiv.neg_apply, neg_neg, Int.neg_add, neg_zsmul, zsmul_neg]

theorem norm_W_reflect (N : ℕ) (f : RF) (h : ℤ) (x : T) :
    ‖W N (reflect f) h x‖ = ‖W N f (-h) x‖ := by rw [W_reflect, norm_W_neg_frequency]

end
end E773.RoundHits14
