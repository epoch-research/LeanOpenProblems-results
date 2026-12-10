import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-!
# A finite count-to-angle implication for the affine rank

The input `CountBound` is a hypothesis about one segment. No density, separation,
generic-position, or eight-ray propagation result is assumed under another name.
The two endpoint tests are both strict, including when a line contains an endpoint.
-/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace EightRayAngle5

abbrev E := EuclideanSpace ℝ (Fin 2)
variable {ι : Type*}

/-- Signed graphical height with slope `m`, before subtracting the intercept. -/
def height (m : ℝ) (x : E) : ℝ := x 1 - m * x 0

/-- Weighted, upward-oriented normal. -/
def normal (m q : ℝ) : E := q • (!₂[-m, 1] : E)

/-- Strict scalar half-plane indicator. -/
def flag (m b : ℝ) (x : E) : ℝ := if b < height m x then 1 else 0

/-- The unnormalized finite rank: `q` weights the normals, not the endpoint tests. -/
def rank (A : Finset ι) (m b q : ι → ℝ) (x : E) : E :=
  ∑ i ∈ A, flag (m i) (b i) x • normal (m i) (q i)

/-- `d m w = u[1] - m*u[0]` for `u = ‖w‖⁻¹ • w`. -/
def d (m : ℝ) (w : E) : ℝ := height m (NormedSpace.normalize w)

/-- Labels in `A` whose strict tests differ at `0` and `w`. -/
def changes (A : Finset ι) (m b : ι → ℝ) (w : E) : Finset ι :=
  A.filter fun i => flag (m i) (b i) w ≠ flag (m i) (b i) 0

/-- Transverse changes, using the graphical scalar `d` (without the weight). -/
def transverse (A : Finset ι) (m b : ι → ℝ) (w : E) (η : ℝ) : Finset ι :=
  (changes A m b w).filter fun i => η ≤ |d (m i) w|

def CountBound (A : Finset ι) (m b : ι → ℝ) (w : E) (η K L : ℝ) : Prop :=
  ((changes A m b w).card : ℝ) ≤ K * (transverse A m b w η).card + L

/-- A positive cap on the Euclidean size of one weighted normal. -/
def cap (C M : ℝ) : ℝ := (1 + |C|) * (1 + |M|)

def delta (c C M η K : ℝ) : ℝ := c * η / (cap C M * (K + 1))

def offset (C M L : ℝ) : ℝ := cap C M * L + 1

theorem cap_pos (C M : ℝ) : 0 < cap C M := by unfold cap; positivity

theorem delta_pos {c C M η K : ℝ} (hc : 0 < c) (hη : 0 < η) (hK : 0 ≤ K) :
    0 < delta c C M η K := by unfold delta; have := cap_pos C M; positivity

theorem offset_pos {C M L : ℝ} (hL : 0 ≤ L) : 0 < offset C M L := by
  unfold offset; have := cap_pos C M; positivity

@[simp] theorem height_zero (m : ℝ) : height m 0 = 0 := by simp [height]

/-- Half-open slab description, for importing a count proved directly with inequalities. -/
theorem mem_changes_iff (A : Finset ι) (m b : ι → ℝ) (w : E) (i : ι) :
    i ∈ changes A m b w ↔ i ∈ A ∧
      ((0 ≤ b i ∧ b i < height (m i) w) ∨ (b i < 0 ∧ height (m i) w ≤ b i)) := by
  by_cases h₀ : b i < 0 <;> by_cases hw : b i < height (m i) w <;>
    simp [changes, flag, ← not_lt, h₀, hw]

theorem mem_transverse_iff (A : Finset ι) (m b : ι → ℝ) (w : E) (η : ℝ) (i : ι) :
    i ∈ transverse A m b w η ↔ i ∈ changes A m b w ∧ η ≤ |d (m i) w| := Finset.mem_filter

theorem height_smul (m r : ℝ) (w : E) : height m (r • w) = r * height m w := by
  simp [height, smul_eq_mul]; ring

theorem height_eq_norm_mul_d (m : ℝ) (w : E) : height m w = ‖w‖ * d m w := by
  rw [d, ← height_smul, NormedSpace.norm_smul_normalize]

theorem inner_normal (m q : ℝ) (w : E) : ⟪normal m q, w⟫_ℝ = q * height m w := by
  simp [normal, height, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem norm_graphNormal (m : ℝ) : ‖(!₂[-m, 1] : E)‖ = Real.sqrt (1 + m ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

theorem norm_normal_le {m q M C : ℝ} (hq : 0 ≤ q) (hqC : q ≤ C) (hm : |m| ≤ M) :
    ‖normal m q‖ ≤ cap C M := by
  rw [normal, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq, norm_graphNormal, cap]
  have hs : Real.sqrt (1 + m ^ 2) ≤ 1 + |m| := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs m, abs_nonneg m]
  exact mul_le_mul (show q ≤ 1 + |C| by linarith [le_abs_self C])
    (hs.trans (by linarith [le_abs_self M])) (Real.sqrt_nonneg _) (by positivity)

private def jump (m b q : ℝ) (w : E) : E :=
  (flag m b w - flag m b 0) • normal m q

private theorem rank_sub (A : Finset ι) (m b q : ι → ℝ) (w : E) :
    rank A m b q w - rank A m b q 0 = ∑ i ∈ changes A m b w, jump (m i) (b i) (q i) w := by
  classical
  rw [rank, rank, ← Finset.sum_sub_distrib, changes, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : flag (m i) (b i) w = flag (m i) (b i) 0 <;> simp [h, jump, sub_smul]

/-- A strict change always has the sign of the height displacement. -/
private theorem flag_sign (m b : ℝ) (w : E) (h : flag m b w ≠ flag m b 0) :
    (flag m b w - flag m b 0) * height m w = |height m w| := by
  by_cases hw : b < height m w <;> by_cases h₀ : b < 0
  · simp [flag, hw, h₀] at h
  · simp [flag, hw, h₀, abs_of_pos (lt_of_le_of_lt (le_of_not_gt h₀) hw)]
  · simp [flag, hw, h₀, abs_of_neg (lt_of_le_of_lt (le_of_not_gt hw) h₀)]
  · simp [flag, hw, h₀] at h

/-- Exact signed-work identity; ties at either endpoint need no error term. -/
theorem rank_inner_eq (A : Finset ι) (m b q : ι → ℝ) (w : E) :
    ⟪rank A m b q w - rank A m b q 0, w⟫_ℝ =
      ‖w‖ * ∑ i ∈ changes A m b w, q i * |d (m i) w| := by
  classical
  rw [rank_sub, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨_, h⟩ := Finset.mem_filter.mp hi
  rw [jump, real_inner_smul_left, inner_normal, mul_left_comm, flag_sign _ _ _ h,
    height_eq_norm_mul_d, abs_mul, abs_of_nonneg (norm_nonneg w)]
  ring

/-- Total displacement has size at most the normal cap times the number of changes. -/
theorem rank_norm_le (A : Finset ι) (m b q : ι → ℝ) (w : E) {C M : ℝ}
    (hq : ∀ i ∈ A, 0 ≤ q i ∧ q i ≤ C) (hm : ∀ i ∈ A, |m i| ≤ M) :
    ‖rank A m b q w - rank A m b q 0‖ ≤ cap C M * (changes A m b w).card := by
  classical
  rw [rank_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ changes A m b w, cap C M := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hA := (Finset.mem_filter.mp hi).1
      have hflag : |flag (m i) (b i) w - flag (m i) (b i) 0| ≤ 1 := by
        unfold flag; split_ifs <;> norm_num
      rw [jump, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hflag (norm_nonneg _)).trans
        (by simpa using norm_normal_le (hq i hA).1 (hq i hA).2 (hm i hA))
    _ = _ := by simp [mul_comm]

/-- Every transverse change contributes at least `c*η` in the unit-ray direction. -/
theorem transverse_le_sum (A : Finset ι) (m b q : ι → ℝ) (w : E) {c η : ℝ}
    (hc : 0 ≤ c) (hq : ∀ i ∈ A, c ≤ q i) :
    c * η * (transverse A m b w η).card ≤ ∑ i ∈ changes A m b w, q i * |d (m i) w| := by
  classical
  calc
    _ = ∑ _i ∈ transverse A m b w η, c * η := by simp [mul_comm]
    _ ≤ ∑ i ∈ transverse A m b w η, q i * |d (m i) w| := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi', hd⟩ := Finset.mem_filter.mp hi
      exact (mul_le_mul_of_nonneg_left hd hc).trans
        (mul_le_mul_of_nonneg_right (hq i (Finset.mem_filter.mp hi').1) (abs_nonneg _))
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => ?_
      exact mul_nonneg (hc.trans (hq i (Finset.mem_filter.mp hi).1)) (abs_nonneg _)

/-- **Finite count to Euclidean angle.** For `K,L ≥ 0`, both constants on the left
are strictly positive (`delta_pos`, `offset_pos`). The inequality itself also holds
at `w = 0` and does not need the sign of `L`. -/
theorem rank_angle (A : Finset ι) (m b q : ι → ℝ) (w : E) {c C M η K L : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hK : 0 ≤ K)
    (hq : ∀ i ∈ A, c ≤ q i ∧ q i ≤ C) (hm : ∀ i ∈ A, |m i| ≤ M)
    (hcount : CountBound A m b w η K L) :
    delta c C M η K * ‖w‖ * (‖rank A m b q w - rank A m b q 0‖ - offset C M L) ≤
      ⟪rank A m b q w - rank A m b q 0, w⟫_ℝ := by
  let B := cap C M
  let D := delta c C M η K
  let N := ‖rank A m b q w - rank A m b q 0‖
  let T : ℝ := (transverse A m b w η).card
  have hB : 0 < B := cap_pos C M
  have hD : 0 < D := delta_pos hc hη hK
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hn : N ≤ B * (K * T + L) :=
    (rank_norm_le A m b q w (fun i hi => ⟨hc.le.trans (hq i hi).1, (hq i hi).2⟩) hm).trans
      (mul_le_mul_of_nonneg_left hcount hB.le)
  have hN : N - offset C M L ≤ B * (K + 1) * T := by
    change N - (B * L + 1) ≤ _; nlinarith only [hn, mul_nonneg hB.le hT]
  have hscale : D * (B * (K + 1)) = c * η :=
    div_mul_cancel₀ _ (mul_pos hB (by positivity : 0 < K + 1)).ne'
  rw [rank_inner_eq]
  calc
    D * ‖w‖ * (N - offset C M L) = ‖w‖ * (D * (N - offset C M L)) := by ring
    _ ≤ ‖w‖ * (D * (B * (K + 1) * T)) := by gcongr
    _ = ‖w‖ * (c * η * T) := by rw [← mul_assoc D, hscale]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (transverse_le_sum A m b q w hc.le (fun i hi => (hq i hi).1)) (norm_nonneg w)

/-- The additive rank offset after perturbing both endpoints. -/
def errorOffset (δ K0 E0 E1 : ℝ) : ℝ := K0 + (E0 + E1) + (E0 + E1) / δ

theorem errorOffset_pos {δ K0 E0 E1 : ℝ} (hδ : 0 < δ) (hK0 : 0 < K0)
    (h0 : 0 ≤ E0) (h1 : 0 ≤ E1) : 0 < errorOffset δ K0 E0 E1 := by unfold errorOffset; positivity

/-- Stability of a secant estimate in any real inner product space. The perturbed
vectors `a,z` need not be ranks or lie in the span of any chosen normals. -/
theorem angle_of_endpoint_errors {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x₀ x₁ a z w : V} {δ K0 E0 E1 : ℝ} (hδ : 0 < δ)
    (hangle : δ * ‖w‖ * (‖x₁ - x₀‖ - K0) ≤ ⟪x₁ - x₀, w⟫_ℝ)
    (ha : ‖a - x₀‖ ≤ E0) (hz : ‖z - x₁‖ ≤ E1) :
    δ * ‖w‖ * (‖z - a‖ - errorOffset δ K0 E0 E1) ≤ ⟪z - a, w⟫_ℝ := by
  let e := (z - a) - (x₁ - x₀)
  have he : ‖e‖ ≤ E0 + E1 := by
    have heq : e = (z - x₁) - (a - x₀) := by dsimp [e]; abel
    rw [heq]; linarith only [norm_sub_le (z - x₁) (a - x₀), ha, hz]
  have hn := (norm_sub_norm_le (z - a) (x₁ - x₀)).trans he
  have hi := neg_le_of_abs_le ((abs_real_inner_le_norm e w).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg w)))
  have hN : δ * ‖w‖ * (‖z - a‖ - (E0 + E1) - K0) ≤ δ * ‖w‖ * (‖x₁ - x₀‖ - K0) :=
    mul_le_mul_of_nonneg_left (by linarith only [hn]) (by positivity)
  calc
    _ = δ * ‖w‖ * (‖z - a‖ - (E0 + E1) - K0) - (E0 + E1) * ‖w‖ := by
      unfold errorOffset; field_simp [hδ.ne']; ring
    _ ≤ ⟪x₁ - x₀, w⟫_ℝ + ⟪e, w⟫_ℝ := by linarith only [hN, hangle, hi]
    _ = _ := by rw [← inner_add_left]; congr 1; dsimp [e]; abel

/-- Affine-rank specialization with independently perturbed endpoint vectors. -/
theorem rank_angle_errors (A : Finset ι) (m b q : ι → ℝ) (w a z : E)
    {c C M η K L E0 E1 : ℝ} (hc : 0 < c) (hη : 0 < η) (hK : 0 ≤ K)
    (hq : ∀ i ∈ A, c ≤ q i ∧ q i ≤ C) (hm : ∀ i ∈ A, |m i| ≤ M)
    (hcount : CountBound A m b w η K L)
    (ha : ‖a - rank A m b q 0‖ ≤ E0) (hz : ‖z - rank A m b q w‖ ≤ E1) :
    delta c C M η K * ‖w‖ * (‖z - a‖ - errorOffset (delta c C M η K) (offset C M L) E0 E1) ≤
      ⟪z - a, w⟫_ℝ :=
  angle_of_endpoint_errors (delta_pos hc hη hK) (rank_angle A m b q w hc hη hK hq hm hcount) ha hz

/-- **Large rank distances**, measured by the actual, possibly perturbed `‖z-a‖`.
The threshold is independent of `w`, the intercepts, the label set, and its size. -/
theorem rank_angle_large (A : Finset ι) (m b q : ι → ℝ) (w a z : E)
    {c C M η K L E0 E1 : ℝ} (hc : 0 < c) (hη : 0 < η) (hK : 0 ≤ K)
    (hq : ∀ i ∈ A, c ≤ q i ∧ q i ≤ C) (hm : ∀ i ∈ A, |m i| ≤ M)
    (hcount : CountBound A m b w η K L)
    (ha : ‖a - rank A m b q 0‖ ≤ E0) (hz : ‖z - rank A m b q w‖ ≤ E1)
    (hfar : 2 * errorOffset (delta c C M η K) (offset C M L) E0 E1 ≤ ‖z - a‖) :
    (delta c C M η K / 2) * ‖w‖ * ‖z - a‖ ≤ ⟪z - a, w⟫_ℝ := by
  have hδ : 0 < delta c C M η K := delta_pos hc hη hK
  refine le_trans ?_ (rank_angle_errors A m b q w a z hc hη hK hq hm hcount ha hz)
  calc
    _ = (delta c C M η K * ‖w‖) * (‖z - a‖ / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hfar]) (by positivity)

/-- Common unit-normal convention: `normal m (unitWeight m)` has norm one. -/
def unitWeight (m : ℝ) : ℝ := 1 / Real.sqrt (1 + m ^ 2)

theorem unitWeight_pos (m : ℝ) : 0 < unitWeight m := by unfold unitWeight; positivity

theorem continuous_unitWeight : Continuous unitWeight := by
  unfold unitWeight; fun_prop (disch := intro x; positivity)

theorem norm_unitNormal (m : ℝ) : ‖normal m (unitWeight m)‖ = 1 := by
  rw [normal, norm_smul, Real.norm_eq_abs, abs_of_pos (unitWeight_pos m), norm_graphNormal,
    unitWeight, div_mul_cancel₀ _ (by positivity)]

theorem unitWeight_bounds {m M : ℝ} (hm : |m| ≤ M) : unitWeight M ≤ unitWeight m ∧ unitWeight m ≤ 1 := by
  unfold unitWeight
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt; nlinarith only [mul_self_le_mul_self (abs_nonneg m) hm, sq_abs m]
  · apply (div_le_iff₀ (by positivity)).mpr
    simpa using (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg m]) : 1 ≤ Real.sqrt (1 + m ^ 2))

/-- Instantiation with actual Euclidean unit normals. -/
theorem rank_angle_unit (A : Finset ι) (m b : ι → ℝ) (w : E) {M η K L : ℝ}
    (hη : 0 < η) (hK : 0 ≤ K) (hm : ∀ i ∈ A, |m i| ≤ M) (hcount : CountBound A m b w η K L) :
    let F := rank A m b (fun i => unitWeight (m i))
    delta (unitWeight M) 1 M η K * ‖w‖ * (‖F w - F 0‖ - offset 1 M L) ≤ ⟪F w - F 0, w⟫_ℝ :=
  rank_angle A m b _ w (unitWeight_pos M) hη hK (fun i hi => unitWeight_bounds (hm i hi)) hm hcount

end EightRayAngle5

#print axioms EightRayAngle5.rank_inner_eq
#print axioms EightRayAngle5.rank_angle
#print axioms EightRayAngle5.angle_of_endpoint_errors
#print axioms EightRayAngle5.rank_angle_errors
#print axioms EightRayAngle5.rank_angle_large
#print axioms EightRayAngle5.continuous_unitWeight
#print axioms EightRayAngle5.rank_angle_unit
