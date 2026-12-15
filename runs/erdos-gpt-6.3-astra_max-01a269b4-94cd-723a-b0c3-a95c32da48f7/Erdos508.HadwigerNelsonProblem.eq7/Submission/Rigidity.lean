import Submission.Homometry
import Submission.Clip

/-! # Decorrelation forces ordinary regularity

The two scales in the reflection identity are the golden ratio and its
square root. Their combination improves any nontrivial strict bound `M`
on the punctured plane to `M²`.
-/

namespace Erdos508.Average.Radial
open Set Filter Topology
open scoped goldenRatio
noncomputable section
variable {c : ℂ → ℝ}

lemma three_point (h : Radial c) (x y : ℂ) (a : ℝ) (ha : a * a = 1) :
    (c x + a * c y)^2 ≤ 2 * (1 + a * c (x-y)) := by
  let r := -(c x + a * c y)
  have p := h.pd (![0,x,y] : Fin 3 → ℂ) (![r,1,a] : Fin 3 → ℝ)
  simp [Fin.sum_univ_three,r,h.one,h.even] at p
  rw [h.rev y x,ha] at p
  linarith

lemma diff_sq (h : Radial c) (x y : ℂ) : (c x - c y)^2 ≤ 2 * (1 - c (x-y)) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.three_point x y (-1) (by norm_num)

lemma two_chord {u z : ℂ} (hz : z ≠ 0) (hu : ‖u‖ ≤ 2 * ‖z‖) :
    ∃ x y, ‖x‖ = ‖z‖ ∧ ‖y‖ = ‖z‖ ∧ x - y = u := by
  have d : dist 0 (u/z) ≤ 2 := by
    rw [dist_zero_left,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr hu
  obtain ⟨v,a,b⟩ := Erdos508.Parity.unit_inter d
  rw [dist_zero_left] at a
  rw [dist_comm,dist_eq_norm] at b
  exact ⟨v*z,(v-u/z)*z,by rw [norm_mul,a,one_mul],by rw [norm_mul,b,one_mul],
    by rw [sub_mul,div_mul_cancel₀ _ hz,sub_sub_cancel]⟩

lemma small_shift (h : Radial c) {x y z : ℂ} (hz : z ≠ 0) (hd : dist x y ≤ 2 * ‖z‖) :
    (c x - c y)^2 ≤ 4 * (1 - (c z)^2) := by
  rw [dist_eq_norm] at hd
  obtain ⟨r,s,a,b,u⟩ := two_chord hz hd
  have e := h.three_point r s 1 (by norm_num)
  rw [h.by_norm a,h.by_norm b,u] at e
  linarith [h.diff_sq x y]

/-- An almost constant value in absolute value on some nonzero circle
controls increments throughout a disk. -/
theorem cont_of_large (h : Radial c)
    (sup : ∀ δ : ℝ, δ < 1 → ∃ z ≠ 0, δ < |c z|) : Continuous c := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨z,hz,a⟩ := sup (1 - ε^2/8) (by linarith [sq_pos_of_pos he])
  refine ⟨2*‖z‖,mul_pos (by norm_num) (norm_pos_iff.mpr hz),?_⟩
  intro y hy
  rw [Real.dist_eq,← sq_lt_sq₀ (abs_nonneg _) he.le,sq_abs]
  have e := sq_nonneg (1 - |c z|)
  rw [sub_sq,sq_abs] at e
  linarith [h.small_shift hz hy.le]

def flat (c : ℂ → ℝ) := ∀ z, z ≠ 0 → c z = 0

theorem flat_continuousAt (h : flat c) {x : ℂ} (hx : x ≠ 0) : ContinuousAt c x := by
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [isOpen_ne.mem_nhds hx] with z hz using (h z hz).symm

lemma cont_or_gap (h : Radial c) (hn : ¬ Continuous c) :
    ∃ M : ℝ, M < 1 ∧ ∀ z ≠ 0, |c z| ≤ M := by
  by_contra! a
  exact hn (h.cont_of_large a)

lemma golden (h : Radial c) (hc : Spherical c) (hd : Decorrelated c) (z : ℂ) :
    c ((φ:ℂ)*z) * c ((↑(φ⁻¹) : ℂ)*z) = (c z)^3 := by
  have a := h.reflection hc hd (x := φ) (y := φ⁻¹) (t := 1)
    (by rw [mul_inv_cancel₀ Real.goldenRatio_ne_zero,one_pow]) z
  have e : φ - φ⁻¹ = 1 := by
    rw [Real.inv_goldenRatio,sub_neg_eq_add,Real.goldenRatio_add_goldenConj]
  rw [e,Complex.ofReal_one,one_mul] at a
  exact a.trans (by ring)

lemma factor (h : Radial c) (hc : Spherical c) (hd : Decorrelated c)
    {z : ℂ} (hz : c z ≠ 0) :
    |c ((φ:ℂ)*z)| = |c ((↑(Real.sqrt φ) : ℂ)*z)| * |c z| := by
  have a := h.reflection hc hd (x := φ) (y := 1) (t := Real.sqrt φ)
    (by rw [Real.sq_sqrt Real.goldenRatio_pos.le,mul_one]) z
  have e : φ - 1 = φ⁻¹ := by rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]
  rw [e,Complex.ofReal_one,one_mul] at a
  apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [mul_pow,sq_abs,sq_abs,sq_abs]
  apply mul_right_cancel₀ hz
  linear_combination c ((φ:ℂ)*z) * a + c ((↑(Real.sqrt φ) : ℂ)*z)^2 * (h.golden hc hd z)

lemma improve (h : Radial c) (hc : Spherical c) (hd : Decorrelated c) {M : ℝ}
    (b : ∀ z ≠ 0, |c z| ≤ M) (z : ℂ) (hz : z ≠ 0) : |c z| ≤ M * M := by
  by_cases v : c z = 0
  · rw [v,abs_zero]; exact mul_self_nonneg _
  let y := (↑(φ⁻¹) : ℂ) * z
  have a : c y ≠ 0 := by
    intro he
    have g := h.golden hc hd z
    change _ * c y = _ at g
    rw [he,mul_zero] at g
    exact (pow_ne_zero 3 v) g.symm
  have u : (↑φ:ℂ) * y = z := by
    unfold y
    rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ Real.goldenRatio_ne_zero,
      Complex.ofReal_one,one_mul]
  have f := h.factor hc hd a
  rw [u] at f
  have n : y ≠ 0 := right_ne_zero_of_mul (u ▸ hz : (↑φ:ℂ)* y ≠ 0)
  have l : 0 < Real.sqrt φ := Real.sqrt_pos.mpr Real.goldenRatio_pos
  rw [f]
  exact mul_le_mul (b _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr l.ne') n)) (b _ n)
    (abs_nonneg _) ((abs_nonneg _).trans (b y n))

/-- In the decorrelated case the only alternative to a continuous state is
one supported at the origin. -/
theorem rigidity (h : Radial c) (hc : Spherical c) (hd : Decorrelated c) :
    Continuous c ∨ flat c := by
  by_cases cc : Continuous c
  · exact Or.inl cc
  right
  obtain ⟨M,hM,b⟩ := h.cont_or_gap cc
  let A := {r | ∃ z ≠ 0, |c z| = r}
  have b' : BddAbove A := ⟨M, by rintro _ ⟨z,n,rfl⟩; exact b z n⟩
  have n : A.Nonempty := ⟨_,1,one_ne_zero,rfl⟩
  have p (z) (hz : z ≠ 0) : |c z| ≤ sSup A := le_csSup b' ⟨_,hz,rfl⟩
  have a : sSup A < 1 := lt_of_le_of_lt (csSup_le n (by rintro _ ⟨z,n,rfl⟩; exact b z n)) hM
  have q : sSup A ≤ sSup A * sSup A := by
    apply csSup_le n
    rintro _ ⟨z,hz,rfl⟩
    exact h.improve hc hd p z hz
  intro z hz
  by_contra ne
  have v := (abs_pos.mpr ne).trans_le (p z hz)
  exact (mul_lt_of_lt_one_left v a).not_ge q

theorem continuousAt_of_decorrelated (h : Radial c) (hc : Spherical c) (hd : Decorrelated c)
    {x : ℂ} (hx : x ≠ 0) : ContinuousAt c x := by
  rcases h.rigidity hc hd with ct|ct
  · exact ct.continuousAt
  · exact flat_continuousAt ct hx

end
end Erdos508.Average.Radial
