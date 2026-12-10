import Submission.CapClip

/-! # Sequence bookkeeping for extracting near-extremal bases

Orders need only tend to infinity, not be strictly increasing. All the size and edge
estimates can be eventual, and the final edge hypothesis is deliberately one-sided.
-/

open Filter
open scoped Topology

namespace E713.Endgame

/-- A single error schedule works on the *whole* sequence, rather than on a
subsequence. `P i 1` handles any finite initial segment before the estimates apply. -/
theorem diagonal_error {P : ℕ → ℝ → Prop} (hinit : ∀ i, P i 1)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ i in atTop, P i ε) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ i, 0 < η i ∧ P i (η i) := by
  classical
  let err := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)
  have ep (k : ℕ) : 0 < err k := by dsimp [err]; positivity
  have good (k : ℕ) : ∀ᶠ i in atTop, P i (err k) := by
    cases k with
    | zero => exact Eventually.of_forall fun i ↦ by simpa [err] using hinit i
    | succ k => exact h _ (ep _) (by dsimp [err]; rw [div_lt_one (by positivity)]; simp; positivity)
  let s := fun i ↦ (Finset.range (i+1)).filter fun k ↦ P i (err k)
  have hs (i : ℕ) : (s i).Nonempty := ⟨0, by simpa [s, err] using hinit i⟩
  let j := fun i ↦ (s i).max' (hs i)
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k, good k] with i hi hg
    exact (s i).le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr hi, hg⟩)
  exact ⟨err ∘ j, tendsto_one_div_add_atTop_nhds_zero_nat.comp hj,
    fun i ↦ ⟨ep _, (Finset.mem_filter.mp ((s i).max'_mem (hs i))).2⟩⟩

/-- Multiplication-form block bounds imply both cofinality of the base order and the
correct relative asymptotic, with no a priori positivity of the individual orders. -/
theorem block_size_squeeze {b : ℕ} (hb : 0 < b) {m n : ℕ → ℕ} {η : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hlo : ∀ᶠ i in atTop, (1 - η i) * (n i : ℝ) ≤ (b : ℝ) * (m i : ℝ))
    (hhi : ∀ᶠ i in atTop, b * m i ≤ n i) :
    Tendsto m atTop atTop ∧ Tendsto (fun i ↦ (m i : ℝ) / ((n i : ℝ) / b)) atTop (𝓝 1) := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hr : Tendsto (fun i ↦ (m i : ℝ) / ((n i : ℝ) / b)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun i ↦ 1 - η i)
      (h := fun _ ↦ (1 : ℝ)) (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hη)
      tendsto_const_nhds
    · filter_upwards [hlo, hn.eventually_gt_atTop 0] with i hl hi
      rw [div_div_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hi), mul_comm (m i : ℝ)]
      exact hl
    · filter_upwards [hhi, hn.eventually_gt_atTop 0] with i hu hi
      rw [div_div_eq_mul_div, div_le_one (Nat.cast_pos.mpr hi), mul_comm (m i : ℝ)]
      exact_mod_cast hu
  exact ⟨tendsto_natCast_atTop_iff.mp (Tendsto.num (Tendsto.atTop_div_const hb'
    (tendsto_natCast_atTop_atTop.comp hn)) one_pos hr), hr⟩

/-- Symmetric relative comparisons suffice for a ratio limit. This works equally
for orders, target degrees, or powers supplied in the opposite orientation. -/
theorem ratio_one_of_mutual_lower {x y η : ℕ → ℝ} (hy : ∀ᶠ i in atTop, 0 < y i)
    (hη : Tendsto η atTop (𝓝 0)) (hxy : ∀ᶠ i in atTop, (1 - η i) * y i ≤ x i)
    (hyx : ∀ᶠ i in atTop, (1 - η i) * x i ≤ y i) :
    Tendsto (fun i ↦ x i / y i) atTop (𝓝 1) := by
  have hl : Tendsto (fun i ↦ 1 - η i) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hη
  have hu : Tendsto (fun i ↦ 1 / (1 - η i)) atTop (𝓝 1) := by
    simpa only [div_one] using! (tendsto_const_nhds (x := (1 : ℝ))).div hl one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hy, hxy] with i hp hi using (le_div_iff₀ hp).mpr hi
  · filter_upwards [hy, hyx, hl.eventually_const_lt one_pos] with i hp hi hδ
    rw [div_le_div_iff₀ hp hδ, one_mul, mul_comm]; exact hi

/-- Transfer a scale measured using `√m` to `√t` if `m/t → 1`. -/
theorem sqrt_scale_transfer {m t p : ℕ → ℝ} (hm : ∀ᶠ i in atTop, 0 < m i)
    (hr : Tendsto (fun i ↦ m i / t i) atTop (𝓝 1))
    (hp : Tendsto (fun i ↦ Real.sqrt (m i) / p i) atTop (𝓝 1)) :
    Tendsto (fun i ↦ Real.sqrt (t i) / p i) atTop (𝓝 1) := by
  have hs : Tendsto (fun i ↦ Real.sqrt (m i / t i)) atTop (𝓝 1) := by simpa using hr.sqrt
  have h := hp.div hs one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hm] with i hi
  change Real.sqrt (m i) / p i / Real.sqrt (m i / t i) = _
  rw [Real.sqrt_div hi.le, div_div_div_cancel_left' _ _ (Real.sqrt_pos.mpr hi).ne']

/-- `2e ≥ (1-o(1)) m√m`, with no upper bound implicit in the notation. -/
def LowerDense (m e : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (1 - ε) * CapClip.rate (m i) ≤ 2 * (e i : ℝ)

theorem lowerDense_of_error {m e : ℕ → ℕ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, (1 - η i) * CapClip.rate (m i) ≤ 2 * (e i : ℝ)) : LowerDense m e := by
  intro ε hε
  filter_upwards [h, hη.eventually_lt_const hε] with i he hi
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hi.le _) (CapClip.rate_nonneg _)).trans he

/-- Deleting at most `K` unordered edges per base vertex preserves the limiting
lower coefficient. The error in twice the edge count is `2K/√m`, not `K/m`. -/
theorem LowerDense.of_linear_loss {m e f : ℕ → ℕ} {K : ℕ} (h : LowerDense m e)
    (hm : Tendsto m atTop atTop) (hloss : ∀ᶠ i in atTop, e i ≤ f i + K * m i) : LowerDense m f := by
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have ht : Tendsto (fun i ↦ Real.sqrt (m i : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [h _ hhalf, hloss, ht.eventually_ge_atTop (2 * (K : ℝ) / (ε/2))] with i he hl hi
  have hk := mul_le_mul_of_nonneg_left ((div_le_iff₀ hhalf).mp hi) (Nat.cast_nonneg (m i) (α := ℝ))
  have hr : (e i : ℝ) ≤ f i + (K : ℝ) * m i := by exact_mod_cast hl
  unfold CapClip.rate at he ⊢
  nlinarith only [he, hk, hr]

end E713.Endgame
