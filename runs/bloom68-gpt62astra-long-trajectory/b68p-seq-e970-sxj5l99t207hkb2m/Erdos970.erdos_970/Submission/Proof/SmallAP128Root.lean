import Submission.Proof.SmallAP128Alternative

/-! A real root obtained by sign and continuity from the Landau convolution test. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter Filter
open scoped Classical Topology ComplexOrder
noncomputable section

/-- Real character values make the whole ordered limit real, including below 1. -/
theorem ordered_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (nt : χ≠1) (cq : χ^2=1) {s : ℝ} (sp : 0 < s) :
    (orderedL χ s).im=0 := by
  have h := Complex.continuous_im.continuousAt.tendsto.comp (ordered_limit χ nt sp)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ?_)
  change 0=(lpartial χ s n).im; rw [lpartial,block,Complex.im_sum]; symm; apply sum_eq_zero; intro k _
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr cq (k:ZMod q) with h|h|h <;> simp [h,Complex.real_smul]

theorem ordered_one_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (nt : χ≠1) (cq : χ^2=1) :
    0 < (orderedL χ 1).re := by
  have posright (s : ℝ) (sp : 1 < s) : 0 ≤ (χ.LFunction s).re := by
    have euler := χ.LSeries_eulerProduct (s:=(s:ℂ)) (by exact sp)
    rw [←χ.LFunction_eq_LSeries (by exact sp)] at euler
    have re := Complex.continuous_re.continuousAt.tendsto.comp euler
    apply ge_of_tendsto re; filter_upwards [] with n
    apply (Complex.le_def.mp (Finset.prod_nonneg (fun p (hp : p ∈ Nat.primesBelow n) => ?_))).1
    let w := (p:ℝ)^(-s); have pr := Nat.prime_of_mem_primesBelow hp
    have cp : (p:ℂ)^(-(s:ℂ))=(w:ℂ) := by simp [w,Complex.ofReal_cpow]
    have wh : w<1 := rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr pr.one_lt) (by linarith)
    have wl : 0 ≤ w := rpow_nonneg (Nat.cast_nonneg _) _
    change 0 ≤ (1-χ p*(p:ℂ)^(-(s:ℂ)))⁻¹; rw [cp]; rcases MulChar.isQuadratic_iff_sq_eq_one.mpr cq (p:ZMod q) with h|h|h
    · simp [h]
    · rw [h,one_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_inv,Complex.zero_le_real]; positivity [sub_pos.mpr wh]
    · rw [h,neg_one_mul,sub_neg_eq_add,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_inv,Complex.zero_le_real]; positivity
  have cont := (ordered_continuous χ nt (show (0:ℝ)<1 by norm_num)).continuousWithinAt (by simp : (1:ℝ)∈Set.Ici 1)
  have re := Complex.continuous_re.continuousAt.tendsto.comp (cont.mono Set.Ioi_subset_Ici_self)
  have nn : 0 ≤ (orderedL χ 1).re := ge_of_tendsto re (eventually_mem_nhdsWithin.mono fun s hs => by
    change 0 ≤ (orderedL χ s).re; rw [tendsto_nhds_unique (ordered_limit χ nt (one_pos.trans hs)) (lpartial_tendsto χ hs)]; exact posright s hs)
  refine lt_of_le_of_ne nn fun eqn => χ.LFunction_apply_one_ne_zero nt ?_
  rw [←ordered_one χ nt]; exact Complex.ext eqn.symm (ordered_real χ nt cq one_pos)

/-- The small-value alternative produces an ordinary ordered-series zero strictly between
`1-d` and `1`. No zero-free region or Siegel lower bound is a hypothesis. -/
theorem exceptional_root {d : ℝ} (dp : 0 < d) (du : d ≤ 1/32) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ≠1 → χ^2=1 →
      ‖χ.LFunction 1‖ < d/(4*(q:ℝ)^(16*d)) → ∃ β ∈ Set.Ioo (1-d) 1, orderedL χ β=0 := by
  filter_upwards [landau_left_negative dp du] with q l; intro iq χ nt cq sm
  have left := l χ nt cq sm; have right := ordered_one_pos χ nt cq
  let f := fun t => (orderedL χ t).re; have hab : 1-d ≤ 1 := by linarith
  have sp : 0 < 1-d := by linarith only [du]
  have c : ContinuousOn f (Set.Icc (1-d) 1) := Complex.continuous_re.comp_continuousOn ((ordered_continuous χ nt sp).mono Set.Icc_subset_Ici_self)
  obtain ⟨b,hb,eqn⟩ := intermediate_value_Icc hab c (show 0∈Set.Icc (f (1-d)) (f 1) from ⟨left.le,right.le⟩)
  have lo : 1-d < b := lt_of_le_of_ne hb.1 (by rintro rfl; exact left.ne eqn)
  have hi : b<1 := lt_of_le_of_ne hb.2 (by rintro rfl; exact right.ne' eqn)
  exact ⟨b,⟨lo,hi⟩,Complex.ext eqn (ordered_real χ nt cq (sp.trans lo))⟩

end
end Erdos970.Research.SmallAP128
