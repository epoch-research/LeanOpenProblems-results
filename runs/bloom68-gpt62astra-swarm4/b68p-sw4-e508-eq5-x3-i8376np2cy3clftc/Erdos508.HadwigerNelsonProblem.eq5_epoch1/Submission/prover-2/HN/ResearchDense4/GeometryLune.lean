import Submission.HN.ResearchDense4.Base

/-! A small-radius semicircle in every nonempty strict unit lune.  Along the semicircle
one of the two poles is always more than one unit away. -/
namespace HN4
open Set
noncomputable section

private def semicirc (r t : ℝ) : Plane := ⟨Real.sqrt (r^2 - t^2),t⟩

private lemma continuous_semicirc (r : ℝ) : Continuous (semicirc r) := by
  unfold semicirc; simp only [Complex.mk_eq_add_mul_I]; fun_prop

private lemma semicirc_rad {r t : ℝ} (ht : t ∈ Icc (-r) r) : 0 ≤ r^2-t^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]

private lemma normSq_semicirc {r t : ℝ} (ht : t ∈ Icc (-r) r) :
    Complex.normSq (semicirc r t) = r^2 := by
  simp [semicirc,Complex.normSq_mk, ← sq,Real.sq_sqrt (semicirc_rad ht)]

private lemma dist_sq_semicirc_pole {r t s : ℝ} (ht : t ∈ Icc (-r) r) (hs : s^2 = r^2) :
    dist (semicirc r t) (semicirc r s) ^ 2 = 2*r^2 - 2*t*s := by
  simp only [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    semicirc, hs, sub_self,Real.sqrt_zero,sub_zero]
  nlinarith only [Real.sq_sqrt (semicirc_rad ht),hs]

/-- Every strict lune `dist z q < 1 < dist z p` with distinct centres contains a nonempty
connected set `K`, each of whose points has a unit neighbour **in `K`**. The construction
works at every separation `dist p q > 0`, not just at small separation. -/
theorem exists_unit_linked_lune_subset {p q : Plane} (hpq : p ≠ q) :
    ∃ K : Set Plane, K.Nonempty ∧ IsPreconnected K ∧
      (∀ z ∈ K, dist z q < 1 ∧ 1 < dist z p) ∧ (∀ z ∈ K, ∃ w ∈ K, dist z w = 1) := by
  let d := ‖q-p‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  have hw : max (1-d^2) (1/2:ℝ) < 1 := by
    apply max_lt <;> nlinarith only [sq_pos_of_pos hd]
  obtain ⟨k,hkl,hku⟩ := exists_between hw
  have hk0 : 1/2 < k := (le_max_right ..).trans_lt hkl
  have hkd : 1-d^2 < k := (le_max_left ..).trans_lt hkl
  let r := Real.sqrt k
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrs : r^2 = k := Real.sq_sqrt (by linarith)
  let e := (q-p)/(d:ℂ)
  have hn : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le]; exact div_self hd.ne'
  have he : e*(d:ℂ) = q-p := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')
  let f (t : ℝ) := q + e * semicirc r t
  let K := f '' Icc (-r) r
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have hc : IsPreconnected K := isPreconnected_Icc.image f
    (continuous_const.add (continuous_const.mul (continuous_semicirc r))).continuousOn
  refine ⟨K,⟨_,mem_image_of_mem _ h0⟩,hc,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    have hnq : dist (f t) q ^ 2 = k := by
      rw [Complex.dist_eq,show f t-q = e*semicirc r t by dsimp [f]; abel,
        norm_mul,hn,one_mul,Complex.sq_norm,normSq_semicirc ht,hrs]
    have hnp : dist (f t) p ^ 2 = d^2 + r^2 + 2*d*(semicirc r t).re := by
      have he' : f t - p = e * ((d:ℂ)+semicirc r t) := by
        dsimp [f]; rw [mul_add,he]; abel
      rw [Complex.dist_eq,he',norm_mul,hn,one_mul,Complex.sq_norm]
      have hw' := normSq_semicirc ht
      simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_add] at hw' ⊢
      nlinarith only [hw']
    have hnon : 0 ≤ 2*d*(semicirc r t).re :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    constructor
    · exact (sq_lt_one_iff₀ dist_nonneg).mp (hnq.trans_lt hku)
    · apply (one_lt_sq_iff₀ dist_nonneg).mp
      linarith
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨s,hs,hes,hts⟩ : ∃ s ∈ Icc (-r) r, s^2 = r^2 ∧ t*s ≤ 0 := by
      by_cases h : 0 ≤ t
      · exact ⟨-r,⟨le_rfl,by linarith⟩,by ring,mul_nonpos_of_nonneg_of_nonpos h (by linarith)⟩
      · exact ⟨r,⟨by linarith,le_rfl⟩,rfl,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hr.le⟩
    have hd' : dist (f t) (f s) = dist (semicirc r t) (semicirc r s) := by
      simp only [f,dist_add_left,Complex.dist_eq,← mul_sub,norm_mul,hn,one_mul]
    have hfar : 1 ≤ dist (f t) (f s) := by
      apply (one_le_sq_iff₀ dist_nonneg).mp
      rw [hd',dist_sq_semicirc_pole ht hes,hrs]; linarith
    have hv := hc.intermediate_value (f := dist (f t)) (mem_image_of_mem f ht) (mem_image_of_mem f hs)
      (continuous_const.dist continuous_id).continuousOn
    exact hv (show (1:ℝ) ∈ Icc (dist (f t) (f t)) (dist (f t) (f s)) from ⟨by simp,hfar⟩)

end
end HN4
