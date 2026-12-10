import Submission.FlexBasis3
/-!
# Coefficient domains for sampling frames
-/
noncomputable section
namespace FlexVolume3
open FlexBasis3 MeasureTheory
open scoped Matrix Topology ENNReal
variable {I J : Type*} {k : ℕ}
abbrev Mat (k : ℕ) := Fin k → Fin k → ℝ
theorem volume_isAddHaarMeasure (k : ℕ) : (volume : Measure (Mat k)).IsAddHaarMeasure :=
  Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin k => Fin k → ℝ)
def cubeBall (H : Submodule ℝ (I → ℝ)) : Set (I → ℝ) :=
  {w | w ∈ H ∧ ∀ i, |w i| ≤ 1}
def frame (g : Fin k → I → ℝ) (A : Mat k) : Fin k → I → ℝ :=
  fun j => combine g (fun l => A l j)
def ballDomain (g : Fin k → I → ℝ) (A : Mat k) : Prop := ∀ j i, |frame g A j i| ≤ 1
def D (g : Fin k → I → ℝ) : Set (Mat k) :=
  {A | 1 / 2 ≤ |(Matrix.of A).det| ∧ ballDomain g A}
variable {H : Submodule ℝ (I → ℝ)} {C : Set (I → ℝ)} {g h : Fin k → I → ℝ}
  {A : Mat k} {b : Fin k → I} {w : I → ℝ}
@[simp] theorem mem_D : A ∈ D g ↔ 1 / 2 ≤ |(Matrix.of A).det| ∧ ballDomain g A := Iff.rfl
theorem minor_frame (g : Fin k → I → ℝ) (A : Mat k) (b : Fin k → I) :
    minor (frame g A) b = minor g b * (Matrix.of A).det :=
  Matrix.det_mul _ _
theorem det_ne_zero_of_mem_D (hA : A ∈ D g) : (Matrix.of A).det ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hA.1)
theorem minor_ne_zero_of_mem_D (hb : minor g b ≠ 0) (hA : A ∈ D g) :
    minor (frame g A) b ≠ 0 := by
  rw [minor_frame]
  exact mul_ne_zero hb (det_ne_zero_of_mem_D hA)
theorem combine_mem_submodule (hg : ∀ j, g j ∈ H) (c : Fin k → ℝ) : combine g c ∈ H := by
  have e : combine g c = ∑ j, c j • g j := by
    ext i
    simp [combine, Finset.sum_apply, mul_comm]
  rw [e]
  exact H.sum_mem fun j _ => H.smul_mem _ (hg j)
theorem ballDomain_iff_mem_cubeBall (hg : ∀ j, g j ∈ H) :
    ballDomain g A ↔ ∀ j, frame g A j ∈ cubeBall H :=
  ⟨fun hA j => ⟨combine_mem_submodule hg _, hA j⟩, fun hf j => (hf j).2⟩
theorem frame_mem_of_mem_D (hg : IsAuerbach (cubeBall H) g) (hA : A ∈ D g) (j : Fin k) :
    frame g A j ∈ cubeBall H :=
  (ballDomain_iff_mem_cubeBall (fun l => (hg.1 l).1)).mp hA.2 j
theorem abs_det_le_one_of_frame_mem (hg : IsAuerbach C g) (ha : Active C b)
    (hf : ∀ j, frame g A j ∈ C) : |(Matrix.of A).det| ≤ 1 := by
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr (minor_ne_zero_of_active hg ha))).mp
  rw [mul_one, ← abs_mul, ← minor_frame]
  exact hg.2 b _ hf
theorem abs_entry_le_one (hg : IsAuerbach (cubeBall H) g) (ha : Active (cubeBall H) b)
    (hA : ballDomain g A) (i j : Fin k) : |A i j| ≤ 1 := by
  have hb := minor_ne_zero_of_active hg ha
  have hf := (ballDomain_iff_mem_cubeBall (fun l => (hg.1 l).1)).mp hA j
  have he : (fun l => A l j) = coeff g b (frame g A j) := eq_coeff_of_combine_eq hb rfl
  exact (congrArg (fun c : Fin k → ℝ => |c i|) he).trans_le (abs_coeff_le_one hg.1 hb (hg.2 b) hf i)
theorem frame_updateCol (g : Fin k → I → ℝ) (A : Mat k) (j : Fin k) (z : Fin k → ℝ) :
    frame g (Matrix.of.symm ((Matrix.of A).updateCol j z)) =
      Function.update (frame g A) j (combine g z) := by
  funext a
  by_cases e : a = j
  · subst a; simp [frame]
  · simp [frame, e, Function.update_of_ne]
theorem coeff_frame_eq_det_updateCol_div (hb : minor g b ≠ 0) {z : Fin k → ℝ}
    (hz : combine g z = w) (A : Mat k) (j : Fin k) :
    coeff (frame g A) b w j = ((Matrix.of A).updateCol j z).det / (Matrix.of A).det := by
  rw [coeff_eq_minor_div, ← hz, ← frame_updateCol, minor_frame, minor_frame]
  exact mul_div_mul_left _ _ hb
theorem abs_det_updateCol_le_one (hg : IsAuerbach C g) (ha : Active C b)
    (hf : ∀ l, frame g A l ∈ C) {z : Fin k → ℝ} (hz : combine g z ∈ C) (j : Fin k) :
    |((Matrix.of A).updateCol j z).det| ≤ 1 := by
  apply abs_det_le_one_of_frame_mem (A := Matrix.of.symm ((Matrix.of A).updateCol j z)) hg ha
  rw [frame_updateCol]
  intro l
  by_cases e : l = j
  · simpa [e] using hz
  · simpa [Function.update_of_ne e] using hf l
theorem abs_coeff_le_two_of_mem_D (hr : RankLE (cubeBall H) k) (hg : IsAuerbach (cubeBall H) g)
    (ha : Active (cubeBall H) b) (hA : A ∈ D g) (hw : w ∈ cubeBall H) (j : Fin k) :
    |coeff (frame g A) b w j| ≤ 2 := by
  have hb := minor_ne_zero_of_active hg ha
  have hz := combine_coeff hr hg.1 hb hw
  rw [coeff_frame_eq_det_updateCol_div hb hz, abs_div,
    div_le_iff₀ (abs_pos.mpr (det_ne_zero_of_mem_D hA))]
  have hzC : combine g (coeff g b w) ∈ cubeBall H := hz.symm ▸ hw
  exact (abs_det_updateCol_le_one hg ha (frame_mem_of_mem_D hg hA) hzC j).trans
    (by linarith [hA.1])
theorem isClosed_D (g : Fin k → I → ℝ) : IsClosed (D g) := by
  simp only [D, ballDomain, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_le continuous_const continuous_id.matrixOf.matrix_det.abs).inter ?_
  refine isClosed_iInter fun j => isClosed_iInter fun i => isClosed_le ?_ continuous_const
  have hc (l : Fin k) : Continuous (fun A : Mat k => g l i * A l j) :=
    continuous_const.mul (continuous_apply_apply l j)
  exact (continuous_finsetSum Finset.univ fun l _ => hc l).abs
def entryBox (k : ℕ) : Set (Mat k) :=
  Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
theorem D_subset_entryBox (hg : IsAuerbach (cubeBall H) g) (ha : Active (cubeBall H) b) :
    D g ⊆ entryBox k := fun _ hA => Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j =>
  abs_le.mp (abs_entry_le_one hg ha hA.2 i j)
theorem isCompact_D (hg : IsAuerbach (cubeBall H) g) (ha : Active (cubeBall H) b) :
    IsCompact (D g) :=
  (isCompact_univ_pi fun _ : Fin k => isCompact_univ_pi fun _ : Fin k => isCompact_Icc).of_isClosed_subset
    (isClosed_D g) (D_subset_entryBox hg ha)
theorem volume_D_ne_top (hg : IsAuerbach (cubeBall H) g) (ha : Active (cubeBall H) b) :
    volume (D g) ≠ ∞ := (isCompact_D hg ha).measure_ne_top
def core (k : ℕ) : Set (Mat k) :=
  {A | 1 / 2 < |(Matrix.of A).det| ∧ ∀ j, ∑ l, |A l j| < 1}
theorem isOpen_core (k : ℕ) : IsOpen (core k) := by
  simp only [core, Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_lt continuous_const continuous_id.matrixOf.matrix_det.abs).inter ?_
  exact isOpen_iInter_of_finite fun j => isOpen_lt
    (continuous_finsetSum _ fun l _ => (continuous_apply_apply l j).abs) continuous_const
theorem abs_frame_le_columnSum (hg : ∀ j i, |g j i| ≤ 1) (A : Mat k) (j : Fin k) (i : I) :
    |frame g A j i| ≤ ∑ l, |A l j| := by
  calc
    _ ≤ ∑ l, |g l i * A l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun l _ => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hg l i)
theorem core_subset_D (hg : ∀ j i, |g j i| ≤ 1) : core k ⊆ D g :=
  fun A hA => ⟨hA.1.le, fun j i => (abs_frame_le_columnSum hg A j i).trans (hA.2 j).le⟩
def eta (k : ℕ) : ℝ := (3 / 4 : ℝ) ^ (((max 1 k : ℕ) : ℝ)⁻¹)
theorem eta_pos (k : ℕ) : 0 < eta k := Real.rpow_pos_of_pos (by norm_num) _
theorem eta_lt_one (k : ℕ) : eta k < 1 := by
  apply Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  exact inv_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
theorem eta_pow (hk : k ≠ 0) : eta k ^ k = 3 / 4 := by
  rw [eta, max_eq_right (Nat.one_le_iff_ne_zero.mpr hk)]
  exact Real.rpow_inv_natCast_pow (by norm_num) hk
theorem half_lt_eta_pow (k : ℕ) : 1 / 2 < eta k ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  · rw [eta_pow hk]; norm_num
def scalarId (k : ℕ) (t : ℝ) : Mat k := Matrix.of.symm (t • (1 : Matrix (Fin k) (Fin k) ℝ))
@[simp] theorem det_scalarId (k : ℕ) (t : ℝ) : (Matrix.of (scalarId k t)).det = t ^ k := by
  simp [scalarId]
@[simp] theorem columnSum_scalarId (t : ℝ) (j : Fin k) : (∑ l, |scalarId k t l j|) = |t| := by
  rw [Finset.sum_eq_single j]
  · simp [scalarId]
  · intro l _ h; simp [scalarId, Matrix.one_apply_ne h]
  · simp
theorem scalarId_mem_core (k : ℕ) : scalarId k (eta k) ∈ core k := by
  constructor
  · simpa [abs_of_pos (pow_pos (eta_pos k) k)] using half_lt_eta_pow k
  · intro j
    simpa [abs_of_pos (eta_pos k)] using eta_lt_one k
theorem volume_core_pos (k : ℕ) : 0 < volume (core k) :=
  (isOpen_core k).measure_pos volume ⟨_, scalarId_mem_core k⟩
theorem volume_D_pos_of_unit (hg : ∀ j i, |g j i| ≤ 1) : 0 < volume (D g) :=
  (volume_core_pos k).trans_le (measure_mono (core_subset_D hg))
theorem volume_D_ne_zero (hg : IsAuerbach (cubeBall H) g) : volume (D g) ≠ 0 :=
  (volume_D_pos_of_unit fun j => (hg.1 j).2).ne'
theorem frame_mul (g : Fin k → I → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (A : Mat k) :
    frame g (Matrix.of.symm (B * Matrix.of A)) = frame (frame g (Matrix.of.symm B)) A := by
  funext j i
  exact congrFun (Matrix.vecMul_vecMul (fun l => g l i) B (Matrix.of A)).symm j
theorem frame_coordMatrix (hr : RankLE C k) (hh : ∀ j, h j ∈ C) (hb : minor h b ≠ 0)
    (hg : ∀ j, g j ∈ C) : frame h (Matrix.of.symm (coordMatrix h b g)) = g :=
  funext fun j => combine_coeff hr hh hb (hg j)
theorem abs_det_coordMatrix_eq_one (hr : RankLE C k) (hg : IsAuerbach C g) (hh : IsAuerbach C h)
    (ha : Active C b) : |(coordMatrix h b g).det| = 1 := by
  have hb := minor_ne_zero_of_active hh ha
  refine le_antisymm (abs_det_coordMatrix_le_one hr hh.1 hb (hh.2 b) hg.1) ?_
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr hb)).mp
  rw [mul_one, ← abs_mul, ← minor_factor hr hh.1 hb hg.1 b]
  exact hg.2 b _ hh.1
def leftMulEquiv (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.det ≠ 0) : Mat k ≃L[ℝ] Mat k :=
  let e : Mat k ≃ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ := Matrix.ofLinearEquiv ℝ
  (e.trans (((M.nonsingInvUnit (isUnit_iff_ne_zero.mpr hM)).mulLeftLinearEquiv ℝ _).trans
    e.symm)).toContinuousLinearEquiv
def changeEquiv (hr : RankLE C k) (hg : IsAuerbach C g) (hh : IsAuerbach C h) (ha : Active C b) :
    Mat k ≃L[ℝ] Mat k := leftMulEquiv (coordMatrix h b g) (abs_pos.mp (by
  rw [abs_det_coordMatrix_eq_one hr hg hh ha]; norm_num))
@[simp] theorem changeEquiv_apply (hr : RankLE C k) (hg : IsAuerbach C g) (hh : IsAuerbach C h)
    (ha : Active C b) (A : Mat k) :
    changeEquiv hr hg hh ha A = Matrix.of.symm (coordMatrix h b g * Matrix.of A) := rfl
theorem frame_changeEquiv (hr : RankLE C k) (hg : IsAuerbach C g) (hh : IsAuerbach C h)
    (ha : Active C b) (A : Mat k) : frame h (changeEquiv hr hg hh ha A) = frame g A := by
  rw [changeEquiv_apply, frame_mul, frame_coordMatrix hr hh.1 (minor_ne_zero_of_active hh ha) hg.1]
theorem abs_det_changeEquiv (hr : RankLE C k) (hg : IsAuerbach C g) (hh : IsAuerbach C h)
    (ha : Active C b) (A : Mat k) : |(Matrix.of (changeEquiv hr hg hh ha A)).det| = |(Matrix.of A).det| := by
  rw [changeEquiv_apply, Equiv.apply_symm_apply, Matrix.det_mul, abs_mul,
    abs_det_coordMatrix_eq_one hr hg hh ha, one_mul]
theorem mem_D_changeEquiv (hr : RankLE C k) (hg : IsAuerbach C g) (hh : IsAuerbach C h)
    (ha : Active C b) (A : Mat k) : A ∈ D g ↔ changeEquiv hr hg hh ha A ∈ D h := by
  simp only [mem_D, ballDomain, abs_det_changeEquiv, frame_changeEquiv]
theorem exists_changeEquiv (hr : RankLE C k) (hg : IsAuerbach C g) (hh : IsAuerbach C h)
    (ha : Active C b) : ∃ T : Mat k ≃L[ℝ] Mat k,
      (∀ A, A ∈ D g ↔ T A ∈ D h) ∧ ∀ A, frame h (T A) = frame g A :=
  ⟨changeEquiv hr hg hh ha, mem_D_changeEquiv hr hg hh ha, frame_changeEquiv hr hg hh ha⟩
theorem frame_comp_labels (u : J → I) (g : Fin k → I → ℝ) (A : Mat k) :
    frame (fun j => g j ∘ u) A = fun j => frame g A j ∘ u := rfl
@[simp] theorem D_relabel (e : J ≃ I) (g : Fin k → I → ℝ) : D (fun j => g j ∘ e) = D g := by
  ext A
  constructor
  · intro hA
    exact ⟨hA.1, fun j i => by simpa [frame_comp_labels] using hA.2 j (e.symm i)⟩
  · exact fun hA => ⟨hA.1, fun j i => hA.2 j (e i)⟩
theorem exists_changeEquiv_relabel (e : J ≃ I) {C' : Set (J → ℝ)} {h' : Fin k → J → ℝ}
    (hC : ∀ w : I → ℝ, w ∘ e ∈ C' ↔ w ∈ C) (hr : RankLE C k) (hg : IsAuerbach C g)
    (hh : IsAuerbach C' h') (ha : Active C b) : ∃ T : Mat k ≃L[ℝ] Mat k,
      (∀ A, A ∈ D g ↔ T A ∈ D h') ∧ ∀ A, frame h' (T A) = fun j => frame g A j ∘ e := by
  have he : C' = relabelClass e C := by
    ext v; simpa [relabelClass, Function.comp_assoc] using hC (v ∘ e.symm)
  rw [he] at hh
  have ha' : Active (relabelClass e C) (e.symm ∘ b) := (active_relabel_iff e _).mpr (by
    simpa [← Function.comp_assoc] using ha)
  obtain ⟨T, hD, hf⟩ := exists_changeEquiv ((rankLE_relabel_iff e).mpr hr)
    ((isAuerbach_relabel_iff e).mpr hg) hh ha'
  exact ⟨T, by simpa only [D_relabel] using hD, hf⟩
end FlexVolume3
