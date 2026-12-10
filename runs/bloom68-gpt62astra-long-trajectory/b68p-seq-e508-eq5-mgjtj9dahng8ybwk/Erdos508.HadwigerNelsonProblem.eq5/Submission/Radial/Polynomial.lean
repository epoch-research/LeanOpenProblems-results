import Submission.Radial.Basic

/-!
# Polynomial tests for singular vectors

All the integrations below are applications of the abstract `Length` functional. In
particular, translation of the argument of a bounded function is allowed; no change of
variable by a nonlinear map, or measurability of an orbit, is needed.
-/

namespace Erdos508.Radial

noncomputable section

open Finset

theorem ubConst {E : Type*} [Norm E] (c : E) : UB (fun _ : ℝ => c) := ⟨‖c‖, fun _ => le_rfl⟩

private theorem ubAdd {E : Type*} [SeminormedAddCommGroup E] {f g : ℝ → E} (hf : UB f) (hg : UB g) : UB (fun t => f t + g t) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun t => (norm_add_le _ _).trans (add_le_add (hA t) (hB t))⟩

private theorem ubMul (c : ℝ) {f : ℝ → ℝ} (hf : UB f) : UB (fun t => c * f t) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨‖c‖ * A, fun t => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hA t) (norm_nonneg c))⟩

private theorem ubSum {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i, UB (f i)) :
    UB (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ubConst (0 : E)
  | insert i s hi ih => simpa [sum_insert hi] using ubAdd (hf i) ih

theorem testCut (a b : ℝ) {f : ℝ → ℝ} (hf : UB f) : Test (cut a b f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨⟨C, fun t => ?_⟩, |a| + |b| + 1, fun t ht => ?_⟩
  · by_cases h : a ≤ t ∧ t < b
    · simpa [cut, h] using hC t
    · simpa [cut, h] using (norm_nonneg _).trans (hC t)
  · apply if_neg
    rintro ⟨hat, htb⟩
    exact ht.not_gt (abs_lt.mpr ⟨by linarith [neg_le_abs a, abs_nonneg b],
      by linarith [le_abs_self b, abs_nonneg a]⟩)

theorem boxAdd (M : Length) (a b : ℝ) {f g : ℝ → ℝ} (hf : UB f) (hg : UB g) :
    M.box a b (fun t => f t + g t) = M.box a b f + M.box a b g := by
  unfold Length.box
  rw [← M.mass_add (testCut a b hf) (testCut a b hg)]
  congr 1
  funext t
  by_cases h : a ≤ t ∧ t < b <;> simp [cut, h]

theorem boxMul (M : Length) (a b c : ℝ) {f : ℝ → ℝ} (hf : UB f) :
    M.box a b (fun t => c * f t) = c * M.box a b f := by
  unfold Length.box
  rw [← M.mass_mul c (testCut a b hf)]
  congr 1
  funext t
  by_cases h : a ≤ t ∧ t < b <;> simp [cut, h]

theorem boxConst (M : Length) (a b c : ℝ) :
    M.box a b (fun _ => c) = c * max (b-a) 0 := by
  simpa [Length.box, M.mass_interval] using boxMul M a b c (ubConst 1)

private theorem boxMono (M : Length) (a b : ℝ) {f g : ℝ → ℝ} (hf : UB f) (hg : UB g)
    (h : ∀ t, f t ≤ g t) : M.box a b f ≤ M.box a b g := by
  apply M.mass_mono (testCut a b hf) (testCut a b hg)
  intro t
  by_cases ht : a ≤ t ∧ t < b <;> simp [cut, ht, h]

private theorem boxBound (M : Length) (a b : ℝ) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, |f t| ≤ C) : |M.box a b f| ≤ C * max (b-a) 0 := by
  have hf' : UB f := ⟨C, fun t => by simpa only [Real.norm_eq_abs] using hf t⟩
  have lo := boxMono M a b (ubConst (-C)) hf' (fun t => (abs_le.mp (hf t)).1)
  have hi := boxMono M a b hf' (ubConst C) (fun t => (abs_le.mp (hf t)).2)
  exact abs_le.mpr ⟨by simpa only [boxConst, neg_mul] using lo, by simpa only [boxConst] using hi⟩

private theorem boxSum (M : Length) (a b : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i, UB (f i)) :
    M.box a b (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, M.box a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boxConst]
  | insert i s hi ih => simp only [sum_insert hi, boxAdd M a b (hf i) (ubSum s f hf), ih]

private theorem boxSplit (M : Length) {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f : ℝ → ℝ} (hf : UB f) : M.box a b f = M.box a c f + M.box c b f := by
  unfold Length.box
  rw [← M.mass_add (testCut a c hf) (testCut c b hf)]
  congr 1
  funext t
  unfold cut
  split_ifs <;> simp_all <;> linarith

private theorem boxShift (M : Length) (a b x : ℝ) {f : ℝ → ℝ} (hf : UB f) :
    M.box a b (fun t => f (t+x)) = M.box (a+x) (b+x) f := by
  unfold Length.box
  rw [← M.mass_shift x (testCut (a+x) (b+x) hf)]
  congr 1
  funext t
  simp [cut]

/-- Only the two boundary strips contribute to the difference of translated boxes. -/
private theorem boxShiftBound (M : Length) (a b : ℝ) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, |f t| ≤ C) (x y : ℝ) :
    |M.box a b (fun t => f (t+x)) - M.box a b (fun t => f (t+y))| ≤ 2 * C * |x-y| := by
  have hf' : UB f := ⟨C, fun t => by simpa only [Real.norm_eq_abs] using hf t⟩
  have hC := (abs_nonneg _).trans (hf 0)
  simp only [boxShift M a b _ hf']
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x (le_of_not_ge hyx)
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  by_cases hab : a ≤ b
  · have e₁ := boxSplit M (a := a+y) (b := b+x) (c := b+y) (by linarith) (by linarith) hf'
    have e₂ := boxSplit M (a := a+y) (b := b+x) (c := a+x) (by linarith) (by linarith) hf'
    rw [show M.box (a+x) (b+x) f - M.box (a+y) (b+y) f =
      M.box (b+y) (b+x) f - M.box (a+y) (a+x) f by linarith]
    have hb := boxBound M (b+y) (b+x) hf
    have ha := boxBound M (a+y) (a+x) hf
    rw [max_eq_left (by linarith)] at ha hb
    exact (abs_sub _ _).trans (by linarith)
  · have hzero (z : ℝ) : M.box (a+z) (b+z) f = 0 := by
      have h := boxBound M (a+z) (b+z) hf
      rw [max_eq_right (show b+z-(a+z) ≤ 0 by linarith), mul_zero] at h
      simpa using h
    rw [hzero x, hzero y, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hyx)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem ubInner {F G : ℝ → H} (hF : UB F) (hG : UB G) :
    UB (fun t => inner ℝ (F t) (G t)) := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hG
  exact ⟨A*B, fun t => by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hA t) (hB t) (norm_nonneg _)
      ((norm_nonneg _).trans (hA t)))⟩

/-- Riesz representation of a weak box integral, with only a uniform bound on the field. -/
private theorem existsWeakBox [CompleteSpace H] (M : Length) (a b : ℝ) {F : ℝ → H} (hF : UB F) :
    ∃ w : H, ∀ v : H, inner ℝ v w = M.box a b (fun t => inner ℝ v (F t)) := by
  have htest (v : H) : UB (fun t => inner ℝ v (F t)) :=
    ubInner (F := fun _ => v) ⟨‖v‖, fun _ => le_rfl⟩ hF
  let φ : H →ₗ[ℝ] ℝ := {
    toFun := fun v => M.box a b (fun t => inner ℝ v (F t))
    map_add' := fun v u => by simpa only [inner_add_left] using boxAdd M a b (htest v) (htest u)
    map_smul' := fun c v => by
      simpa only [real_inner_smul_left, RingHom.id_apply, smul_eq_mul] using boxMul M a b c (htest v) }
  obtain ⟨B, hB⟩ := hF
  let ψ := φ.mkContinuous (B * max (b-a) 0) (by
    intro v
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (‖v‖ * B) * max (b-a) 0 := boxBound M a b (fun t =>
        (abs_real_inner_le_norm v (F t)).trans (mul_le_mul_of_nonneg_left (hB t) (norm_nonneg v)))
      _ = _ := by ring)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ψ, fun v => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

private theorem innerMove (T : Action ℝ H) (x : ℝ) (u w : H) :
    inner ℝ u (T.op x w) = inner ℝ (T.op (-x) u) w := by
  simpa using (T.inner_op (-x) 0 u w).symm

private theorem opCVec (T : Action ℝ H) {w : H} (hw : IsCVec T w) (x : ℝ) :
    IsCVec T (T.op x w) := by
  simpa only [IsCVec, Function.comp_def, T.op_add, id] using
    (show Continuous (fun t => T.op t w) from hw).comp (continuous_id.add_const x)

private theorem boxAffine [CompleteSpace H] (M : Length) (T : Action ℝ H) (h v : H)
    (hs : IsSVec T h) (c d : ℝ) (hc : c ≠ 0) (a b : ℝ) :
    M.box a b (fun t => inner ℝ v (T.op (c*t+d) h)) = 0 := by
  let F := fun t : ℝ => T.op (c*t+d) h
  obtain ⟨w, hw⟩ := existsWeakBox M a b (F := F) ⟨‖h‖, fun t => (T.op _).norm_map h |>.le⟩
  have horb (x : ℝ) (u : H) : inner ℝ u (T.op (c*x) w) =
      M.box a b (fun t => inner ℝ u (F (t+x))) := by
    rw [innerMove, hw]
    congr 1
    funext t
    simp only [F, T.inner_op, neg_neg]
    rw [show c*x+(c*t+d) = c*(t+x)+d by ring]
  have hlip : LipschitzWith ⟨2*‖h‖, by positivity⟩ (fun x => T.op (c*x) w) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, Real.dist_eq]
    let u := T.op (c*x) w - T.op (c*y) w
    change ‖u‖ ≤ (2*‖h‖) * |x-y|
    have hbound (t : ℝ) : |inner ℝ u (F t)| ≤ ‖u‖ * ‖h‖ := by
      simpa [F] using abs_real_inner_le_norm u (F t)
    have he := boxShiftBound M a b hbound x y
    rw [← horb, ← horb, ← inner_sub_right] at he
    change |inner ℝ u u| ≤ _ at he
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at he
    by_cases hu : u = 0
    · rw [hu, norm_zero]; positivity
    · apply le_of_mul_le_mul_left (a := ‖u‖) _ (norm_pos_iff.mpr hu)
      calc
        ‖u‖ * ‖u‖ = ‖u‖^2 := (sq _).symm
        _ ≤ _ := he
        _ = _ := by ring
  have hwc : IsCVec T w := by
    have hh := hlip.continuous.comp (continuous_id.div_const c)
    have he (x : ℝ) : c * (x/c) = x := by field_simp
    simpa [IsCVec, Function.comp_def, he] using hh
  have hwzero : w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [hw]
    have he (t : ℝ) : inner ℝ w (F t) = 0 := by
      change inner ℝ w (T.op (c*t+d) h) = 0
      rw [innerMove, real_inner_comm]
      exact hs _ (opCVec T hwc _)
    simp [he, boxConst]
  rw [← hw v, hwzero, inner_zero_right]

/-- Interval testing regularizes the shift parameter of *any* bounded scalar function. -/
private theorem continuousBoxShift (M : Length) (a b : ℝ) {f : ℝ → ℝ} (hf : UB f) :
    Continuous (fun x => M.box a b (fun t => f (t+x))) := by
  obtain ⟨C, hC⟩ := hf
  have hCp := (norm_nonneg _).trans (hC 0)
  apply LipschitzWith.continuous (K := ⟨2*C, by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  exact boxShiftBound M a b (C := C) (by simpa only [Real.norm_eq_abs] using hC) x y

/-- Positivity applied to the square of the distance to a constant vector. Varying
that vector is the quadratic-form version of Cauchy–Schwarz for the weak integral. -/
private theorem boxQuadratic (M : Length) (a b : ℝ) (v : H) {U : ℝ → H} (hU : UB U) :
    2 * M.box a b (fun t => inner ℝ v (U t)) ≤
      ‖v‖^2 * max (b-a) 0 + M.box a b (fun t => inner ℝ (U t) (U t)) := by
  have hv := ubInner (ubConst v) hU
  have hh := ubInner hU hU
  rw [← boxMul M a b 2 hv, ← boxConst, ← boxAdd M a b (ubConst _) hh]
  apply boxMono M a b (ubMul _ hv) (ubAdd (ubConst _) hh)
  intro t
  rw [real_inner_self_eq_norm_sq]
  have he := sq_nonneg ‖v - U t‖
  rw [norm_sub_sq_real] at he
  linarith

/-- For a finite sum of mutually orthogonal fields, only the diagonal energy survives
interval testing. Orthogonality is required only *after* applying `box`. -/
private theorem finiteBoxEstimate (M : Length) (a b : ℝ) {N : ℕ} (U : Fin N → ℝ → H)
    {B : ℝ} (hn : ∀ i t, ‖U i t‖ = B)
    (ho : ∀ i j, i ≠ j → M.box a b (fun t => inner ℝ (U i t) (U j t)) = 0) (v : H) :
    2 * ∑ i, M.box a b (fun t => inner ℝ v (U i t)) ≤
      ‖v‖^2 * max (b-a) 0 + N * (B^2 * max (b-a) 0) := by
  classical
  have hU (i) : UB (U i) := ⟨B, fun t => (hn i t).le⟩
  let G := fun i j t => inner ℝ (U i t) (U j t)
  have hG (i j) : UB (G i j) := ubInner (hU i) (hU j)
  have entry (i j) : M.box a b (G i j) = if i = j then B^2 * max (b-a) 0 else 0 := by
    split_ifs with hij
    · subst j; simp [G, hn, boxConst]
    · exact ho i j hij
  have hh := boxQuadratic M a b v (ubSum univ U hU)
  simp_rw [sum_inner] at hh
  simp_rw [inner_sum] at hh
  rw [boxSum M a b univ _ (fun i => ubInner (ubConst v) (hU i)),
    boxSum M a b univ _ (fun i => ubSum univ (G i) (hG i))] at hh
  simpa only [boxSum M a b univ _ (hG _), entry, sum_ite_eq, mem_univ, if_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hh

open Filter Topology in
/-- Translates by `0,e,...,(N-1)e` have diagonal total energy for every `e > 0`.
Let `e` decrease to zero at fixed `N`, then use arbitrarily large `N`. -/
private theorem boxOrthogonalShifts (M : Length) (a b : ℝ) (F : ℝ → H) {B : ℝ}
    (hn : ∀ t, ‖F t‖ = B)
    (ho : ∀ x y, x ≠ y → M.box a b (fun t => inner ℝ (F (t+x)) (F (t+y))) = 0) (v : H) :
    M.box a b (fun t => inner ℝ v (F t)) = 0 := by
  have hF : UB F := ⟨B, fun t => (hn t).le⟩
  let D := B^2 * max (b-a) 0
  have bound (u : H) : 2 * M.box a b (fun t => inner ℝ u (F t)) ≤ D := by
    let Q (x : ℝ) := M.box a b (fun t => inner ℝ u (F (t+x)))
    have hQ : Continuous Q := continuousBoxShift M a b (ubInner (ubConst u) hF)
    have hN (N : ℕ) : 2 * (N * Q 0) ≤ ‖u‖^2 * max (b-a) 0 + N * D := by
      let A (e : ℝ) := 2 * ∑ i : Fin N, Q ((i.val : ℝ)*e)
      have hA : Continuous A := by dsimp [A]; fun_prop
      have he (e : ℝ) (he : 0 < e) : A e ≤ ‖u‖^2 * max (b-a) 0 + N * D := by
        apply finiteBoxEstimate M a b (fun i : Fin N => fun t => F (t+(i.val : ℝ)*e))
          (fun i t => hn _) _ u
        intro i j hij
        apply ho
        exact fun h => hij (Fin.val_injective (Nat.cast_injective (mul_left_injective₀ he.ne' h)))
      have he0 : A 0 ≤ ‖u‖^2 * max (b-a) 0 + N * D := by
        apply le_of_tendsto (hA.continuousAt.continuousWithinAt (s := Set.Ioi 0))
        filter_upwards [self_mem_nhdsWithin] with e he' using he e he'
      simpa [A, nsmul_eq_mul] using he0
    suffices h : 2 * Q 0 ≤ D by simpa [Q] using h
    by_contra! hpos
    obtain ⟨n, hlt⟩ := exists_lt_nsmul (sub_pos.mpr hpos) (‖u‖^2 * max (b-a) 0)
    rw [nsmul_eq_mul] at hlt
    linarith [hN n]
  let q := M.box a b (fun t => inner ℝ v (F t))
  change q = 0
  by_contra hq
  have hu := bound (((D+1) / (2*q)) • v)
  simp only [real_inner_smul_left, boxMul M a b _ (ubInner (ubConst v) hF)] at hu
  change 2 * (((D+1)/(2*q))*q) ≤ D at hu
  field_simp [hq] at hu
  linarith

open Polynomial

/-- The top coefficients cancel. One place below the top, the Hasse derivative is
linear with nonzero slope, so its two evaluations do not cancel. -/
private theorem shiftedDifferenceDegree {p : Polynomial ℝ} {n : ℕ} (hp : p.natDegree = n+1)
    {x y : ℝ} (hxy : x ≠ y) : (taylor x p - taylor y p).natDegree = n := by
  have hd : (hasseDeriv n p).natDegree = 1 := by rw [natDegree_hasseDeriv, hp]; omega
  obtain ⟨c, hc, d, he⟩ := natDegree_eq_one.mp hd
  have hcoeff : (taylor x p - taylor y p).coeff n ≠ 0 := by
    rw [coeff_sub, taylor_coeff, taylor_coeff, ← he]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    exact sub_ne_zero.mpr (fun h => hxy (mul_right_injective₀ hc (add_right_cancel h)))
  have hdiff : taylor x p - taylor y p ≠ 0 := fun he => hcoeff (by simp [he])
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hlt := degree_sub_lt_left (p := taylor x p) (q := taylor y p) (by simp) (by simpa) (by simp)
  have hu : (taylor x p - taylor y p).natDegree < p.natDegree :=
    (natDegree_lt_iff_degree_lt hdiff).mpr (by simpa [degree_eq_natDegree hp0] using hlt)
  exact le_antisymm (by omega) (le_natDegree_of_ne_zero hcoeff)

/-- A nonconstant polynomial test annihilates all coefficients of a singular vector,
without assuming measurability of the coefficient or continuity of the action. -/
theorem box_poly_singular [CompleteSpace H] (M : Length) (T : Action ℝ H) (h v : H)
    (hs : IsSVec T h) (p : Polynomial ℝ) (hp : 0 < p.natDegree) (a b : ℝ) :
    M.box a b (fun t => inner ℝ v (T.op (p.eval t) h)) = 0 := by
  generalize hn : p.natDegree = n at hp
  induction n generalizing p v with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      obtain ⟨c, hc, d, rfl⟩ := natDegree_eq_one.mp hn
      simpa using boxAffine M T h v hs c d hc a b
    · apply boxOrthogonalShifts M a b (fun t => T.op (p.eval t) h) (fun t => (T.op _).norm_map h) _ v
      intro x y hxy
      have hd := shiftedDifferenceDegree hn hxy.symm
      simp_rw [T.inner_op, neg_add_eq_sub]
      simpa only [eval_sub, taylor_eval] using ih h (taylor y p - taylor x p) hd (by omega)

end

end Erdos508.Radial
