import Submission.HN.HNTemp.LocalIntegral
import Submission.HN.HNTemp.Lines

/-!
# Local polynomial averages in a line-singular motion

`Motion.weightedInner` bundles a weighted matrix coefficient without imposing any
regularity on the phase or the action. `Motion.B_weightedInner_poly` proves that its
local integral vanishes for every nonconstant polynomial phase, provided the motion
has no nonzero vector continuous along a nonzero line.
-/

noncomputable section
open Set Function Filter Topology
open scoped RealInnerProductSpace

namespace HNLocalIntegral

namespace LocalFun
/-- Pointwise product of two bounded compactly supported scalar functions. -/
def pointMul (f g : LocalFun) : LocalFun :=
  ofBounds (fun t ↦ f t * g t)
    (by refine ⟨f.supAbs * g.supAbs, fun t ↦ ?_⟩
        rw [abs_mul]
        exact mul_le_mul (f.abs_le_supAbs t) (g.abs_le_supAbs t) (abs_nonneg _)
          ((abs_nonneg _).trans (f.abs_le_supAbs t)))
    f.hasCompactSupport.mul_right

@[simp] theorem pointMul_apply (f g : LocalFun) (t : ℝ) : f.pointMul g t = f t * g t := rfl

@[simp] theorem sum_apply {ι : Type*} (S : Finset ι) (f : ι → LocalFun) (x : ℝ) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  change localSpace.subtype (∑ i ∈ S, f i) x = _
  rw [map_sum, Finset.sum_apply]
  rfl

/-- Interval indicator in the domain of the local integral. -/
def windowOne (a b : ℝ) : LocalFun :=
  ofIcc ((Icc a b).indicator (fun _ ↦ (1 : ℝ))) a b 1
    (fun x ↦ by by_cases hx : x ∈ Icc a b <;> simp [hx])
    (support_subset_iff'.mpr fun x hx ↦ indicator_of_notMem hx _)

@[simp] theorem windowOne_apply (a b x : ℝ) :
    windowOne a b x = (Icc a b).indicator (fun _ ↦ (1 : ℝ)) x := rfl

end LocalFun

private theorem support_shift_window {V : Type*} [Zero V] {f : ℝ → V} {l r h : ℝ}
    (hs : support f ⊆ Icc l r) (hh : |h| ≤ 1) :
    support (fun t ↦ f (t+h)) ⊆ Icc (l-1) (r+1) := by
  intro t ht
  obtain ⟨hl, hr⟩ := hs (show t+h ∈ support f from ht)
  obtain ⟨hn, hp⟩ := abs_le.mp hh
  constructor <;> linarith


/-- Bounded compactly supported Hilbert-valued functions, without measurability. -/
def localVecSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (ℝ → E) where
  carrier := {F | (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) ∧ HasCompactSupport F}
  zero_mem' := ⟨⟨0, by simp⟩, .zero⟩
  add_mem' := by
    rintro F G ⟨⟨C, hC⟩, hF⟩ ⟨⟨D, hD⟩, hG⟩
    exact ⟨⟨C + D, fun x ↦ (norm_add_le (F x) (G x)).trans (add_le_add (hC x) (hD x))⟩,
      hF.add hG⟩
  smul_mem' := by
    rintro r F ⟨⟨C, hC⟩, hF⟩
    exact ⟨⟨‖r‖ * C, fun x ↦ (norm_smul r (F x)).le.trans
      (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg r))⟩, HasCompactSupport.smul_left hF⟩

abbrev LocalVec (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(localVecSpace E)

namespace LocalVec
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance : CoeFun (LocalVec E) (fun _ ↦ ℝ → E) := ⟨Subtype.val⟩

@[ext] theorem ext {F G : LocalVec E} (h : ∀ x, F x = G x) : F = G := Subtype.ext (funext h)

@[simp] theorem add_apply (F G : LocalVec E) (x : ℝ) : (F + G) x = F x + G x := rfl
@[simp] theorem smul_apply (r : ℝ) (F : LocalVec E) (x : ℝ) : (r • F) x = r • F x := rfl

@[simp] theorem sum_apply {ι : Type*} (S : Finset ι) (F : ι → LocalVec E) (x : ℝ) :
    (∑ i ∈ S, F i) x = ∑ i ∈ S, F i x := by
  change (localVecSpace E).subtype (∑ i ∈ S, F i) x = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem exists_bound (F : LocalVec E) : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := F.property.1
theorem hasCompactSupport (F : LocalVec E) : HasCompactSupport (fun x ↦ F x) := F.property.2

theorem exists_Icc (F : LocalVec E) : ∃ a b : ℝ, support F ⊆ Icc a b := by
  obtain ⟨a, ha⟩ := F.hasCompactSupport.isCompact.bddBelow
  obtain ⟨b, hb⟩ := F.hasCompactSupport.isCompact.bddAbove
  exact ⟨a, b, fun _ hx ↦ ⟨ha ((subset_tsupport F) hx), hb ((subset_tsupport F) hx)⟩⟩

/-- Domain translation on local vector functions. -/
def translate (h : ℝ) (F : LocalVec E) : LocalVec E :=
  ⟨fun x ↦ F (x+h), (by obtain ⟨C, hC⟩ := F.exists_bound; exact ⟨C, fun x ↦ hC (x+h)⟩),
    F.hasCompactSupport.comp_homeomorph (Homeomorph.addRight h)⟩

@[simp] theorem translate_apply (h : ℝ) (F : LocalVec E) (x : ℝ) :
    translate h F x = F (x+h) := rfl

/-- Pair pointwise with a constant test vector. -/
def test (F : LocalVec E) (s : E) : LocalFun :=
  LocalFun.ofBounds (fun x ↦ ⟪F x, s⟫)
    (by obtain ⟨C, hC⟩ := F.exists_bound
        exact ⟨C * ‖s‖, fun x ↦ (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg s))⟩)
    (F.hasCompactSupport.comp_left (g := fun y : E ↦ ⟪y, s⟫) (inner_zero_left s))

@[simp] theorem test_apply (F : LocalVec E) (s : E) (x : ℝ) : F.test s x = ⟪F x, s⟫ := rfl

theorem support_test_subset (F : LocalVec E) (s : E) : support (F.test s) ⊆ support F := by
  intro x hx hn
  exact hx (by simp [hn])

/-- Pair two local vector functions pointwise. -/
def pointInner (F G : LocalVec E) : LocalFun :=
  LocalFun.ofBounds (fun x ↦ ⟪F x, G x⟫)
    (by obtain ⟨C, hC⟩ := F.exists_bound
        obtain ⟨D, hD⟩ := G.exists_bound
        exact ⟨C * D, fun x ↦ (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x)))⟩)
    (F.hasCompactSupport.comp₂_left G.hasCompactSupport (inner_zero_left (0 : E)))

@[simp] theorem pointInner_apply (F G : LocalVec E) (x : ℝ) :
    F.pointInner G x = ⟪F x, G x⟫ := rfl

private def dualLinear (F : LocalVec E) : E →ₗ[ℝ] ℝ where
  toFun s := B (F.test s)
  map_add' s t := by
    rw [← B.map_add]
    exact congrArg B (LocalFun.ext fun x ↦ inner_add_right ..)
  map_smul' r s := by
    change B _ = r • B _
    rw [← B.map_smul]
    exact congrArg B (LocalFun.ext fun x ↦ real_inner_smul_right ..)

theorem abs_B_test_le {F : LocalVec E} {a b C : ℝ} (hs : support F ⊆ Icc a b)
    (hb : ∀ x, ‖F x‖ ≤ C) (s : E) : |B (F.test s)| ≤ (localConstant a b * C) * ‖s‖ := by
  rw [mul_assoc]
  exact B_abs_le ((F.support_test_subset s).trans hs) (fun x ↦ (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg s)))

private def dual (F : LocalVec E) : E →L[ℝ] ℝ :=
  (dualLinear F).mkContinuousOfExistsBound (by
    obtain ⟨a, b, hs⟩ := F.exists_Icc
    obtain ⟨C, hC⟩ := F.exists_bound
    exact ⟨localConstant a b * C, fun s ↦ F.abs_B_test_le hs hC s⟩)

variable [CompleteSpace E]

/-- The weak local integral, constructed by the real Riesz representation theorem. -/
def weakB : LocalVec E →ₗ[ℝ] E where
  toFun F := (InnerProductSpace.toDual ℝ E).symm (dual F)
  map_add' F G := ext_inner_right ℝ fun s ↦ by
    simp only [inner_add_left, InnerProductSpace.toDual_symm_apply]
    change B ((F+G).test s) = B (F.test s) + B (G.test s)
    rw [← B.map_add]
    exact congrArg B (LocalFun.ext fun x ↦ inner_add_left ..)
  map_smul' r F := ext_inner_right ℝ fun s ↦ by
    simp only [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, RingHom.id_apply]
    change B ((r • F).test s) = r • B (F.test s)
    rw [← B.map_smul]
    exact congrArg B (LocalFun.ext fun x ↦ real_inner_smul_left ..)

@[simp] theorem inner_weakB (F : LocalVec E) (s : E) : ⟪weakB F, s⟫ = B (F.test s) :=
  InnerProductSpace.toDual_symm_apply

@[simp] theorem weakB_translate (h : ℝ) (F : LocalVec E) : weakB (translate h F) = weakB F := by
  apply ext_inner_right ℝ
  intro s
  rw [inner_weakB, inner_weakB, show (translate h F).test s = LocalFun.translate h (F.test s) from
    LocalFun.ext fun _ ↦ rfl, B_translate]

/-- The size bound uses the actual supremum norm on functions on a fixed window. -/
theorem norm_weakB_le {F : LocalVec E} {a b C : ℝ} (hs : support F ⊆ Icc a b)
    (hb : ∀ x, ‖F x‖ ≤ C) : ‖weakB F‖ ≤ localConstant a b * C := by
  change ‖(InnerProductSpace.toDual ℝ E).symm (dual F)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (dual F).opNorm_le_bound (mul_nonneg (le_max_right _ _) ((norm_nonneg _).trans (hb 0)))
    (fun s ↦ F.abs_B_test_le hs hb s)

omit [CompleteSpace E] in
/-- Cauchy–Schwarz for a constant test vector on a common support window. -/
theorem B_test_sq_le {F : LocalVec E} {a b : ℝ} (hs : support F ⊆ Icc a b) (s : E) :
    (B (F.test s))^2 ≤ (B (LocalFun.windowOne a b) * ‖s‖^2) * B (F.pointInner F) := by
  have hp (r : ℝ) : 0 ≤ B ((r*r*‖s‖^2) • LocalFun.windowOne a b +
      (2*r) • F.test s + F.pointInner F) := by
    apply B_nonneg
    intro x
    by_cases hx : x ∈ Icc a b
    · simp only [LocalFun.add_apply, LocalFun.smul_apply, LocalFun.windowOne_apply,
        indicator_of_mem hx, mul_one, test_apply, pointInner_apply, real_inner_self_eq_norm_sq]
      have ht := sq_nonneg ‖F x + r • s‖
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at ht
      linarith only [ht]
    · have hx0 := support_subset_iff'.mp hs x hx
      simp [hx, hx0]
  have hq (r : ℝ) : 0 ≤ (B (LocalFun.windowOne a b) * ‖s‖^2) * (r*r) +
      (2 * B (F.test s)) * r + B (F.pointInner F) := by
    have h := hp r
    simp only [map_add, map_smul, smul_eq_mul] at h
    linarith only [h]
  have h := discrim_le_zero hq
  rw [discrim] at h
  linarith only [h]

/-- Positivity of `B` yields the energy bound for the weak integral. The constant
is the `B`-mass of the common window; no identification with Lebesgue measure is needed. -/
theorem norm_weakB_sq_le {F : LocalVec E} {a b : ℝ} (hs : support F ⊆ Icc a b) :
    ‖weakB F‖^2 ≤ B (LocalFun.windowOne a b) * B (F.pointInner F) := by
  by_cases hz : weakB F = 0
  · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (B_nonneg fun x ↦ by by_cases h : x ∈ Icc a b <;> simp [h])
      (B_nonneg fun x ↦ real_inner_self_nonneg)
  · have h := B_test_sq_le hs (weakB F)
    rw [← inner_weakB, real_inner_self_eq_norm_sq] at h
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp
    linarith only [h]

omit [CompleteSpace E] in
/-- Expand the energy of a finite sum into all its ordered pairings. -/
theorem B_pointInner_sum {ι : Type*} (S : Finset ι) (F : ι → LocalVec E) :
    B ((∑ i ∈ S, F i).pointInner (∑ j ∈ S, F j)) =
      ∑ i ∈ S, ∑ j ∈ S, B ((F i).pointInner (F j)) := by
  have he : (∑ i ∈ S, F i).pointInner (∑ j ∈ S, F j) =
      ∑ i ∈ S, ∑ j ∈ S, (F i).pointInner (F j) := by
    apply LocalFun.ext
    intro x
    simp only [LocalFun.sum_apply, pointInner_apply, sum_apply, sum_inner, inner_sum]
    exact Finset.sum_comm
  simp only [he, map_sum]

omit [CompleteSpace E] in
@[simp] theorem B_pointInner_translate (h : ℝ) (F G : LocalVec E) :
    B ((translate h F).pointInner (translate h G)) = B (F.pointInner G) := by
  rw [show (translate h F).pointInner (translate h G) = LocalFun.translate h (F.pointInner G) from
    LocalFun.ext fun _ ↦ rfl, B_translate]

/-- Finite translate estimate: multiply the mean vector's squared norm by the
number of pairwise `B`-orthogonal translates in a fixed window. Equivalently,
the energy of the *normalized* finite sum is only a diagonal term divided by `S.card`. -/
theorem weakB_translate_bound {ι : Type*} {F : LocalVec E} {l r : ℝ}
    (hs : support F ⊆ Icc l r) (S : Finset ι) (hS : S.Nonempty) (h : ι → ℝ)
    (hsmall : ∀ i ∈ S, |h i| ≤ 1)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      B ((translate (h i) F).pointInner (translate (h j) F)) = 0) :
    (S.card : ℝ) * ‖weakB F‖^2 ≤ B (LocalFun.windowOne (l-1) (r+1)) * B (F.pointInner F) := by
  classical
  let G (i : ι) := translate (h i) F
  have hsup : support (∑ i ∈ S, G i : LocalVec E) ⊆ Icc (l-1) (r+1) := by
    apply support_subset_iff'.mpr
    intro x hx
    rw [sum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ support_subset_iff'.mp (support_shift_window hs (hsmall i hi)) x hx
  have hw : weakB (∑ i ∈ S, G i) = (S.card : ℝ) • weakB F := by
    simp [map_sum, G, Nat.cast_smul_eq_nsmul]
  have he : B ((∑ i ∈ S, G i).pointInner (∑ j ∈ S, G j)) = (S.card : ℝ) * B (F.pointInner F) := by
    rw [B_pointInner_sum]
    have hrow (i) (hi : i ∈ S) : (∑ j ∈ S, B ((G i).pointInner (G j))) = B (F.pointInner F) := by
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji ↦ hoff i hi j hj hji.symm)]
      exact B_pointInner_translate _ _ _
    rw [Finset.sum_eq_card_nsmul hrow, nsmul_eq_mul]
  have hcs := norm_weakB_sq_le hsup
  rw [hw, he, norm_smul, Real.norm_natCast] at hcs
  apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (Finset.card_pos.mpr hS) : (0 : ℝ) < S.card)).mp
  linarith only [hcs]

/-- If every two distinct translates in `[0,1]` are orthogonal for the `B`-form,
the weak integral vanishes. This involves no continuity of the vector function. -/
theorem weakB_eq_zero_of_orthogonal_translates (F : LocalVec E)
    (hoff : ∀ h ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (0:ℝ) 1, h ≠ k →
      B ((translate h F).pointInner (translate k F)) = 0) : weakB F = 0 := by
  obtain ⟨l, r, hs⟩ := F.exists_Icc
  let h (i : ℕ) : ℝ := ((i : ℝ) + 1)⁻¹
  have hI (i : ℕ) : h i ∈ Icc (0:ℝ) 1 :=
    ⟨by dsimp [h]; positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩
  have hinj : Injective h := by intro i j hij; simpa [h] using hij
  by_contra hz
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr hz)
  let C := B (LocalFun.windowOne (l-1) (r+1)) * B (F.pointInner F)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖weakB F‖^2)
  have hn' : C / ‖weakB F‖^2 < ((n+1 : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  have H := weakB_translate_bound hs (Finset.range (n+1)) ⟨0, by simp⟩ h
    (fun i _ ↦ (abs_of_nonneg (hI i).1).le.trans (hI i).2)
    (fun i _ j _ hij ↦ hoff _ (hI i) _ (hI j) (hinj.ne hij))
  rw [Finset.card_range] at H
  exact ((div_lt_iff₀ hpos).mp hn').not_ge H

end LocalVec
end HNLocalIntegral

namespace HNTemp
open Polynomial

/-- Distinct translates of a degree ≥ 2 polynomial have a nonconstant difference
of strictly smaller degree. -/
theorem natDegree_taylor_sub (P : Polynomial ℂ) (hP : 1 < P.natDegree) {h k : ℂ} (hhk : h ≠ k) :
    (taylor h P - taylor k P).natDegree = P.natDegree - 1 := by
  let n := P.natDegree - 1
  let L := hasseDeriv n P
  have hdL : L.natDegree = 1 := by dsimp [L]; rw [natDegree_hasseDeriv]; dsimp [n]; omega
  have hne : L.coeff 1 ≠ 0 := by
    rw [← hdL, coeff_natDegree, leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (by omega : 0 < L.natDegree)
  have hc : (taylor h P - taylor k P).coeff n ≠ 0 := by
    rw [coeff_sub, sub_ne_zero, taylor_coeff, taylor_coeff]
    change L.eval h ≠ L.eval k
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdL.le]
    conv_rhs => rw [eq_X_add_C_of_natDegree_le_one hdL.le]
    simpa [hne] using hhk
  have hlo := le_natDegree_of_ne_zero hc
  have hlt : (taylor h P - taylor k P).degree < (taylor h P).degree :=
    degree_sub_lt_left (by simp) (by simpa using ne_zero_of_natDegree_gt hP) (by simp)
  have hneQ : taylor h P - taylor k P ≠ 0 := by intro he; exact hc (by rw [he, coeff_zero])
  have := (natDegree_lt_natDegree_iff hneQ).mpr hlt
  rw [natDegree_taylor] at this
  dsimp [n] at hlo
  omega

end HNTemp

namespace HNTemp.Motion
open HNLocalIntegral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : HNTemp.Motion E)

/-- A local vector function with no regularity requirement on its phase. -/
def weightedOrbit (w : LocalFun) (p : ℝ → ℂ) (v : E) : LocalVec E :=
  ⟨fun t ↦ w t • M.U (p t) v,
    (by obtain ⟨C, hC⟩ := w.exists_bound
        exact ⟨C * ‖v‖, fun t ↦ by
          rw [norm_smul, Real.norm_eq_abs, (M.U _).norm_map]
          exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg v)⟩),
    HasCompactSupport.smul_right w.hasCompactSupport⟩

@[simp] theorem weightedOrbit_apply (w : LocalFun) (p : ℝ → ℂ) (v : E) (t : ℝ) :
    M.weightedOrbit w p v t = w t • M.U (p t) v := rfl

/-- Bundle `w(t) * ⟪U(p(t))v,s⟫` into the precise domain of `HNLocalIntegral.B`.
Only the weight must be bounded and compactly supported: `p` is entirely arbitrary. -/
def weightedInner (w : LocalFun) (p : ℝ → ℂ) (v s : E) : LocalFun :=
  (M.weightedOrbit w p v).test s

@[simp] theorem weightedInner_apply (w : LocalFun) (p : ℝ → ℂ) (v s : E) (t : ℝ) :
    M.weightedInner w p v s t = w t * inner ℝ (M.U (p t) v) s := real_inner_smul_left ..

theorem support_weightedOrbit_subset (w : LocalFun) (p : ℝ → ℂ) (v : E) :
    support (M.weightedOrbit w p v) ⊆ support w :=
  support_smul_subset_left _ _

theorem weightedOrbit_sub (w₁ w₂ : LocalFun) (p : ℝ → ℂ) (v : E) :
    M.weightedOrbit (w₁-w₂) p v = M.weightedOrbit w₁ p v - M.weightedOrbit w₂ p v :=
  LocalVec.ext fun x ↦ sub_smul (w₁ x) (w₂ x) _

section Affine
variable [CompleteSpace E]
open LocalVec (weakB)

/-- Applying a translation to the affine weak average just shifts the scalar weight
in the opposite direction. No continuity of `U` was used here. -/
theorem U_weakB_affine (w : LocalFun) (a b : ℂ) (v : E) (h : ℝ) :
    M.U (h • a) (weakB (M.weightedOrbit w (fun t ↦ t • a + b) v)) =
      weakB (M.weightedOrbit (LocalFun.translate (-h) w) (fun t ↦ t • a + b) v) := by
  apply ext_inner_right ℝ
  intro s
  rw [(M.U _).inner_map_eq_flip, LocalVec.inner_weakB, LocalVec.inner_weakB]
  rw [← B_translate h ((M.weightedOrbit (LocalFun.translate (-h) w) (fun t ↦ t • a + b) v).test s)]
  apply congrArg B <| LocalFun.ext fun t ↦ ?_
  have he : h • a + (t • a + b) = (t+h) • a + b := by rw [add_smul]; abel
  simp only [LocalFun.translate_apply, LocalVec.test_apply, weightedOrbit_apply, real_inner_smul_left,
    add_neg_cancel_right]
  rw [← (M.U (h • a)).inner_map_eq_flip, ← M.U_add, he]

/-- Compact continuous weights produce line-continuous vectors on affine orbits,
although the original orbit itself need not be measurable. -/
theorem weakB_affine_lineContinuous (w : LocalFun) (hw : Continuous (fun t ↦ w t))
    (a b : ℂ) (v : E) : M.LineContinuous a (weakB (M.weightedOrbit w (fun t ↦ t • a + b) v)) := by
  rw [M.lineContinuous_iff_tendsto, Metric.tendsto_nhds_nhds]
  obtain ⟨l, r, hs⟩ := w.exists_Icc
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt hε (localConstant (l-1) (r+1) * ‖v‖)
  have hu := w.hasCompactSupport.uniformContinuous_of_continuous hw
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hu η hη
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun {h} hh ↦ ?_⟩
  have hh' : |h| < min 1 δ := by simpa [Real.dist_eq] using hh
  have hh₁ : |-h| ≤ 1 := by simpa using (lt_of_lt_of_le hh' (min_le_left ..)).le
  let d := LocalFun.translate (-h) w - w
  have hd : support d ⊆ Icc (l-1) (r+1) := by
    apply support_subset_iff'.mpr
    intro x hx
    have h₁ := support_subset_iff'.mp (support_shift_window hs hh₁) x hx
    have h₂ := support_subset_iff'.mp (hs.trans (Icc_subset_Icc (by linarith) (by linarith))) x hx
    change w (x + -h) - w x = 0
    rw [h₁, h₂, sub_self]
  have hb (x : ℝ) : |d x| ≤ η := by
    have hx : dist (x + -h) x < δ := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hh' (min_le_right ..)
    exact (hclose hx).le
  rw [dist_eq_norm, M.U_weakB_affine, ← map_sub, ← M.weightedOrbit_sub]
  refine lt_of_le_of_lt (LocalVec.norm_weakB_le ((M.support_weightedOrbit_subset d _ v).trans hd)
    (C := η * ‖v‖) (fun x ↦ ?_)) ?_
  · rw [weightedOrbit_apply, norm_smul, Real.norm_eq_abs, (M.U _).norm_map]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg v)
  · linarith only [hηε]

/-- Vanishing of the affine-phase coefficient, for any nonzero slope. -/
theorem B_weightedInner_affine (hline : ∀ a : ℂ, a ≠ 0 → M.lineSpace a = ⊥)
    (a b : ℂ) (ha : a ≠ 0) (w : LocalFun) (hw : Continuous (fun t ↦ w t)) (v s : E) :
    B (M.weightedInner w (fun t ↦ t • a + b) v s) = 0 := by
  have h := (M.mem_lineSpace a _).mpr (M.weakB_affine_lineContinuous w hw a b v)
  rw [hline a ha, ClosedSubmodule.mem_bot] at h
  change B ((M.weightedOrbit w _ v).test s) = 0
  rw [← LocalVec.inner_weakB, h, inner_zero_left]

end Affine
/-- The ordered cross term has displacement `x-y` (both translations act on
vectors, rather than on the test functions). -/
theorem inner_U_U_sub (x y : ℂ) (v s : E) : ⟪M.U x v, M.U y s⟫ = ⟪M.U (x-y) v, s⟫ := by
  have he : x = y + (x-y) := by abel
  conv_lhs => rw [he, M.U_add, (M.U y).inner_map_map]

/-- The off-diagonal Gram entry of two shifts is a matrix coefficient with
*difference phase*, and product of translated weights. -/
theorem pointInner_translate_weightedOrbit (w : LocalFun) (p : ℝ → ℂ) (v : E) (h k : ℝ) :
    (LocalVec.translate h (M.weightedOrbit w p v)).pointInner
        (LocalVec.translate k (M.weightedOrbit w p v)) =
      M.weightedInner ((LocalFun.translate h w).pointMul (LocalFun.translate k w))
        (fun t ↦ p (t+h) - p (t+k)) v v := by
  apply LocalFun.ext
  intro t
  simp only [LocalVec.pointInner_apply, LocalVec.translate_apply, weightedOrbit_apply,
    real_inner_smul_left, real_inner_smul_right, M.inner_U_U_sub, weightedInner_apply,
    LocalFun.pointMul_apply, LocalFun.translate_apply, mul_assoc, mul_left_comm]

open Polynomial
variable [CompleteSpace E]

/-- Local polynomial averaging without measurability: under the line-singularity
hypothesis the `B`-average of every continuously weighted matrix coefficient
along a nonconstant polynomial vanishes. -/
theorem B_weightedInner_poly (hline : ∀ a : ℂ, a ≠ 0 → M.lineSpace a = ⊥)
    (P : Polynomial ℂ) (hP : 0 < P.natDegree)
    (w : LocalFun) (hw : Continuous (fun t : ℝ ↦ w t)) (v s : E) :
    B (M.weightedInner w (fun t : ℝ ↦ P.eval (t : ℂ)) v s) = 0 := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P w v s with
  | h n IH =>
    by_cases h₁ : P.natDegree = 1
    · obtain ⟨a, b, h⟩ := exists_eq_X_add_C_of_natDegree_le_one h₁.le
      have ha : a ≠ 0 := by intro ha; simp [h, ha] at h₁
      have he : (fun t : ℝ ↦ P.eval (t : ℂ)) = fun t ↦ t • a + b := by
        funext t
        rw [h, eval_add, eval_mul, eval_C, eval_X, eval_C, Complex.real_smul, mul_comm a]
      rw [he]
      exact M.B_weightedInner_affine hline a b ha w hw v s
    · have h₂ : 1 < P.natDegree := by omega
      suffices hz : LocalVec.weakB (M.weightedOrbit w (fun t ↦ P.eval (t : ℂ)) v) = 0 by
        change B ((M.weightedOrbit w _ v).test s) = 0
        rw [← LocalVec.inner_weakB, hz, inner_zero_left]
      apply LocalVec.weakB_eq_zero_of_orthogonal_translates
      intro h _ k _ hhk
      rw [M.pointInner_translate_weightedOrbit]
      let Q := taylor (h:ℂ) P - taylor (k:ℂ) P
      have hd : Q.natDegree = P.natDegree - 1 := natDegree_taylor_sub P h₂ (Complex.ofReal_injective.ne hhk)
      have he : (fun t : ℝ ↦ P.eval ((t+h : ℝ) : ℂ) - P.eval ((t+k : ℝ) : ℂ)) =
          fun t : ℝ ↦ Q.eval (t : ℂ) := by
        funext t
        simp only [Q, eval_sub, taylor_eval, Complex.ofReal_add]
      rw [he]
      let W := (LocalFun.translate h w).pointMul (LocalFun.translate k w)
      have hW : Continuous (fun t ↦ W t) :=
        (hw.comp (continuous_id.add continuous_const)).mul (hw.comp (continuous_id.add continuous_const))
      exact IH Q.natDegree (by omega) Q (by omega) W hW v v rfl

/-- Vector version of `B_weightedInner_poly`. -/
theorem weakB_weightedOrbit_poly (hline : ∀ a : ℂ, a ≠ 0 → M.lineSpace a = ⊥)
    (P : Polynomial ℂ) (hP : 0 < P.natDegree)
    (w : LocalFun) (hw : Continuous (fun t : ℝ ↦ w t)) (v : E) :
    LocalVec.weakB (M.weightedOrbit w (fun t : ℝ ↦ P.eval (t : ℂ)) v) = 0 := by
  apply ext_inner_right ℝ
  intro s
  rw [LocalVec.inner_weakB, inner_zero_left]
  exact M.B_weightedInner_poly hline P hP w hw v s

end HNTemp.Motion
