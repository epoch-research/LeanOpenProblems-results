import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite tests and normalized residuals for finite-parameter velocity models

No finiteness, countability, order, or decidable equality is assumed on the label type.
The finite test is algebraic. The projection is taken only *after* restriction and
scaling, using the Euclidean norm both across labels and within each velocity pair.
-/

namespace Erdos101.ModelResidual

noncomputable section

open Module

section Tests

variable {K I P V : Type*} [DivisionRing K] [AddCommGroup P] [Module K P]
  [AddCommGroup V] [Module K V]

/-- Observe a model on the finite roster `S`. -/
def restrictModel (M : P →ₗ[K] I → V) (S : Finset I) : P →ₗ[K] S → V :=
  LinearMap.pi fun i : S => (LinearMap.proj (i : I)).comp M

@[simp] theorem restrictModel_apply (M : P →ₗ[K] I → V) (S : Finset I) (a : P) (i : S) :
    restrictModel M S a i = M a i := rfl

theorem mem_ker_restrictModel {M : P →ₗ[K] I → V} {S : Finset I} {a : P} :
    a ∈ (restrictModel M S).ker ↔ ∀ i ∈ S, M a i = 0 :=
  ⟨fun h i hi => congrFun (LinearMap.mem_ker.mp h) ⟨i, hi⟩,
    fun h => LinearMap.mem_ker.mpr (funext fun i => h i i.property)⟩

theorem ker_le_ker_restrictModel (M : P →ₗ[K] I → V) (S : Finset I) :
    M.ker ≤ (restrictModel M S).ker :=
  fun _ h => mem_ker_restrictModel.mpr fun i _ => congrFun (LinearMap.mem_ker.mp h) i

theorem ker_restrictModel_antitone (M : P →ₗ[K] I → V) {S T : Finset I} (hST : S ⊆ T) :
    (restrictModel M T).ker ≤ (restrictModel M S).ker :=
  fun _ h => mem_ker_restrictModel.mpr fun i hi => mem_ker_restrictModel.mp h i (hST hi)

/-- No single coefficient vector fits all the labels in `S` simultaneously. -/
abbrev NoFit (M : P →ₗ[K] I → V) (w : I → V) (S : Finset I) : Prop :=
  ¬ ∃ a : P, ∀ i ∈ S, M a i = w i

theorem NoFit.mono {M : P →ₗ[K] I → V} {w : I → V} {S T : Finset I}
    (hS : NoFit M w S) (hST : S ⊆ T) : NoFit M w T :=
  fun ⟨a, ha⟩ => hS ⟨a, fun i hi => ha i (hST hi)⟩

variable [FiniteDimensional K P]

/-- Add one label per strict drop in the dimension of the unobserved kernel. -/
private theorem extend_test (M : P →ₗ[K] I → V) (S : Finset I) :
    ∃ T : Finset I, S ⊆ T ∧ T.card + finrank K M.ker ≤ S.card + finrank K (restrictModel M S).ker ∧
      (restrictModel M T).ker = M.ker := by
  classical
  by_cases he : (restrictModel M S).ker = M.ker
  · exact ⟨S, Finset.Subset.rfl, by rw [he], he⟩
  · obtain ⟨p, hp, hbad⟩ := SetLike.not_le_iff_exists.mp
      (fun h => he (le_antisymm h (ker_le_ker_restrictModel M S)))
    obtain ⟨j, hj⟩ : ∃ j : I, M p j ≠ 0 := by
      by_contra! hz
      exact hbad (LinearMap.mem_ker.mpr (funext hz))
    have hST := Finset.subset_insert j S
    have hlt : (restrictModel M (insert j S)).ker < (restrictModel M S).ker :=
      lt_of_le_not_ge (ker_restrictModel_antitone M hST) fun h =>
        hj (mem_ker_restrictModel.mp (h hp) j (Finset.mem_insert_self j S))
    have hdrop := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨T, hT, hc, hk⟩ := extend_test M (insert j S)
    exact ⟨T, hST.trans hT, by have := Finset.card_insert_le j S; omega, hk⟩
termination_by finrank K (restrictModel M S).ker

/-- One roster of at most `rank M` labels detects the entire model kernel and rank;
any larger finite observation still does so. No injectivity hypothesis on `M`. -/
theorem exists_rank_test (M : P →ₗ[K] I → V) :
    ∃ S : Finset I, S.card ≤ finrank K (LinearMap.range M) ∧ ∀ T : Finset I, S ⊆ T →
      (restrictModel M T).ker = M.ker ∧
        finrank K (LinearMap.range (restrictModel M T)) = finrank K (LinearMap.range M) := by
  obtain ⟨S, -, hc, hk⟩ := extend_test M ∅
  simp only [Finset.card_empty, zero_add] at hc
  have hdim := M.finrank_range_add_finrank_ker
  have hsub := Submodule.finrank_le (restrictModel M ∅).ker
  refine ⟨S, by omega, fun T hST => ?_⟩
  have he := le_antisymm ((ker_restrictModel_antitone M hST).trans hk.le)
    (ker_le_ker_restrictModel M T)
  have hr := (restrictModel M T).finrank_range_add_finrank_ker
  rw [he] at hr
  exact ⟨he, Nat.add_right_cancel (hr.trans hdim.symm)⟩

/-- In particular a finite family of independent arrays stays independent on every
roster containing a single test roster of size at most the number of arrays. -/
theorem exists_independent_test {D : Type*} [Fintype D] {g : D → I → V} (hg : LinearIndependent K g) :
    ∃ S : Finset I, S.card ≤ Fintype.card D ∧ ∀ T : Finset I, S ⊆ T →
      LinearIndependent K (fun j : D => fun i : T => g j i) := by
  let M := Fintype.linearCombination K g
  have hM : Function.Injective M := hg.fintypeLinearCombination_injective
  obtain ⟨S, hc, hS⟩ := exists_rank_test M
  rw [LinearMap.finrank_range_of_inj hM, Module.finrank_fintype_fun_eq_card] at hc
  refine ⟨S, hc, fun T hST => ?_⟩
  have he : Fintype.linearCombination K (fun j : D => fun i : T => g j i) = restrictModel M T := by
    ext a i
    simp only [M, restrictModel_apply, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
  rw [linearIndependent_iff_injective_fintypeLinearCombination, ← LinearMap.ker_eq_bot, he,
    (hS T hST).1, LinearMap.ker_eq_bot]
  exact hM

/-- At most one extra label beyond a rank test is needed to witness nonmembership;
the *same* roster thus witnesses both facts. -/
theorem exists_noFit_rank_test {M : P →ₗ[K] I → V} {w : I → V} (hw : w ∉ LinearMap.range M) :
    ∃ S : Finset I, S.card ≤ finrank K (LinearMap.range M) + 1 ∧ NoFit M w S ∧
      ∀ T : Finset I, S ⊆ T → (restrictModel M T).ker = M.ker ∧
        finrank K (LinearMap.range (restrictModel M T)) = finrank K (LinearMap.range M) := by
  classical
  obtain ⟨S, hc, hS⟩ := exists_rank_test M
  by_cases hn : NoFit M w S
  · exact ⟨S, by omega, hn, hS⟩
  obtain ⟨a, ha⟩ := not_not.mp hn
  have hne : M a ≠ w := fun h => hw ⟨a, h⟩
  obtain ⟨j, hj⟩ : ∃ j, M a j ≠ w j := by
    by_contra! h
    exact hne (funext h)
  refine ⟨insert j S, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hc _), ?_,
    fun T hST => hS T ((Finset.subset_insert j S).trans hST)⟩
  rintro ⟨b, hb⟩
  have hab : restrictModel M S a = restrictModel M S b := funext fun i =>
    (ha i i.property).trans (hb i (Finset.mem_insert_of_mem i.property)).symm
  have hker := (restrictModel M S).sub_mem_ker_iff.mpr hab
  rw [(hS S Finset.Subset.rfl).1] at hker
  exact hj ((congrFun (M.sub_mem_ker_iff.mp hker) j).trans (hb j (Finset.mem_insert_self j S)))

/-- If `w` is outside the global model, at most `rank M + 1` labels already refute
simultaneous fitting. -/
theorem exists_noFit {M : P →ₗ[K] I → V} {w : I → V} (hw : w ∉ LinearMap.range M) :
    ∃ S : Finset I, S.card ≤ finrank K (LinearMap.range M) + 1 ∧ NoFit M w S := by
  obtain ⟨S, hc, hn, -⟩ := exists_noFit_rank_test hw
  exact ⟨S, hc, hn⟩

/-- The local-to-global criterion in plain array syntax. -/
theorem mem_range_iff_finite_fits (M : P →ₗ[K] I → V) (w : I → V) :
    w ∈ LinearMap.range M ↔ ∀ S : Finset I, ∃ a : P, ∀ i ∈ S, M a i = w i := by
  constructor
  · rintro ⟨a, rfl⟩ S
    exact ⟨a, fun _ _ => rfl⟩
  · intro h
    by_contra hn
    obtain ⟨S, -, hS⟩ := exists_noFit hn
    exact hS (h S)

end Tests

section EuclideanWindow

variable {I J P : Type*} [AddCommGroup P] [Module ℝ P]

/-- Real Euclidean L² of pairs on `J` (in use, `J = ↥T` for a finset `T`).
The ordinary Pi and Prod sup norms are not the desired norms. -/
abbrev Window (J : Type*) := PiLp 2 fun _ : J => WithLp 2 (ℝ × ℝ)

/-- Forget both L² wrappers; `coords J x` is an ordinary array of real pairs. -/
def coords (J : Type*) : Window J ≃ₗ[ℝ] (J → ℝ × ℝ) :=
  (WithLp.linearEquiv 2 ℝ _).trans (LinearEquiv.piCongrRight fun _ => WithLp.linearEquiv 2 ℝ _)

@[simp] theorem coords_apply (x : Window J) (i : J) : coords J x i = (x i).ofLp := rfl

theorem inner_eq_dot [Fintype J] (x y : Window J) :
    inner ℝ x y = ∑ i : J, ((coords J x i).1 * (coords J y i).1 +
      (coords J x i).2 * (coords J y i).2) := by
  simp only [PiLp.inner_apply, WithLp.prod_inner_apply, Real.inner_apply, coords_apply]

theorem energy_eq_norm_sq [Fintype J] (x : Window J) :
    (∑ i : J, ((coords J x i).1 ^ 2 + (coords J x i).2 ^ 2)) = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  simp only [pow_two]

/-- The second (ordinate/intercept) coordinate alone is divided by `R`. -/
def scalePair (R : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1, p.2 / R)
  map_add' x y := Prod.ext rfl (add_div x.2 y.2 R)
  map_smul' c x := Prod.ext rfl (mul_div_assoc c x.2 R)

/-- Scaled restriction, as a plain pair array indexed by the retained labels. -/
def scaledArray (T : Finset I) (R : ℝ) : (I → ℝ × ℝ) →ₗ[ℝ] T → ℝ × ℝ :=
  ((scalePair R).compLeft T).comp (restrictModel .id T)

@[simp] theorem scaledArray_apply (T : Finset I) (R : ℝ) (w : I → ℝ × ℝ) (i : T) :
    scaledArray T R w i = ((w i).1, (w i).2 / R) := rfl

/-- Scaled restriction in the Euclidean window used for inner products and projection. -/
def observe (T : Finset I) (R : ℝ) : (I → ℝ × ℝ) →ₗ[ℝ] Window T :=
  (coords T).symm.toLinearMap.comp (scaledArray T R)

@[simp] theorem coords_observe (T : Finset I) (R : ℝ) (w : I → ℝ × ℝ) :
    coords T (observe T R w) = scaledArray T R w := rfl

theorem observe_eq_iff {T : Finset I} {R : ℝ} (hR : R ≠ 0) {x y : I → ℝ × ℝ} :
    observe T R x = observe T R y ↔ ∀ i ∈ T, x i = y i := by
  constructor
  · intro he i hi
    have hp := congrFun (congrArg (coords T) he) ⟨i, hi⟩
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    exact Prod.ext h₁ ((div_left_inj' hR).mp h₂)
  · intro h
    apply (coords T).injective
    funext i
    simp only [coords_observe, scaledArray_apply, h i i.property]

/-- All scaled model restrictions, allowing every parameter (not just a chosen list). -/
def modelSpace (M : P →ₗ[ℝ] I → ℝ × ℝ) (T : Finset I) (R : ℝ) : Submodule ℝ (Window T) :=
  LinearMap.range ((observe T R).comp M)

theorem observe_mem_modelSpace_iff (M : P →ₗ[ℝ] I → ℝ × ℝ) (w : I → ℝ × ℝ) (T : Finset I)
    {R : ℝ} (hR : R ≠ 0) : observe T R w ∈ modelSpace M T R ↔ ∃ a : P, ∀ i ∈ T, M a i = w i :=
  ⟨fun ⟨a, ha⟩ => ⟨a, (observe_eq_iff hR).mp ha⟩,
    fun ⟨a, ha⟩ => ⟨a, (observe_eq_iff hR).mpr ha⟩⟩

/-- Nonzero scaling preserves the kernel of the unscaled restricted map. -/
theorem ker_observe_comp (M : P →ₗ[ℝ] I → ℝ × ℝ) (T : Finset I) {R : ℝ} (hR : R ≠ 0) :
    ((observe T R).comp M).ker = (restrictModel M T).ker := by
  ext a
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← (observe T R).map_zero, observe_eq_iff hR,
    mem_ker_restrictModel]
  rfl

theorem finrank_modelSpace [FiniteDimensional ℝ P] (M : P →ₗ[ℝ] I → ℝ × ℝ) (T : Finset I)
    {R : ℝ} (hR : R ≠ 0) :
    finrank ℝ (modelSpace M T R) = finrank ℝ (LinearMap.range (restrictModel M T)) := by
  have hr := ((observe T R).comp M).finrank_range_add_finrank_ker
  rw [ker_observe_comp M T hR] at hr
  exact Nat.add_right_cancel (hr.trans (restrictModel M T).finrank_range_add_finrank_ker.symm)

/-- Subtract the *orthogonal* projection of the scaled data onto the *scaled* model. -/
def residual (M : P →ₗ[ℝ] I → ℝ × ℝ) (w : I → ℝ × ℝ) (T : Finset I) (R : ℝ) : Window T :=
  observe T R w - (modelSpace M T R).starProjection (observe T R w)

/-- Factor which makes the **sum of squares** equal to `R`, not `R²`. -/
def gain (M : P →ₗ[ℝ] I → ℝ × ℝ) (w : I → ℝ × ℝ) (T : Finset I) (R : ℝ) : ℝ :=
  Real.sqrt R / ‖residual M w T R‖

/-- Positively normalized on any positive-scale window witnessing nonmembership. -/
def normalized (M : P →ₗ[ℝ] I → ℝ × ℝ) (w : I → ℝ × ℝ) (T : Finset I) (R : ℝ) : Window T :=
  gain M w T R • residual M w T R

/-- Same canonical vector as `normalized`, returned as a plain array. -/
def normalizedArray (M : P →ₗ[ℝ] I → ℝ × ℝ) (w : I → ℝ × ℝ) (T : Finset I) (R : ℝ) : T → ℝ × ℝ :=
  coords T (normalized M w T R)

variable {M : P →ₗ[ℝ] I → ℝ × ℝ} {w : I → ℝ × ℝ} {S T : Finset I} {R : ℝ}

theorem residual_ne_zero (hT : NoFit M w T) (hR : R ≠ 0) : residual M w T R ≠ 0 := by
  intro hz
  exact hT ((observe_mem_modelSpace_iff M w T hR).mp
    (Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm))

theorem gain_pos (hT : NoFit M w T) (hR : 0 < R) : 0 < gain M w T R :=
  div_pos (Real.sqrt_pos.mpr hR) (norm_pos_iff.mpr (residual_ne_zero hT hR.ne'))

theorem normalized_norm_sq (hT : NoFit M w T) (hR : 0 < R) : ‖normalized M w T R‖ ^ 2 = R := by
  rw [normalized, norm_smul, Real.norm_eq_abs, abs_of_pos (gain_pos hT hR), gain,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (residual_ne_zero hT hR.ne')), Real.sq_sqrt hR.le]

theorem normalized_orthogonal : normalized M w T R ∈ (modelSpace M T R)ᗮ :=
  (modelSpace M T R)ᗮ.smul_mem _ (Submodule.sub_starProjection_mem_orthogonal _)

theorem normalized_inner_model (a : P) : inner ℝ (normalized M w T R) (observe T R (M a)) = 0 :=
  (Submodule.mem_orthogonal' _ _).mp normalized_orthogonal _ ⟨a, rfl⟩

theorem normalized_mem {U : Submodule ℝ (Window T)} (hw : observe T R w ∈ U)
    (hM : modelSpace M T R ≤ U) : normalized M w T R ∈ U :=
  U.smul_mem _ (U.sub_mem hw (hM ((modelSpace M T R).starProjection_apply_mem _)))

/-- There really is a parameter giving the projection, even for a redundant model. -/
theorem exists_projection_parameter (M : P →ₗ[ℝ] I → ℝ × ℝ) (w : I → ℝ × ℝ) (T : Finset I) (R : ℝ) :
    ∃ a : P, observe T R (M a) = (modelSpace M T R).starProjection (observe T R w) :=
  (modelSpace M T R).starProjection_apply_mem _

/-- The Euclidean answer lifts to a single scaled difference of original global arrays.
No uniqueness of the coefficient, or of the lift outside the retained roster, is required. -/
theorem exists_raw_lift (M : P →ₗ[ℝ] I → ℝ × ℝ) (w : I → ℝ × ℝ) (T : Finset I) (R : ℝ) :
    ∃ a : P, normalized M w T R = observe T R (gain M w T R • (w - M a)) := by
  obtain ⟨a, ha⟩ := exists_projection_parameter M w T R
  exact ⟨a, by rw [map_smul, map_sub, ha]; rfl⟩

/-- Original (unscaled) homogeneous linear constraints are preserved in the image
of their common solution space under the actual scaled observation. -/
theorem normalized_mem_map {F : Submodule ℝ (I → ℝ × ℝ)} (hw : w ∈ F) (hM : LinearMap.range M ≤ F) :
    normalized M w T R ∈ F.map (observe T R) := by
  obtain ⟨a, ha⟩ := exists_raw_lift M w T R
  exact ⟨_, F.smul_mem _ (F.sub_mem hw (hM ⟨a, rfl⟩)), ha.symm⟩

/-- Plain-array specification on the retained roster. No norm, projection, `WithLp`
coercions, or ambient global-label sums are needed to use the fields. -/
structure ArraySpec (M : P →ₗ[ℝ] I → ℝ × ℝ) (w : I → ℝ × ℝ) (T : Finset I) (R : ℝ)
    (z : T → ℝ × ℝ) : Prop where
  correction : ∃ (c : ℝ) (a : P), 0 < c ∧ z = c • (scaledArray T R w - scaledArray T R (M a))
  energy : (∑ i : T, ((z i).1 ^ 2 + (z i).2 ^ 2)) = R
  orthogonal : ∀ b : P, (∑ i : T, ((z i).1 * (M b i).1 + (z i).2 * ((M b i).2 / R))) = 0

/-- Pointwise form, without any Pi/Prod module operations. -/
theorem ArraySpec.correction_apply {z : T → ℝ × ℝ} (H : ArraySpec M w T R z) :
    ∃ c > (0 : ℝ), ∃ a : P, ∀ i : T, z i =
      (c * ((w i).1 - (M a i).1), c * ((w i).2 / R - (M a i).2 / R)) := by
  obtain ⟨c, a, hc, rfl⟩ := H.correction
  exact ⟨c, hc, a, fun _ => rfl⟩

/-- In particular, the common kernel of any family of linear rows is retained. -/
theorem ArraySpec.mem {z : T → ℝ × ℝ} (H : ArraySpec M w T R z) {U : Submodule ℝ (T → ℝ × ℝ)}
    (hw : scaledArray T R w ∈ U) (hM : ∀ a : P, scaledArray T R (M a) ∈ U) : z ∈ U := by
  obtain ⟨c, a, -, rfl⟩ := H.correction
  exact U.smul_mem c (U.sub_mem hw (hM a))

/-- On any finite enlargement of a witness, the canonical projection residual has
all the stated array properties. No finite-dimensionality is needed once given a witness. -/
theorem arraySpec_of_noFit (hS : NoFit M w S) (hST : S ⊆ T) (hR : 0 < R) :
    ArraySpec M w T R (normalizedArray M w T R) := by
  have hT := NoFit.mono hS hST
  constructor
  · obtain ⟨a, ha⟩ := exists_raw_lift M w T R
    refine ⟨gain M w T R, a, gain_pos hT hR, ?_⟩
    rw [normalizedArray, ha, coords_observe, map_smul, map_sub]
  · exact (energy_eq_norm_sq _).trans (normalized_norm_sq hT hR)
  · intro b
    exact (inner_eq_dot _ _).symm.trans (normalized_inner_model b)

/-- End-to-end finite window normalization, with a fixed obstruction roster for all
larger windows and all positive real scales. -/
theorem finite_normalization [FiniteDimensional ℝ P] (hw : w ∉ LinearMap.range M) :
    ∃ S : Finset I, S.card ≤ finrank ℝ (LinearMap.range M) + 1 ∧ NoFit M w S ∧
      ∀ (T : Finset I), S ⊆ T → ∀ (R : ℝ), 0 < R → ArraySpec M w T R (normalizedArray M w T R) := by
  obtain ⟨S, hc, hS⟩ := exists_noFit hw
  exact ⟨S, hc, hS, fun _ hST _ hR => arraySpec_of_noFit hS hST hR⟩

end EuclideanWindow

end

end Erdos101.ModelResidual
