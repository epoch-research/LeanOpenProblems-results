import Submission.TwoAxes

/-! # Transport of cospherical affine slices to lower-dimensional unit spheres -/

namespace Erdos1083.SphereSlice
open scoped Finset RealInnerProductSpace
open Finset Module EuclideanGeometry Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An origin-preserving isometric embedding into any finite Euclidean space of sufficiently
large dimension. -/
theorem exists_ambient_isometry {k : ℕ} (h : finrank ℝ E ≤ k) :
    ∃ f : E → EuclideanSpace ℝ (Fin k), (∀ x, ‖f x‖ = ‖x‖) ∧
      ∀ x y, dist (f x) (f y) = dist x y := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let v (i : Fin (finrank ℝ E)) := EuclideanSpace.single (Fin.castLE h i) (1:ℝ)
  have hv : Orthonormal ℝ v := EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective h)
  let f (x : E) := ∑ i, ⟪b i,x⟫ • v i
  have hf (x : E) : ‖f x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪∑ i, ⟪b i,x⟫ • v i, ∑ i, ⟪b i,x⟫ • v i⟫ = ⟪x,x⟫
    rw [hv.inner_sum]
    calc
      _ = ∑ i, ⟪x, b i⟫ * ⟪b i, x⟫ := sum_congr rfl (fun i _ => by
        simp only [starRingEnd_apply, star_trivial, real_inner_comm x])
      _ = _ := b.sum_inner_mul_inner _ _
  refine ⟨f,hf,fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← hf (x-y)]
  congr 1
  dsimp [f]
  simp only [inner_sub_right, sub_smul, sum_sub_distrib]

/-- Projection to `V` is an isometry on each affine coset of `V`. It maps any constant-norm
slice to a constant-norm set (the new radius may be zero). -/
theorem intrinsic_on_slice (Y : Finset E) (V : Submodule ℝ E) (a : E) {R : ℝ}
    (hR : ∀ y ∈ Y, ‖y‖ = R) :
    (∀ x ∈ TwoAxes.slice Y V a, ∀ y ∈ TwoAxes.slice Y V a,
      dist (V.orthogonalProjectionOnto x) (V.orthogonalProjectionOnto y) = dist x y) ∧
    ∀ x ∈ TwoAxes.slice Y V a, ∀ y ∈ TwoAxes.slice Y V a,
      ‖V.orthogonalProjectionOnto x‖ = ‖V.orthogonalProjectionOnto y‖ := by
  classical
  have hm {x y : E} (hx : x ∈ TwoAxes.slice Y V a) (hy : y ∈ TwoAxes.slice Y V a) :
      x-y ∈ V := by
    simpa only [sub_sub_sub_cancel_right] using V.sub_mem
      (TwoAxes.mem_slice.mp hx).2 (TwoAxes.mem_slice.mp hy).2
  constructor
  · intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, V.norm_orthogonalProjectionOnto_apply (hm hx hy)]
  · intro x hx y hy
    have hxy : Vᗮ.orthogonalProjectionOnto x = Vᗮ.orthogonalProjectionOnto y := by
      rw [← sub_eq_zero, ← map_sub, Submodule.orthogonalProjectionOnto_eq_zero_iff,
        Submodule.orthogonal_orthogonal]
      exact hm hx hy
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hx' := V.norm_sq_eq_add_norm_sq_projection x
    have hy' := V.norm_sq_eq_add_norm_sq_projection y
    rw [hxy, hR x (TwoAxes.mem_slice.mp hx).1] at hx'
    rw [hR y (TwoAxes.mem_slice.mp hy).1] at hy'
    linarith

/-- Metric similarities on the finite set preserve its cardinal and its number of distinct
nonzero distances. They need not be similarities on other points of the ambient space. -/
theorem similar_image {X U : Type*} [MetricSpace X] [MetricSpace U] [DecidableEq U]
    (Z : Finset X) (f : X → U) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x ∈ Z, ∀ y ∈ Z, dist (f x) (f y) = c * dist x y) :
    #(Z.image f) = #Z ∧ distinctDistances (Z.image f) = distinctDistances Z := by
  classical
  have inj : Set.InjOn f Z := by
    intro x hx y hy he
    have hz := hf x hx y hy
    rw [he, dist_self] at hz
    exact dist_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left hc.ne')
  have hD : distanceSet (Z.image f) = (distanceSet Z).image (c * ·) := by
    ext t
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨dist a b, mem_image.mpr ⟨(a,b),mem_offDiag.mpr
        ⟨ha,hb,fun h => hne (congrArg f h)⟩,rfl⟩,(hf a ha b hb).symm⟩
    · intro h
      obtain ⟨t, ht,rfl⟩ := mem_image.mp h
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp ht
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
      exact mem_image.mpr ⟨(f x,f y),mem_offDiag.mpr ⟨mem_image_of_mem _ hx,
        mem_image_of_mem _ hy,fun e => hne (inj hx hy e)⟩,hf x hx y hy⟩
  exact ⟨card_image_of_injOn inj, by
    rw [distinctDistances, distinctDistances, hD, card_image_of_injOn]
    exact (mul_right_injective₀ hc.ne').injOn⟩

/-- Every nonsingleton affine slice of a constant-norm set is similar to a subset of a
standard unit sphere. In particular its distance count, not merely its cardinality,
is exactly preserved by this operation. -/
theorem slice_unit_model {Y : Finset E} {R : ℝ} (hR : ∀ y ∈ Y, ‖y‖ = R)
    (V : Submodule ℝ E) (a : E) {k : ℕ} (hV : finrank ℝ V ≤ k)
    (hn : 1 < #(TwoAxes.slice Y V a)) :
    ∃ Z : Finset (EuclideanSpace ℝ (Fin k)), (∀ z ∈ Z, ‖z‖ = 1) ∧
      #Z = #(TwoAxes.slice Y V a) ∧ distinctDistances Z = distinctDistances (TwoAxes.slice Y V a) := by
  classical
  let S := TwoAxes.slice Y V a
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hn
  obtain ⟨hd,hr⟩ := intrinsic_on_slice Y V a hR
  let π := V.orthogonalProjectionOnto
  let r := ‖π x‖
  have hrad (z) (hz : z ∈ S) : ‖π z‖ = r := hr z hz x hx
  have hp : 0 < r := by
    by_contra! hh
    have hx0 : π x = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    have hy0 : π y = 0 := norm_eq_zero.mp (le_antisymm ((hrad y hy).le.trans hh) (norm_nonneg _))
    have hz : dist (π x) (π y) = dist x y := hd x hx y hy
    rw [hx0, hy0, dist_self] at hz
    exact hne (dist_eq_zero.mp hz.symm)
  obtain ⟨i, hir, hid⟩ := exists_ambient_isometry hV
  let f := fun x => r⁻¹ • i (π x)
  have hinv : ‖r⁻¹‖ = r⁻¹ := Real.norm_of_nonneg (inv_pos.mpr hp).le
  refine ⟨S.image f, ?_, similar_image S f (inv_pos.mpr hp) ?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    dsimp only [f]
    rw [norm_smul, hinv, hir, hrad _ hu, inv_mul_cancel₀ hp.ne']
  · intro u hu v hv
    dsimp only [f]
    rw [dist_smul₀, hinv, hid]
    exact congrArg _ (hd u hu v hv)

/-- Distinct distances are monotone under restriction to a subset. -/
theorem distinctDistances_mono {X : Type*} [MetricSpace X] {P Q : Finset X} (h : P ⊆ Q) :
    distinctDistances P ≤ distinctDistances Q := by
  classical
  apply card_le_card
  rintro _ ht
  obtain ⟨xy, hxy, rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hxy
  exact mem_image.mpr ⟨xy,mem_offDiag.mpr ⟨h hx,h hy,hn⟩,rfl⟩

/-- Finite input furnished by a lower-dimensional unit-sphere induction hypothesis.
`k` is the dimension of the ambient vector space, so the sphere has dimension `k-1`. -/
def SphereCap (k s M : ℕ) : Prop :=
  ∀ Z : Finset (EuclideanSpace ℝ (Fin k)), (∀ z ∈ Z, ‖z‖ = 1) → distinctDistances Z ≤ s → #Z ≤ M

/-- The point cap on a standard unit sphere bounds *every* cospherical affine fiber with
the same palette bound, of any radius, including empty and point spheres. -/
theorem card_slice_le {s M k : ℕ} (hcap : SphereCap k s M) (hM : 1 ≤ M)
    {Y : Finset E} {R : ℝ} (hR : ∀ y ∈ Y, ‖y‖ = R) (hs : distinctDistances Y ≤ s)
    (V : Submodule ℝ E) (a : E) (hV : finrank ℝ V ≤ k) : #(TwoAxes.slice Y V a) ≤ M := by
  by_cases hn : 1 < #(TwoAxes.slice Y V a)
  · obtain ⟨S, hr, hn, hp⟩ := slice_unit_model hR V a hV hn
    rw [← hn]
    exact hcap S hr (hp.le.trans ((distinctDistances_mono (TwoAxes.slice_subset ..)).trans hs))
  · omega

omit [FiniteDimensional ℝ E] in
/-- Fiber counting for cosets on an arbitrary finite set. -/
theorem card_le_cosets_mul (Y : Finset E) (V : Submodule ℝ E) {M : ℕ}
    (h : ∀ a ∈ Y, #(TwoAxes.slice Y V a) ≤ M) : #Y ≤ #(Y.image V.mkQ) * M := by
  classical
  calc
    _ = ∑ z ∈ Y.image V.mkQ, #{a ∈ Y | V.mkQ a = z} := card_eq_sum_card_image _ _
    _ ≤ ∑ _z ∈ Y.image V.mkQ, M := sum_le_sum (fun z hz => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      have heq : Y.filter (V.mkQ · = V.mkQ a) = TwoAxes.slice Y V a := by
        ext x
        simp only [mem_filter, TwoAxes.mem_slice, Submodule.mkQ_apply, Submodule.Quotient.eq]
      rw [heq]
      exact h a ha)
    _ = _ := by simp

/-- The small projection obstruction has at most two exceptional plane directions in rank
at most five. This is a statement about *all* planes, not just a given finite family. -/
theorem exists_bad_planes {Y : Finset E} {R : ℝ} (hR : ∀ y ∈ Y, ‖y‖ = R)
    {s T n₀ M₃ M₄ : ℕ} (hE : finrank ℝ E ≤ 5) (hs : distinctDistances Y ≤ s)
    (hs₃ : SphereCap 3 s M₃) (hs₄ : SphereCap 4 s M₄)
    (hM₃ : 1 ≤ M₃) (hM₄ : 1 ≤ M₄) (h₃ : 2 * M₃ < T^2) (h₄ : 2 * M₄ < T^2 * (T-2))
    (hT : T * (2*n₀) < #Y) :
    ∃ L : Finset (Submodule ℝ E), #L ≤ 2 ∧
      ∀ B : Submodule ℝ E, B ∈ L ↔ finrank ℝ B = 2 ∧ #(Y.image B.mkQ) ≤ n₀ := by
  classical
  let D : Set (Submodule ℝ E) := {B | finrank ℝ B = 2 ∧ #(Y.image B.mkQ) ≤ n₀}
  have hA (L : Finset (Submodule ℝ E)) (hL : (L : Set _) ⊆ D) : #L ≤ 2 := by
    apply TwoAxes.two_planes_only hE (fun B hb => (hL hb).1)
    intro B hB C hC hne
    refine TwoAxes.orthogonal_of_small_quotients (T := T) hR ?_ ?_ (hL hB).1 (hL hC).1 hne ?_
    · exact fun a _ U hd => (Nat.mul_le_mul_left 2 (card_slice_le hs₃ hM₃ hR hs U a hd)).trans_lt h₃
    · exact fun a _ U hd => (Nat.mul_le_mul_left 2 (card_slice_le hs₄ hM₄ hR hs U a hd)).trans_lt h₄
    · exact (Nat.mul_le_mul_left T (by linarith [(hL hB).2,(hL hC).2])).trans_lt hT
  have hD : D.Finite := by
    by_contra h
    obtain ⟨L,hL,h3⟩ := Set.Infinite.exists_subset_card_eq h 3
    have := hA L hL
    omega
  exact ⟨hD.toFinset,hA _ (by simp), by simp [D]⟩

/-- For any rank-at-most-one fiber, the exact endpoint cap is two without any palette
hypothesis. -/
theorem card_slice_le_two {Y : Finset E} {R : ℝ} (hR : ∀ y ∈ Y, ‖y‖ = R)
    (B : Submodule ℝ E) (a : E) (hB : finrank ℝ B ≤ 1) : #(TwoAxes.slice Y B a) ≤ 2 := by
  apply TwoAxes.card_le_two_of_displacements (L := B)
  · exact ⟨0,R,fun x hx => by simpa using hR x (TwoAxes.mem_slice.mp hx).1⟩
  · exact hB
  · intro x hx y hy
    simpa only [sub_sub_sub_cancel_right] using B.sub_mem (TwoAxes.mem_slice.mp hx).2
      (TwoAxes.mem_slice.mp hy).2

end Erdos1083.SphereSlice
