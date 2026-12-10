import Submission.SphericalExceptional

/-! # Maximal-null clipping from pairwise congruence, without equations for the plane

A clique of actual charted labels is realized by a single physical motion. For a
clique of full affine-difference rays we recover this conclusion *including the pin*,
even with nonzero label-wise normalizations and tests over a scalar extension.
All statements admit subfamilies of arbitrary tags (which need not be the whole
cloud or a product). The high-motion test uses the physical cloud throughout.
-/

namespace Erdos1083.CongruenceClipping

open SphericalCoordinates ExceptionalCover

variable {n : ℕ} {X Γ ι K : Type*}

/-- Physical realizability of the isometries of a split chart. No converse is needed. -/
structure Chart (n : ℕ) (P : Finset X) (act : Γ → X → X) where
  x : X × X → E n
  y : X × X → E n
  faithful : ∀ H, Function.Injective (act H)
  realize : ∀ g : AffMotion n, ∃ H : Γ, ∀ p ∈ P ×ˢ P, g (x p) = y p → Hits act H p

section Tests

variable [Field K]

/-- Squared displacement over the constants field or its extension, not a Hermitian form. -/
def sqDiff (x y : Fin n → K) : K := ∑ j, (x j - y j)^2

variable (ρ : ℝ →+* K)

/-- The compatibility of coordinate scalar extension with literal Euclidean lengths. -/
theorem sqDiff_co (x y : E n) : sqDiff (ρ ∘ x.ofLp) (ρ ∘ y.ofLp) = ρ (dist x y ^ 2) := by
  simp only [sqDiff,Function.comp_apply,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs,map_sum,map_pow,map_sub]

/-- The point form of the maximal-null hypothesis on a tagged subfamily. -/
def PointCongruent (a b : ι → Fin n → K) (Z : Finset ι) : Prop :=
  ∀ i ∈ Z, ∀ j ∈ Z, sqDiff (a i) (a j) = sqDiff (b i) (b j)

/-- Pairwise congruence on *all* points of the owned rays, including zero. -/
def RayCongruent (u v : ι → Fin n → K) (Z : Finset ι) : Prop :=
  ∀ i ∈ Z, ∀ r : K, ∀ j ∈ Z, ∀ t : K, sqDiff (r • u i) (t • u j) = sqDiff (r • v i) (t • v j)

/-- Simultaneous multiplication of the two ends by a single arbitrary nonzero scalar per tag. -/
def Normalized (u v a b : ι → Fin n → K) (Z : Finset ι) : Prop :=
  ∀ i ∈ Z, ∃ c : K, c ≠ 0 ∧ u i = c • a i ∧ v i = c • b i

/-- Descaling is legitimate tag by tag because both scalar parameters in the hypothesis are free. -/
theorem RayCongruent.descale {u v a b : ι → Fin n → K} {Z : Finset ι}
    (h : RayCongruent u v Z) (hc : Normalized u v a b Z) : RayCongruent a b Z := by
  intro i hi r j hj t
  obtain ⟨ci,hci,hui,hvi⟩ := hc i hi
  obtain ⟨cj,hcj,huj,hvj⟩ := hc j hj
  simpa only [hui,hvi,huj,hvj,smul_smul,div_mul_cancel₀ r hci,div_mul_cancel₀ t hcj]
    using h i hi (r/ci) j hj (t/cj)

theorem sqDiff_sub (x y c : Fin n → K) : sqDiff (x-c) (y-c) = sqDiff x y := by
  simp only [sqDiff,Pi.sub_apply,sub_sub_sub_cancel_right]

theorem sqDiff_zero (x c : Fin n → K) : sqDiff (x-c) 0 = sqDiff x c := by
  simp only [sqDiff,Pi.sub_apply,Pi.zero_apply,sub_zero]

theorem sqDiff_comm (x y : Fin n → K) : sqDiff x y = sqDiff y x := by
  exact Finset.sum_congr rfl fun j _ => by ring


variable {k : Type*} [Field k] [CharZero k] [Algebra k K]

theorem PointCongruent.of_rel {a b : ι → Fin n → K} {Z : Finset ι} (W : WittPivot.Plane k (Fin n))
    (h : ∀ i∈Z, W.Rel (a i) (b i)) : PointCongruent a b Z :=
  fun i hi j hj => W.eq_sum_sq (h i hi) (h j hj)

theorem RayCongruent.of_rel {u v : ι → Fin n → K} {Z : Finset ι} (W : WittPivot.Plane k (Fin n))
    (h : ∀ i∈Z, ∀ t : K, W.Rel (t • u i) (t • v i)) : RayCongruent u v Z :=
  fun i hi r j hj t => W.eq_sum_sq (h i hi r) (h j hj t)

end Tests

namespace Chart

variable {P : Finset X} {act : Γ → X → X} (C : Chart n P act)
variable [Field K] (ρ : ℝ →+* K)

/-- Scalar extension, at a physical tag. -/
def a (p : X × X) : Fin n → K := ρ ∘ (C.x p).ofLp

/-- Scalar extension, at a physical tag. -/
def b (p : X × X) : Fin n → K := ρ ∘ (C.y p).ofLp

/-- Congruent pairs in the chart are simultaneously matched by one physical motion. -/
theorem matches_of_point {Z : Finset ι} (tag : ι → X × X) (hP : ∀ i∈Z, tag i ∈ P ×ˢ P)
    (hc : PointCongruent (C.a ρ ∘ tag) (C.b ρ ∘ tag) Z) :
    ∃ H, ∀ i∈Z, Hits act H (tag i) := by
  let A := (fun i => (C.x (tag i),C.y (tag i))) '' (↑Z : Set ι)
  have h : ∀ p∈A, ∀ q∈A, NullPairs.EqualDist p q := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    apply ρ.injective
    simpa only [Function.comp_apply,a,b,sqDiff_co] using hc i hi j hj
  obtain ⟨g,hg⟩ := NullPairs.exists_motion h
  obtain ⟨H,hH⟩ := C.realize g
  exact ⟨H, fun i hi => hH _ (hP i hi) (hg _ ⟨i,hi,rfl⟩)⟩

/-- A full-ray null clique yields one actual motion incident with the pin and all marked tags. -/
theorem matches_of_ray {p : X × X} (hp : p∈P×ˢP) {Z : Finset ι} (tag : ι → X × X)
    (hP : ∀ i∈Z, tag i ∈ P×ˢP) (u v : ι → Fin n → K)
    (hc : Normalized u v (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    (hr : RayCongruent u v Z) : ∃ H, Hits act H p ∧ ∀ i∈Z, Hits act H (tag i) := by
  classical
  have h := hr.descale hc
  have h₁ (i) (hi : i∈Z) : sqDiff (C.a ρ (tag i)) (C.a ρ p) = sqDiff (C.b ρ (tag i)) (C.b ρ p) := by
    simpa only [one_smul,zero_smul,sqDiff_zero] using h i hi 1 i hi 0
  have h₂ (i) (hi : i∈Z) (j) (hj : j∈Z) : sqDiff (C.a ρ (tag i)) (C.a ρ (tag j)) =
      sqDiff (C.b ρ (tag i)) (C.b ρ (tag j)) := by
    simpa only [one_smul,sqDiff_sub] using h i hi 1 j hj 1
  let W := insert p (Z.image tag)
  have hW : W ⊆ P×ˢP := by
    apply Finset.insert_subset_iff.mpr ⟨hp,?_⟩
    rintro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact hP i hi
  obtain ⟨H,hH⟩ := C.matches_of_point ρ (Z:=W) id (fun _ hw => hW hw) (by
    intro q hq r hR
    simp only [W, Finset.mem_insert, Finset.mem_image] at hq hR
    rcases hq with e|⟨i,hi,e⟩
    · subst q
      rcases hR with e|⟨j,hj,e⟩
      · subst r; simp [sqDiff]
      · subst r; exact (sqDiff_comm ..).trans ((h₁ j hj).trans (sqDiff_comm ..))
    · subst q
      rcases hR with e|⟨j,hj,e⟩
      · subst r; exact h₁ i hi
      · subst r; exact h₂ i hi j hj)
  exact ⟨H,hH _ (Finset.mem_insert_self ..), fun i hi => hH _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem tag hi))⟩

/-- The tagged ray factors from the actual real split secant with independent nonzero normalization. -/
theorem normalized_scale {Z : Finset ι} (p : X × X) (tag : ι → X × X)
    (s : ι → ℝ) (hs : ∀ i∈Z, s i ≠ 0) : Normalized
      (fun i => ρ ∘ (s i • (C.x (tag i)-C.x p)).ofLp)
      (fun i => ρ ∘ (s i • (C.y (tag i)-C.y p)).ofLp)
      (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z := by
  intro i hi
  refine ⟨ρ (s i), (map_ne_zero_iff _ ρ.injective).mpr (hs i hi), ?_, ?_⟩ <;> ext j <;>
    simp [a, b]

include C in
/-- Restrict a motion graph to *arbitrary tagged labels* of a subproduct. -/
theorem cap_of_matches {Z : Finset ι} {A B : Finset X} (tag : ι → X × X) (ht : Set.InjOn tag ↑Z)
    (hZ : ∀ i∈Z, tag i ∈ A×ˢB) {H : Γ} (hH : ∀ i∈Z, Hits act H (tag i)) :
    Z.card ≤ min A.card B.card := by
  have hfst : Set.InjOn (Prod.fst ∘ tag) ↑Z := by
    intro i hi j hj he
    exact ht hi hj (Prod.ext he ((hH i hi).symm.trans ((congrArg (act H) he).trans (hH j hj))))
  have hsnd : Set.InjOn (Prod.snd ∘ tag) ↑Z := by
    intro i hi j hj he
    exact ht hi hj (Prod.ext ((C.faithful H) ((hH i hi).trans (he.trans (hH j hj).symm))) he)
  exact le_min
    (Finset.card_le_card_of_injOn _ (fun i hi => (Finset.mem_product.mp (hZ i hi)).1) hfst)
    (Finset.card_le_card_of_injOn _ (fun i hi => (Finset.mem_product.mp (hZ i hi)).2) hsnd)

/-- Point maximal-null clip, including the both-parities subproduct calls for local rich motions. -/
theorem point_cap {Z : Finset ι} {A B : Finset X} (tag : ι → X × X) (ht : Set.InjOn tag ↑Z)
    (hA : A ⊆ P) (hB : B ⊆ P) (hZ : ∀ i∈Z, tag i ∈ A×ˢB)
    (hc : PointCongruent (C.a ρ ∘ tag) (C.b ρ ∘ tag) Z) : Z.card ≤ min A.card B.card := by
  obtain ⟨H,hH⟩ := C.matches_of_point ρ tag (fun i hi => Finset.product_subset_product hA hB (hZ i hi)) hc
  exact C.cap_of_matches tag ht hZ hH

/-- Unrestricted terminal ray cap, needing no clipping and no excluded motion family (e.g. `d≥4`). -/
theorem ray_source_cap {p : X × X} (hp : p∈P×ˢP) {Z : Finset ι}
    (tag : ι → X × X) (ht : Set.InjOn tag ↑Z) (hZ : ∀ i∈Z, tag i ∈ P×ˢP) (u v : ι → Fin n → K)
    (hc : Normalized u v (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    (hr : RayCongruent u v Z) : Z.card ≤ P.card := by
  obtain ⟨H,_,hH⟩ := C.matches_of_ray ρ hp tag hZ u v hc hr
  exact (C.cap_of_matches tag ht hZ hH).trans (min_le_left ..)

/-- In dimension three an unhit maximal-null bag costs at most the original low-motion threshold,
not the number of physical sources. Incidence with the red pin is essential here. -/
theorem ray_low_cap {p : X × X} (hp : p∈P×ˢP) {Z : Finset ι} {High : Γ → Prop} {T : ℕ}
    (tag : ι → X × X) (ht : Set.InjOn tag ↑Z) (hZ : ∀ i∈Z, tag i ∈ unhit P act High p)
    (hlow : ∀ H, ¬ High H → mass P P (act H) ≤ T) (u v : ι → Fin n → K)
    (hc : Normalized u v (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    (hr : RayCongruent u v Z) : Z.card ≤ T := by
  classical
  obtain ⟨H,hpH,hH⟩ := C.matches_of_ray ρ hp tag (fun i hi => ((mem_unhit ..).mp (hZ i hi)).1) u v hc hr
  rw [← Finset.card_image_of_injOn ht]
  apply card_le_of_unhit _ hlow ⟨H,hpH,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hZ i hi
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hH i hi

end Chart

/-- The same chart with any two independent changes of endpoint frames; in particular the sign
change acts on the target *alone* in the Householder point-rank call. -/
noncomputable def Chart.reorient {P : Finset X} {act : Γ → X → X} (C : Chart n P act) (L M : SphericalExceptional.OMap n) : Chart n P act where
  x p := L (C.x p)
  y p := M (C.y p)
  faithful := C.faithful
  realize g := by
    let G : AffMotion n := (L.toAffineIsometryEquiv.trans g).trans M.symm.toAffineIsometryEquiv
    obtain ⟨H,hH⟩ := C.realize G
    refine ⟨H, fun p hp he => hH p hp ?_⟩
    change M.symm (g (L (C.x p))) = C.y p
    rw [he, M.symm_apply_apply]

/-- The ordinary Euclidean motion chart. -/
noncomputable def euclidean (P : Finset (E n)) : Chart n P ExceptionalEuclidean.act where
  x := Prod.fst
  y := Prod.snd
  faithful := fun H => H.injective
  realize := fun g => ⟨g,fun _ _ h => h⟩

/-- The actual Witt motion chart of the physical spherical cloud. -/
noncomputable def spherical {P : Finset (E (n+1))} (hp : UnitCloud P) {R : Frame n} (hg : Good R P) :
    Chart n P SphericalExceptional.act where
  x := src R
  y := dst R
  faithful := fun H => H.injective
  realize := fun g => ⟨liftMotion R g, fun _ h hxy => (liftMotion_matches hp hg g h).mpr hxy⟩

end Erdos1083.CongruenceClipping
