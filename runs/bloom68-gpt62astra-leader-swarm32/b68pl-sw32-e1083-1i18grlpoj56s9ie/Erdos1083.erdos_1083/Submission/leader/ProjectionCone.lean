import Mathlib

/-!
# Affine cones and dimension at infinity

The kernel of substitution `Xᵢ ↦ aᵢ T` captures the homogeneous equations of the cone
on a tuple. For an affine tuple we prepend the coordinate `1`, and its points at infinity
prepend `0`. All constructions work directly with polynomial rings, without needing a
projective scheme structure.
-/
namespace Erdos1083.ProjectionCone

open scoped BigOperators
open MvPolynomial
universe u v

section Cone
variable {K A Ω σ : Type*} [Field K] [CommRing A] [Algebra K A] [Field Ω] [Algebra K Ω]

/-- Homogeneous cone coordinate map. -/
noncomputable def coneMap (K : Type*) [CommRing K] [Algebra K A] (x : σ → A) :
    MvPolynomial σ K →ₐ[K] Polynomial A :=
  aeval (fun i ↦ Polynomial.C (x i) * Polynomial.X)

@[simp] theorem coneMap_X (x : σ → A) (i : σ) :
    coneMap K x (X i) = Polynomial.C (x i) * Polynomial.X := by simp [coneMap]

variable [Fintype σ]

private lemma coneMap_monomial (x : σ → A) (m : σ →₀ ℕ) (c : K) :
    coneMap K x (monomial m c) =
    Polynomial.C (aeval x (monomial m c)) * Polynomial.X ^ m.degree := by
  simp only [coneMap, aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, ← mul_assoc]

/-- Coefficient at degree `n` is evaluation of the `n`th homogeneous part of the equation. -/
theorem coeff_coneMap (x : σ → A) (f : MvPolynomial σ K) (n : ℕ) :
    (coneMap K x f).coeff n = aeval x (homogeneousComponent n f) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl; intro m _
  rw [coneMap_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs <;> first | rfl | omega

theorem homogeneousComponent_mem_ker {x : σ → A} {f : MvPolynomial σ K}
    (hf : coneMap K x f = 0) (n : ℕ) : coneMap K x (homogeneousComponent n f) = 0 := by
  ext m
  rw [coeff_coneMap, homogeneousComponent_of_mem (homogeneousComponent_mem n f)]
  split_ifs with h
  · subst m; rw [← coeff_coneMap, hf, Polynomial.coeff_zero]
  · simp

/-- A point on the cone gives a homogeneous specialization to its whole line. -/
theorem ker_coneMap_le {x : σ → A} {w : σ → Ω}
    (hw : w ∈ zeroLocus Ω (RingHom.ker (coneMap K x).toRingHom)) :
    RingHom.ker (coneMap K x).toRingHom ≤ RingHom.ker (coneMap K w).toRingHom := by
  intro f hf
  change coneMap K w f = 0
  ext n
  rw [coeff_coneMap, Polynomial.coeff_zero]
  exact hw _ (homogeneousComponent_mem_ker hf n)

/-- The affine-projective closure of the point with coordinate functions `x`, tested on a
candidate point at infinity `w`. Uses all homogeneous equations over `K`. -/
def IsAtInfinity (x : σ → A) (w : σ → Ω) : Prop :=
  (fun i : Option σ ↦ i.elim 0 w) ∈
    zeroLocus Ω (RingHom.ker (coneMap K (fun i : Option σ ↦ i.elim 1 x)).toRingHom)

end Cone

section TransDegree
variable {K : Type u} {A B : Type v} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  [CommRing B] [IsDomain B] [Algebra K B]

/-- A surjective specialization killing a nonzero element costs (at least) one
transcendence-basis slot. The inequality also makes sense when the transcendence degree
is infinite. -/
theorem trdeg_add_one_le_of_surjective (f : A →ₐ[K] B) (hf : Function.Surjective f)
    {t : A} (ht : t ≠ 0) (hft : f t = 0) :
    Algebra.trdeg K B + 1 ≤ Algebra.trdeg K A := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K B
  choose y hy using fun z : s ↦ hf z.val
  have hind : AlgebraicIndependent K (f ∘ y) := by simpa only [Function.comp_def, hy] using hs.1
  let U := Algebra.adjoin K (Set.range y)
  have hU : ∀ r : U, f r = 0 → r = 0 := by
    intro r hr
    obtain ⟨p, hp⟩ : ∃ p : MvPolynomial s K, aeval y p = r.val := by
      exact (show U ≤ (aeval (R := K) y).range from (Algebra.adjoin_range_eq_range_aeval _ _).le) r.property
    have h0 := hind.eq_zero_of_aeval_eq_zero p <| by
      change (aeval (fun i ↦ f (y i))) p = 0
      rw [← MvPolynomial.comp_aeval y f, AlgHom.comp_apply, hp, hr]
    apply Subtype.ext
    simpa [h0] using hp.symm
  have htr : Transcendental U t := by
    intro h
    obtain ⟨r, hr, a, ha⟩ := h.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ht)
    apply hr; apply hU
    change f (algebraMap U A r) = 0
    rw [ha, map_mul, hft, zero_mul]
  have hi := ((AlgebraicIndependent.of_comp f hind).option_iff_transcendental t).mpr htr
  rw [← hs.cardinalMk_eq_trdeg, ← Cardinal.mk_option]
  exact hi.cardinalMk_le_trdeg

/-- An inclusion of kernels that kills one previously nonzero polynomial loses a dimension
on the images. This version avoids explicit quotient rings. -/
theorem trdeg_range_add_one_le {R : Type*} [CommRing R] [Algebra K R]
    (f : R →ₐ[K] A) (g : R →ₐ[K] B) (h : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom)
    {r : R} (hr : f r ≠ 0) (hs : g r = 0) :
    Algebra.trdeg K g.range + 1 ≤ Algebra.trdeg K f.range := by
  have h' : RingHom.ker f.rangeRestrict.toRingHom ≤ RingHom.ker g.rangeRestrict.toRingHom := by
    intro p hp; apply RingHom.mem_ker.mpr; apply Subtype.ext; apply (h ?_ : g p = 0)
    exact congrArg Subtype.val hp
  apply trdeg_add_one_le_of_surjective (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    g.rangeRestrict h') (AlgHom.liftOfSurjective_surjective _ _ _ _ g.rangeRestrict_surjective)
    (t := f.rangeRestrict r) (fun hn ↦ hr (congrArg Subtype.val hn))
  rw [AlgHom.liftOfSurjective_apply]
  exact Subtype.ext hs

end TransDegree

section InfinityDegree
variable {K : Type u} {A Ω : Type v} {σ : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  [Field Ω] [Algebra K Ω] [Fintype σ]

open scoped IntermediateField.algebraAdjoinAdjoin

/-- A projectively normalized point on the hyperplane at infinity costs one transcendence
degree in the coordinate field. There are two consecutive nontrivial specializations:
the homogeneous cone specializes to the line on the point at infinity (set first coordinate
to 0), then its scale specializes to 1. -/
theorem atInfinity_trdeg_add_one_le {x : σ → A} {w : σ → Ω} (hw : IsAtInfinity (K:=K) x w)
    {i : σ} (hi : w i = 1) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range w)) + 1 ≤ Algebra.trdeg K A := by
  let a := fun i : Option σ ↦ i.elim (1 : A) x
  let b := fun i : Option σ ↦ i.elim (0 : Ω) w
  let f := coneMap K a
  let g := coneMap K b
  let h := aeval (R := K) b
  have h₁ : Algebra.trdeg K g.range + 1 ≤ Algebra.trdeg K f.range :=
    trdeg_range_add_one_le f g (ker_coneMap_le hw) (r := X none)
      (by simp [f, a]) (by simp [g, b])
  have hem : (Polynomial.aevalTower (AlgHom.id K Ω) (1 : Ω)).comp g = h := by
    ext j; simp [g, h, coneMap_X]
  have h₂ : Algebra.trdeg K h.range + 1 ≤ Algebra.trdeg K g.range :=
    trdeg_range_add_one_le g h (fun p hp ↦ by
      change h p = 0; rw [← hem, AlgHom.comp_apply, show g p = 0 from hp, map_zero])
      (r := X (some i) - 1) (by simpa [g, b, hi] using Polynomial.X_sub_C_ne_zero (1 : Ω))
      (by simp [h, b, hi])
  have h₃ : Algebra.trdeg K f.range ≤ Algebra.trdeg K A + 1 := by
    rw [← Polynomial.trdeg_of_isDomain (R := A), trdeg_add_eq]
    exact trdeg_le_of_injective f.range.val Subtype.val_injective
  have hr : Set.range b = insert 0 (Set.range w) := by
    ext z; constructor
    · rintro ⟨j, rfl⟩; cases j with
      | none => exact Set.mem_insert 0 _
      | some j => exact Set.mem_insert_of_mem _ ⟨j,rfl⟩
    · rintro (rfl|⟨j, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some j, rfl⟩
  have had : Algebra.adjoin K (Set.range w) = h.range := by
    rw [← Algebra.adjoin_insert_zero K, ← hr, Algebra.adjoin_range_eq_range_aeval]
  have hm := trdeg_add_eq K (Algebra.adjoin K (Set.range w))
    (A := IntermediateField.adjoin K (Set.range w))
  rw [show Algebra.trdeg (Algebra.adjoin K (Set.range w))
    (IntermediateField.adjoin K (Set.range w)) = 0 from trdeg_eq_zero, add_zero] at hm
  rw [← hm, had]
  exact Cardinal.add_one_le_add_one_iff.mp ((add_le_add_left h₂ 1).trans (h₁.trans h₃))

end InfinityDegree
end Erdos1083.ProjectionCone
