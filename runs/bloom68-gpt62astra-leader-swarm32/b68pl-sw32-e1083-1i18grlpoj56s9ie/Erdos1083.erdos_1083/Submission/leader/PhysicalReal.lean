import Submission.PhysicalRank

/-! # Real physical packets and scalar extension of evaluation rank -/

namespace Erdos1083.PhysicalRank

open MvPolynomial Module Finset Erdos1083.Hilbert Erdos1083.BaseSupport

variable {K L σ α : Type*} [Field K] [Field L] [Algebra K L] [Fintype σ]

/-- Passing to algebraic-closure coefficients cannot improve the Hilbert rank
on a cloud with rational site coordinates. We use only actual bounded polynomials
on these sites, without a geometric-radicality assumption on the field extension. -/
theorem cloud_base_change_le (z : α → σ → K) (D : ℕ) :
    imageHilbert (cloud (fun a ↦ algebraMap K L ∘ z a)) D ≤ imageHilbert (cloud z) D := by
  classical
  let U := filteredImage (cloud z) D
  let b := Module.finBasis K U
  let g : U →ₗ[K] (α → L) := (LinearMap.pi fun a : α ↦
    (Algebra.linearMap K L).comp (LinearMap.proj a)).comp U.subtype
  let v := fun i ↦ g (b i)
  let W := Submodule.span L (Set.range v)
  have hg (x : U) : g x ∈ W := by
    rw [← b.sum_repr x, map_sum]
    refine W.sum_mem (fun i _ ↦ ?_)
    rw [map_smul, ← IsScalarTower.algebraMap_smul L]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hle : filteredImage (cloud (fun a ↦ algebraMap K L ∘ z a)) D ≤ W := by
    unfold filteredImage
    rw [Submodule.map_le_iff_le_comap, restrictTotalDegree, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    change cloud (fun a ↦ algebraMap K L ∘ z a) (monomial m 1) ∈ W
    have hmk : monomial m (1 : K) ∈ restrictTotalDegree σ K D := by
      rw [restrictTotalDegree, monomial_mem_restrictSupport]; exact Or.inl hm
    let u : U := ⟨cloud z (monomial m 1), ⟨monomial m 1, hmk, rfl⟩⟩
    have he : cloud (fun a ↦ algebraMap K L ∘ z a) (monomial m 1) = g u := by
      funext a
      change aeval (algebraMap K L ∘ z a) (monomial m (1:L)) = algebraMap K L (aeval (z a) (monomial m (1:K)))
      simp only [aeval_monomial, map_one, one_mul, Finsupp.prod, Function.comp_apply, map_prod, map_pow]
    rw [he]; exact hg u
  let : Module.Finite L W := Module.Finite.span_of_finite L (Set.finite_range v)
  have hv := finrank_range_le_card (R := L) v
  change finrank L W ≤ Fintype.card (Fin (finrank K U)) at hv
  rw [Fintype.card_fin] at hv
  exact (Submodule.finrank_mono hle).trans hv

/-- The cap is on indexed physical sites, including multiplicity in the projective chart. -/
def RealCurveCap (K : Type*) [Field K] [Algebra ℝ K]
    (z : α → σ → ℝ) (P : Finset α) (B : ℝ) : Prop :=
  ∀ Q : Ideal (MvPolynomial σ K), Q.IsPrime → Erdos1083.Affine.dim K Q = 1 →
    ((sites (fun a ↦ algebraMap ℝ K ∘ z a) P Q).card : ℝ) ≤ B * (Erdos1083.Affine.degree Q : ℝ)

/-- Direct interface for the real-valued size scale `B` and real test polynomials in packet
coloring. The irreducible-curve occupancy and generic slices may instead be taken over `L`.
The underlying (not the ambient) size is used for every target subcloud. -/
theorem rank_real (L : Type*) [Field L] [Algebra ℝ L] (z : α → σ → ℝ) (P T : Finset α) (hTP : T ⊆ P)
    {D k C : ℕ} {B : ℝ} (hD : 0 < D) (hk : 0 < k) (hB : B ≤ (k : ℝ)*D) (hsize : T.card ≤ 2*k*D^2)
    (hcurve : RealCurveCap L z P B) (hfib : ∀ a ∈ P, (sites z P (pointIdeal (z a))).card ≤ 2)
    (hu : ∀ Q : Ideal (MvPolynomial σ L), Q.IsPrime → Erdos1083.Affine.Upper Q (Erdos1083.Affine.degree Q))
    (hslice : SliceBound L σ D C) :
    T.card ≤ (rankConstant (Fintype.card σ) C*k) * finrank ℝ (Submodule.span ℝ ((fun a ↦ row D (z a)) '' (T : Set α))) := by
  classical
  let x := fun a ↦ algebraMap ℝ L ∘ z a
  have hcurve' : CurveCap x P (k*D) := by
    intro Q hQ h1
    have h := (hcurve Q hQ h1).trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))
    exact_mod_cast h
  have hfib' (a) (ha : a ∈ P) : (sites x P (pointIdeal (x a))).card ≤ 2 := by
    refine (card_le_card (t := sites z P (pointIdeal (z a))) ?_).trans (hfib a ha)
    intro b hb
    obtain ⟨hb,e⟩ := mem_sites.mp hb
    have eab := eq_of_pointIdeal_le e
    have ez : z a = z b := funext fun j ↦ (algebraMap ℝ L).injective (congrFun eab j)
    exact mem_sites.mpr ⟨hb, ez ▸ le_rfl⟩
  have h := rank_le x P T hTP hD hk (le_rfl : k*D ≤ k*D) hsize hcurve' hfib' hu hslice
  rw [Set.image_eq_range] at h ⊢
  have hLift := cloud_base_change_le (L := L) (fun i:T ↦ z i) D
  rw [cloud_hilbert_eq_row_rank, cloud_hilbert_eq_row_rank] at hLift
  exact h.trans (Nat.mul_le_mul_left _ hLift)

end Erdos1083.PhysicalRank
