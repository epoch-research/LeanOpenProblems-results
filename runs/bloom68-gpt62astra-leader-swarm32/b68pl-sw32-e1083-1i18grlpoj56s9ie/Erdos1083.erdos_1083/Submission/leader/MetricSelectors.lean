import Submission.FiberRank31

/-!
# Polynomial restrictions to a product of few-distance sets

The distance-interpolating polynomial and its degree/evaluation lemmas are adapted
from `LeanPool.BannaiBannaiStanton.BoundOnDistanceSet` (Apache 2.0, copyright
2026 Antoine du Fresne von Hohenesche). Using one such factor in each coordinate
gives degree at most `4 * q` for delta functions on the *product* of two
`q`-distance sets. In contrast the product may itself have `q^2` distances.
-/

open MvPolynomial
open scoped EuclideanGeometry

namespace Erdos1083.MetricSelectors

noncomputable section

variable {d : ℕ}

private def squareDist (y : ℝ^d) : MvPolynomial (Fin d) ℝ :=
  ∑ i, (X i - C (y i)) ^ 2

private def kernelPoly (A : Finset (ℝ^d)) (y : ℝ^d) : MvPolynomial (Fin d) ℝ :=
  ∏ r ∈ distanceSet A, (C (r ^ 2) - squareDist y)

private theorem degree_squareDist (y : ℝ^d) : (squareDist y).totalDegree ≤ 2 := by
  apply (totalDegree_finsetSum _ _).trans
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]
  intro i
  apply (totalDegree_pow _ _).trans
  rw [mul_le_iff_le_one_right Nat.zero_lt_two]
  apply (totalDegree_sub _ _).trans
  simp

private theorem degree_kernelPoly (A : Finset (ℝ^d)) (y : ℝ^d) :
    (kernelPoly A y).totalDegree ≤ 2 * distinctDistances A := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _r ∈ distanceSet A, 2 := by
      apply Finset.sum_le_sum
      intro r hr
      apply (totalDegree_sub _ _).trans
      simpa only [totalDegree_C, zero_le, sup_of_le_right] using degree_squareDist y
    _ = _ := by simp [distinctDistances, mul_comm]

private theorem kernelPoly_self (A : Finset (ℝ^d)) (y : ℝ^d) :
    eval y (kernelPoly A y) ≠ 0 := by
  have h : (0 : ℝ) ∉ distanceSet A := by
    intro hz
    rcases Finset.mem_image.mp hz with ⟨⟨x,y⟩, hxy, hz⟩
    exact (Finset.mem_offDiag.mp hxy).2.2 (dist_eq_zero.mp hz)
  simpa [kernelPoly, squareDist, Finset.prod_eq_zero_iff] using h

private theorem kernelPoly_other (A : Finset (ℝ^d)) {x y : ℝ^d} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : eval x (kernelPoly A y) = 0 := by
  have hd : dist x y ∈ distanceSet A := Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  simp only [kernelPoly, squareDist, map_prod, map_sub, map_pow, eval_C, map_sum, eval_X,
    Finset.prod_eq_zero_iff]
  refine ⟨dist x y, hd, ?_⟩
  rw [PiLp.dist_sq_eq_of_L2, sub_eq_zero]
  congr with i
  rw [sq_eq_sq_iff_abs_eq_abs, abs_dist]; rfl

/-- Bounded-degree polynomials giving coordinate delta functions at indexed points. -/
def Deltas {ι σ : Type*} (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    (x : ι → σ → Ω) (D : ℕ) : Prop :=
  ∀ i, ∃ p : MvPolynomial σ K, p.totalDegree ≤ D ∧ aeval (x i) p = 1 ∧
    ∀ j, i ≠ j → aeval (x j) p = 0

/-- Restriction to any injectively indexed subfamily of points. -/
theorem Deltas.comp {K Ω ι ι' σ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {x : ι → σ → Ω} {D} (h : Deltas K x D) (f : ι' → ι) (hf : Function.Injective f) :
    Deltas K (x ∘ f) D := by
  intro i
  obtain ⟨p, hdeg, hone, hzero⟩ := h (f i)
  exact ⟨p, hdeg, hone, fun j hj => hzero (f j) (hf.ne hj)⟩

/-- An embedding of the point coordinates into a common overfield preserves the
*same* selectors. -/
theorem Deltas.map_points {K Ω Ω' ι σ : Type*} [Field K] [Field Ω] [Field Ω']
    [Algebra K Ω] [Algebra K Ω'] {x : ι → σ → Ω} {D} (h : Deltas K x D)
    (e : Ω →ₐ[K] Ω') : Deltas K (fun i j => e (x i j)) D := by
  have H (i : ι) (p : MvPolynomial σ K) : e (aeval (x i) p) = aeval (fun j => e (x i j)) p :=
    DFunLike.congr_fun (comp_aeval (x i) e) p
  intro i
  obtain ⟨p, hp, h1, h0⟩ := h i
  exact ⟨p, hp, by rw [← H, h1, map_one], fun j hij => by rw [← H, h0 j hij, map_zero]⟩

/-- A translation or inverse linear change of coordinates on the finite cloud
preserves the delta degree. This does not assume an invertible map on all affine
space, only an affine recovery on the actual samples. -/
theorem Deltas.affine_pullback {K Ω ι σ τ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {x : ι → σ → Ω} {D} (h : Deltas K x D) (z : ι → τ → Ω)
    (b : σ → MvPolynomial τ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (hrec : ∀ i j, aeval (z i) (b j) = x i j) : Deltas K z D := by
  have H (i : ι) (p : MvPolynomial σ K) : aeval (z i) (aeval b p) = aeval (x i) p := by
    have hh := DFunLike.congr_fun (comp_aeval b (aeval (z i))) p
    simpa only [AlgHom.comp_apply, hrec] using hh
  intro i
  obtain ⟨p, hp, h1, h0⟩ := h i
  exact ⟨aeval b p, (FiberRank.subst_totalDegree_le b hb p).trans hp, (H i _).trans h1,
    fun j hij => (H j _).trans (h0 j hij)⟩

/-- The actual metric data on a finite set in `ℝ^d` provides degree-`2s` delta
functions on its images over *every* field extension of `ℝ`. -/
theorem euclidean (K : Type*) [Field K] [Algebra ℝ K] (P : Finset (ℝ^d)) :
    Deltas K (fun a : P => algebraMap ℝ K ∘ (a.1 : Fin d → ℝ)) (2 * distinctDistances P) := by
  intro a
  let e := algebraMap ℝ K
  let f := kernelPoly P a.1
  let p := (eval a.1 f)⁻¹ • f
  have hp : p.totalDegree ≤ 2 * distinctDistances P :=
    (totalDegree_smul_le _ _).trans (degree_kernelPoly _ _)
  refine ⟨MvPolynomial.map e p, (Finset.sup_mono (support_map_subset e p)).trans hp, ?_, ?_⟩
  · change eval (e ∘ (a.1 : Fin d → ℝ)) (MvPolynomial.map e p) = 1
    rw [← MvPolynomial.map_eval]
    simp [p, smul_eval, kernelPoly_self P a.1, f]
  · intro b hne
    change eval (e ∘ (b.1 : Fin d → ℝ)) (MvPolynomial.map e p) = 0
    rw [← MvPolynomial.map_eval]
    have hb := kernelPoly_other P b.2 a.2 (Subtype.coe_ne_coe.mpr hne.symm)
    simp [p, smul_eval, hb, f]

/-- Delta functions for the product of two (not necessarily equal or equidistant)
clouds have *additive* degree cost. -/
theorem Deltas.prod {K Ω ι ι' σ τ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {x : ι → σ → Ω} {y : ι' → τ → Ω} {D D'} (hx : Deltas K x D) (hy : Deltas K y D') :
    Deltas K (fun z : ι × ι' => Sum.elim (x z.1) (y z.2)) (D + D') := by
  intro a
  obtain ⟨p, hp, hone, hzero⟩ := hx a.1
  obtain ⟨q, hq, hone', hzero'⟩ := hy a.2
  refine ⟨rename Sum.inl p * rename Sum.inr q,
    (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le _ _).trans hp)
      ((totalDegree_rename_le _ _).trans hq)), ?_, ?_⟩
  · simp [aeval_rename, hone, hone', Function.comp_def]
  · intro b hb
    rcases not_and_or.mp (hb ∘ Prod.ext_iff.mpr) with h|h
    · simp [aeval_rename, hzero _ h, Function.comp_def]
    · simp [aeval_rename, hzero' _ h, Function.comp_def]

/-- In particular *arbitrary subsets* of the real product have interpolation of degree
4 times the number of distances, not quadratically many. -/
theorem euclidean_pairs (K : Type*) [Field K] [Algebra ℝ K] (P : Finset (ℝ^d))
    (E : Finset ((ℝ^d) × (ℝ^d))) (hE : E ⊆ P ×ˢ P) :
    Deltas K (fun e : E => Sum.elim (algebraMap ℝ K ∘ (e.1.1 : Fin d → ℝ))
      (algebraMap ℝ K ∘ (e.1.2 : Fin d → ℝ))) (4 * distinctDistances P) := by
  let f (e : E) : P × P := ⟨⟨_, (Finset.mem_product.mp (hE e.2)).1⟩, ⟨_, (Finset.mem_product.mp (hE e.2)).2⟩⟩
  have hf : Function.Injective f := by
    intro e e' h
    exact Subtype.ext <| Prod.ext (congrArg (fun z : P × P => z.1.1) h)
      (congrArg (fun z : P × P => z.2.1) h)
  rw [show 4 * distinctDistances P = 2 * distinctDistances P + 2 * distinctDistances P by omega]
  exact ((euclidean K P).prod (euclidean K P)).comp f hf

/-- The Hilbert function counts every tagged point separately provided the tags have
delta functions and the kernel of the presentation vanishes at their coordinates. -/
theorem Deltas.card_le_hilbert {K Ω ι σ A : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Fintype ι] [Finite σ] [CommRing A] [Algebra K A] {x : ι → σ → Ω} {D}
    (h : Deltas K x D) (φ : MvPolynomial σ K →ₐ[K] A)
    (hker : ∀ p, φ p = 0 → ∀ i, aeval (x i) p = 0) :
    Fintype.card ι ≤ Module.finrank K ((restrictTotalDegree σ K D).map φ.toLinearMap) := by
  classical
  choose p hp h1 h0 using h
  let V := (restrictTotalDegree σ K D).map φ.toLinearMap
  let v (i : ι) : V := ⟨φ (p i), p i, (mem_restrictTotalDegree _ _ _).mpr (hp i), rfl⟩
  apply LinearIndependent.fintype_card_le_finrank (b := v)
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have hw' : φ (∑ j, w j • p j) = 0 := by
    have hval := congrArg Subtype.val hw
    simpa [v, map_sum] using hval
  have H := hker _ hw' i
  simp only [map_sum, map_smul] at H
  rw [Finset.sum_eq_single i, h1, Algebra.smul_def, mul_one] at H
  · exact (map_eq_zero_iff _ (algebraMap K Ω).injective).mp H
  · intro j _ hji
    rw [h0 j i hji, smul_zero]
  · simp

/-- Quotient (vanishing-ideal) form of `Deltas.card_le_hilbert`. -/
theorem Deltas.card_le_quot_hilbert {K Ω ι σ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Fintype ι] [Finite σ] {x : ι → σ → Ω} {D} (h : Deltas K x D)
    (I : Ideal (MvPolynomial σ K)) (hI : ∀ p ∈ I, ∀ i, aeval (x i) p = 0) :
    Fintype.card ι ≤ Module.finrank K ((restrictTotalDegree σ K D).map (Ideal.Quotient.mkₐ K I).toLinearMap) :=
  h.card_le_hilbert _ fun _ hp => hI _ (Ideal.Quotient.eq_zero_iff_mem.mp hp)

/-- Complete Euclidean product occupancy bound in an arbitrary affine presentation
of the physical cloud. `hI` means that the chosen prime/ideal owns the indicated
transformed labels. `b` recovers the physical coordinates from that presentation. -/
theorem euclidean_pair_occupancy {τ : Type*} [Finite τ] (K : Type*) [Field K] [Algebra ℝ K]
    (P : Finset (ℝ^d)) (E : Finset ((ℝ^d) × (ℝ^d))) (hE : E ⊆ P ×ˢ P)
    (z : E → τ → K) (b : Fin d ⊕ Fin d → MvPolynomial τ K)
    (hb : ∀ j, (b j).totalDegree ≤ 1)
    (hrec : ∀ (e : E) j, aeval (z e) (b j) = Sum.elim
        (algebraMap ℝ K ∘ (e.1.1 : Fin d → ℝ)) (algebraMap ℝ K ∘ (e.1.2 : Fin d → ℝ)) j)
    (I : Ideal (MvPolynomial τ K)) (hI : ∀ p ∈ I, ∀ e, aeval (z e) p = 0) :
    E.card ≤ Module.finrank K ((restrictTotalDegree τ K (4 * distinctDistances P)).map
      (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  simpa only [Fintype.card_coe] using
    (((euclidean_pairs K P E hE).affine_pullback z b hb hrec).card_le_quot_hilbert I hI
      : Fintype.card E ≤ _)

end
end Erdos1083.MetricSelectors
