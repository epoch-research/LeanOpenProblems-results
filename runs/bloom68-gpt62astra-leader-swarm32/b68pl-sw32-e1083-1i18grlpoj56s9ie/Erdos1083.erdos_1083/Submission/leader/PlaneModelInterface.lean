import Submission.PlaneModel

/-! # Plane models from bounded affine-linear norm data

The hypotheses match a one-dimensional finite linear normalization. This module chooses the
second real linear projection, keeps track of the degree of its equation in both directions,
and proves field generation by the chosen linear form.
-/

open Finset Polynomial
open scoped IntermediateField

namespace Erdos1083.PlaneModel

noncomputable section

section Degree
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- Any affine specialization to a univariate polynomial has degree at most the total degree
of the test polynomial. -/
theorem natDegree_trace (v : σ → Polynomial K) (hv : ∀ i, (v i).natDegree ≤ 1)
    (p : MvPolynomial σ k) : (MvPolynomial.aeval v p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le _ _
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  apply natDegree_mul_le.trans
  simp only [Polynomial.algebraMap_apply, natDegree_C, zero_add]
  exact (natDegree_prod_le _ _).trans <| (sum_le_sum fun i _ =>
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))).trans
      (MvPolynomial.le_totalDegree hm)

/-- Identify a singleton-variable plane-normalization output with an ordinary univariate
polynomial, preserving its degree bound and value. -/
theorem exists_univariate (t : K) (q : MvPolynomial (Fin 1) k) :
    ∃ p : k[X], p.natDegree ≤ q.totalDegree ∧ p.aeval t = MvPolynomial.aeval (fun _ => t) q := by
  let v : Fin 1 → k[X] := fun _ => X
  refine ⟨MvPolynomial.aeval v q, natDegree_trace v (by simp [v]) q, ?_⟩
  rw [MvPolynomial.comp_aeval_apply]
  simp [v]

end Degree

section Finite
variable {F L Ω : Type*} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]
  [FiniteDimensional F L] [Algebra.IsSeparable F L] [IsAlgClosed Ω]

/-- Separating the generic sheets makes the coordinate primitive for the function field. -/
theorem adjoin_eq_top_of_separating {u : L} (hu : Function.Injective (fun σ : L →ₐ[F] Ω => σ u)) :
    F⟮u⟯ = ⊤ := by
  classical
  let B := F⟮u⟯
  let res (σ : L →ₐ[F] Ω) : B →ₐ[F] Ω := σ.comp B.val
  have hres : Function.Injective res := by
    intro a b hab
    exact hu (DFunLike.congr_fun hab (⟨u, IntermediateField.mem_adjoin_simple_self _ _⟩ : B))
  have he := Fintype.card_le_of_injective res hres
  simp only [AlgHom.card] at he
  have htop : B.toSubalgebra.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (B.toSubalgebra.toSubmodule.finrank_le.antisymm he)
  apply top_le_iff.mp
  intro z _
  exact (show z ∈ B.toSubalgebra.toSubmodule from htop ▸ Submodule.mem_top)

end Finite

section Charts
variable {k F L : Type*} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L]
  [Algebra k L] [IsScalarTower k F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
variable (Ω : Type*) [Field Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] [IsAlgClosed Ω]

/-- The field degree of a separating coordinate is a lower bound for the total degree of any
relation which has nonzero vertical derivative. In particular the plane equation for a
nonlinear curve does not define a line. -/
theorem finrank_le_totalDegree_model (t : F) (u : L) (hu : Function.Injective (fun σ : L →ₐ[F] Ω => σ u))
    (f : MvPolynomial (Fin 2) k) (hf : MvPolynomial.aeval ![algebraMap F L t,u] f = 0)
    (hder : MvPolynomial.aeval ![algebraMap F L t,u] (MvPolynomial.pderiv 1 f) ≠ 0) :
    Module.finrank F L ≤ f.totalDegree := by
  classical
  let T := algebraMap F Ω t
  have hpoint (σ : L →ₐ[F] Ω) (q : MvPolynomial (Fin 2) k) :
      σ (MvPolynomial.aeval ![algebraMap F L t,u] q) = MvPolynomial.aeval ![T,σ u] q := by
    rw [show σ (MvPolynomial.aeval ![algebraMap F L t,u] q) = _ from
      MvPolynomial.comp_aeval_apply _ (σ.restrictScalars k) q]
    congr 2
    funext j
    fin_cases j <;> simp [T]
  have hnon : slice T f ≠ 0 := by
    let τ : L →ₐ[F] Ω := IsAlgClosed.lift
    intro h
    have hd := hpoint τ (MvPolynomial.pderiv 1 f)
    rw [← eval_slice T (τ u), ← derivative_slice T, h] at hd
    apply hder
    exact τ.injective ((by simpa using hd) : τ _ = τ 0)
  have hroot (σ : L →ₐ[F] Ω) : (slice T f).eval (σ u) = 0 := by
    rw [eval_slice, ← hpoint, hf, map_zero]
  have hdiv : (∏ σ : L →ₐ[F] Ω, (X - C (σ u))) ∣ slice T f :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hu) fun σ => dvd_iff_isRoot.2 (hroot σ)
  have hle := natDegree_le_of_dvd hdiv hnon
  simp only [natDegree_prod Finset.univ (fun σ : L →ₐ[F] Ω => X - C (σ u)) (fun i _ => X_sub_C_ne_zero _), natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, AlgHom.card] at hle
  exact hle.trans (natDegree_trace ![C T, X] (by intro i; fin_cases i <;> simp) f)

/-- A compact interface for the irreducible projection and its regular inverse. -/
structure Model {d : ℕ} (x : Fin d → L) (t u : L) (e : ℕ) where
  eqn : MvPolynomial (Fin 2) k
  numer : Fin d → MvPolynomial (Fin 2) k
  degree_le : eqn.totalDegree ≤ 2*e
  le_degree : e ≤ eqn.totalDegree
  numer_le : ∀ i, (numer i).totalDegree ≤ 2*e
  irreducible : Irreducible eqn
  kernel : RingHom.ker (MvPolynomial.aeval ![t,u]) = Ideal.span {eqn}
  zero_eqn : MvPolynomial.aeval ![t,u] eqn = 0
  regular : MvPolynomial.aeval ![t,u] (MvPolynomial.pderiv 1 eqn) ≠ 0
  reconstruct : ∀ i, MvPolynomial.aeval ![t,u] (numer i) =
    x i * MvPolynomial.aeval ![t,u] (MvPolynomial.pderiv 1 eqn)

/-- A degree-one finite normalized curve is an affine line: every coordinate is affine
in the base parameter. This permits the higher-degree (nonlinear) branch to assume `2 ≤ e`
without using an algebraic degree-one classification theorem. -/
theorem affine_of_degree_one {d : ℕ} (t : F) (x : Fin d → L) (he : Module.finrank F L = 1)
    (hnorm : ∀ i, ∃ q : MvPolynomial (Fin 1) k, q.totalDegree ≤ Module.finrank F L ∧
      MvPolynomial.aeval (fun _ => t) q = Algebra.norm F (x i)) :
    ∀ i, ∃ a b : k, x i = algebraMap k L a * algebraMap F L t + algebraMap k L b := by
  intro i
  obtain ⟨v,hv⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).surjective (x i)
  obtain ⟨q,hq,heq⟩ := hnorm i
  obtain ⟨p,hp,hval⟩ := exists_univariate t q
  rw [he] at hq
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (hp.trans hq)
  refine ⟨a,b,?_⟩
  rw [← hv, Algebra.norm_algebraMap, he, pow_one] at heq
  rw [← hv, ← heq, ← hval]
  simp [← IsScalarTower.algebraMap_apply k F L]

variable [CharZero k]

/-- This is the output required from a normalized function field for the arc decomposition.
The sole norm input is for affine-linear test polynomials. -/
theorem model_of_norm_witness {d : ℕ} [NeZero d] (t : F) (ht : Transcendental k t) (x : Fin d → L)
    (hgen : Function.Injective (fun σ : L →ₐ[F] Ω => fun j => σ (x j)))
    (hnorm : ∀ p : MvPolynomial (Fin d) k, p.totalDegree ≤ 1 →
      ∃ q : MvPolynomial (Fin 1) k, q.totalDegree ≤ Module.finrank F L ∧
        MvPolynomial.aeval (fun _ => t) q = Algebra.norm F (MvPolynomial.aeval x p)) :
    ∃ (c : k), let u := ∑ j : Fin d, algebraMap k L c ^ j.val * x j
      F⟮u⟯ = ⊤ ∧ Nonempty (Model (k := k) x (algebraMap F L t) u (Module.finrank F L)) := by
  classical
  obtain ⟨c,hc⟩ := exists_separating_projection (k := k) Ω x hgen
  let u := ∑ j : Fin d, algebraMap k L c ^ j.val * x j
  let up : MvPolynomial (Fin d) k := ∑ j : Fin d, MvPolynomial.C (c^j.val) * MvPolynomial.X j
  have hup : MvPolynomial.aeval x up = u := by simp [up, u]
  have hdeg : up.totalDegree ≤ 1 := (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]; exact le_rfl))
  obtain ⟨f,N,hfD,hND,hirr,hker,hz,hden,hN⟩ := exists_model Ω t ht u x hc (fun i s b => by
    let z := MvPolynomial.C b - (up + MvPolynomial.C s * MvPolynomial.X i)
    have dz : z.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_add _ _).trans (max_le hdeg ((MvPolynomial.totalDegree_mul _ _).trans
        (by simp)))))
    obtain ⟨q,hq,heq⟩ := hnorm z dz
    obtain ⟨p,hp,hep⟩ := exists_univariate t q
    refine ⟨p,hp.trans hq,hep.trans (heq.trans ?_)⟩
    simp [z,hup])
  exact ⟨c, adjoin_eq_top_of_separating hc, ⟨⟨f,N,hfD,finrank_le_totalDegree_model Ω t u hc f hz hden,
    hND,hirr,hker,hz,hden,hN⟩⟩⟩

end Charts

section Normalized
variable {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]

/-- Specialization to the *actual* intermediate field on a normalizing parameter. The
`hnorm` hypothesis is precisely `NormField.FiniteProjection.exists_norm_polynomial` for a
single linear parameter. The other inputs are the independence and finiteness fields of the
same finite projection. -/
theorem model_of_curve_normalization {d : ℕ} [NeZero d] (x : Fin d → L) (y : Fin 1 → L)
    (hg : IntermediateField.adjoin k (Set.range x) = ⊤) (hy : AlgebraicIndependent k y)
    (hfin : FiniteDimensional (IntermediateField.adjoin k (Set.range y)) L)
    (hnorm : ∀ p : MvPolynomial (Fin d) k, ∃ q : MvPolynomial (Fin 1) k,
      (MvPolynomial.aeval (fun i => (⟨y i, IntermediateField.subset_adjoin k _ ⟨i,rfl⟩⟩ :
        IntermediateField.adjoin k (Set.range y)))) q =
        Algebra.norm (IntermediateField.adjoin k (Set.range y)) (MvPolynomial.aeval x p) ∧
      q.totalDegree ≤ Module.finrank (IntermediateField.adjoin k (Set.range y)) L * p.totalDegree) :
    ∃ c : k, let u := ∑ j : Fin d, algebraMap k L c ^ j.val * x j
      let F := IntermediateField.adjoin k (Set.range y)
      IntermediateField.adjoin F ({u} : Set L) = ⊤ ∧ Nonempty (Model (k := k) x (y 0) u (Module.finrank F L)) := by
  classical
  let F := IntermediateField.adjoin k (Set.range y)
  have hF : FiniteDimensional F L := hfin
  let v (i : Fin 1) : F := ⟨y i, IntermediateField.subset_adjoin k _ ⟨i,rfl⟩⟩
  have htv : Transcendental k (v 0) := (AlgebraicIndependent.of_comp F.val (x := v) hy).transcendental 0
  let Ω := AlgebraicClosure F
  have hinj : Function.Injective (fun σ : L →ₐ[F] Ω => fun j => σ (x j)) := by
    intro f g h
    have H : (f.restrictScalars k).comp IntermediateField.topEquiv.toAlgHom =
        (g.restrictScalars k).comp IntermediateField.topEquiv.toAlgHom := by
      apply IntermediateField.algHom_ext_of_eq_adjoin k hg.symm
      rintro _ ⟨i,rfl⟩
      exact congrFun h i
    ext s
    exact DFunLike.congr_fun H (⟨s,trivial⟩ : (⊤ : IntermediateField k L))
  apply model_of_norm_witness Ω (v 0) htv x hinj
  intro p hp
  obtain ⟨q,hq,hdeg⟩ := hnorm p
  have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => congrArg v (Subsingleton.elim _ i)
  refine ⟨q, hdeg.trans (by simpa using Nat.mul_le_mul_left (Module.finrank F L) hp), ?_⟩
  rw [hv]
  exact hq

end Normalized

end
end Erdos1083.PlaneModel
