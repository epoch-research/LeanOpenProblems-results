import FormalConjecturesUtil

/-! # Plane models of normalized algebraic curves

A separating real linear projection of the geometric generic fiber represents every original
coordinate as a quotient whose denominator is the vertical partial derivative of the plane model.
The construction uses interpolation of ordinary field norm values, and applies equally over
arbitrary characteristic-zero ground fields.
-/

open Finset Polynomial

namespace Erdos1083.PlaneModel

noncomputable section

section Separation
variable {k Ω : Type*} [Field k] [Infinite k] [Field Ω] [Algebra k Ω]

/-- One moment-curve linear form over an infinite ground field separates an arbitrary finite
family of distinct points, even with coordinates in an extension field. -/
theorem exists_separating_form {d : ℕ} (S : Finset (Fin d → Ω)) :
    ∃ c : k, Set.InjOn (fun v : Fin d → Ω => ∑ j, (algebraMap k Ω c)^j.val * v j) (S : Set _) := by
  classical
  let f (v : Fin d → Ω) : Polynomial Ω := ∑ j, monomial j.val (v j)
  have hcoeff (v : Fin d → Ω) (i : Fin d) : (f v).coeff i.val = v i := by
    simp [f, finsetSum_coeff, coeff_monomial, Fin.val_inj]
  have hval (v : Fin d → Ω) (c : k) : (f v).eval (algebraMap k Ω c) =
      ∑ i, (algebraMap k Ω c)^i.val * v i := by simp [f, eval_finsetSum, eval_monomial, mul_comm]
  let bad : Finset Ω := S.offDiag.biUnion fun z => (f z.1 - f z.2).roots.toFinset
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset
    (bad.preimage (algebraMap k Ω) (algebraMap k Ω).injective.injOn)
  refine ⟨c, fun a ha b hb heq => ?_⟩
  by_contra hne
  have hnz : f a - f b ≠ 0 := fun h => hne (funext fun i =>
    (hcoeff a i).symm.trans ((congrArg (fun p : Polynomial Ω => p.coeff i.val) (sub_eq_zero.mp h)).trans
      (hcoeff b i)))
  apply hc (Finset.mem_preimage.mpr (Finset.mem_biUnion.2 ⟨(a,b),
    Finset.mem_offDiag.2 ⟨ha,hb,hne⟩, Multiset.mem_toFinset.mpr (mem_roots hnz |>.2 ?_)⟩))
  simpa only [IsRoot.def, eval_sub] using sub_eq_zero.mpr ((hval a c).trans (heq.trans (hval b c).symm))

end Separation

section Interpolate
variable {k Ω : Type*} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]

private def nodes (k : Type*) [Field k] (e : ℕ) (j : Fin (e+1)) : k := j.val

private def basis (k : Type*) [Field k] (e : ℕ) (j : Fin (e+1)) : k[X] :=
  Lagrange.basis univ (nodes k e) j

private theorem nodes_injective (k : Type*) [Field k] [CharZero k] (e : ℕ) :
    Function.Injective (nodes k e) := fun _ _ h => Fin.ext <| Nat.cast_injective h

private theorem basis_degree (e : ℕ) (j : Fin (e+1)) : (basis k e j).natDegree = e := by
  simpa [basis] using Lagrange.natDegree_basis (nodes_injective k e).injOn (Finset.mem_univ j)

private theorem interp_map (e : ℕ) (p : Polynomial Ω) (hp : p.natDegree ≤ e) : p =
    ∑ j : Fin (e+1), C (p.eval (algebraMap k Ω (nodes k e j))) * (basis k e j).map (algebraMap k Ω) := by
  classical
  let w (j : Fin (e+1)) := algebraMap k Ω (nodes k e j)
  have hw : Function.Injective w := (algebraMap k Ω).injective.comp (nodes_injective k e)
  have hd : p.degree < ((univ : Finset (Fin (e+1))).card : ℕ) := by
    simp only [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  conv_lhs => rw [Lagrange.eq_interpolate hw.injOn hd]
  simp [Lagrange.interpolate_apply, basis, Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, w]

private theorem derivative_weights (e : ℕ) (p : Polynomial Ω) (hp : p.natDegree ≤ e) :
    p.derivative.eval 0 = ∑ j : Fin (e+1), (algebraMap k Ω ((basis k e j).derivative.eval 0)) *
      p.eval (algebraMap k Ω (nodes k e j)) := by
  conv_lhs => rw [interp_map (k := k) e p hp]
  simp [eval_finsetSum, derivative_map, eval_map, ← coeff_zero_eq_eval_zero, mul_comm]

end Interpolate

section Plane
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- A univariate polynomial obtained by specializing the first coordinate of a plane equation. -/
def slice (t : Ω) : MvPolynomial (Fin 2) k →ₐ[k] Polynomial Ω :=
  MvPolynomial.aeval ![C t, X]

/-- Specialization commutes with the partial derivative in the other coordinate. -/
theorem derivative_slice (t : Ω) (f : MvPolynomial (Fin 2) k) :
    (slice t f).derivative = slice t (MvPolynomial.pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [slice]
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    rw [map_mul, derivative_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf]
    congr 1
    congr 1
    fin_cases j <;> simp [slice, MvPolynomial.pderiv_X]

/-- Point evaluation on the plane curve after univariate base specialization. -/
theorem eval_slice (t u : Ω) (f : MvPolynomial (Fin 2) k) :
    (slice t f).eval u = MvPolynomial.aeval ![t,u] f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [slice]
  | add f g hf hg => simp [eval_add, hf, hg]
  | mul_X f j hf => rw [map_mul, eval_mul, map_mul, hf]; congr 1; fin_cases j <;> simp [slice]

private theorem totalDegree_on_axis (j : Fin 2) (p : k[X]) :
    (aeval (MvPolynomial.X j : MvPolynomial (Fin 2) k) p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun i hi => ?_
  simp only [map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_pow, aeval_X]
  exact (MvPolynomial.totalDegree_mul _ _).trans <| by
    simpa using Polynomial.le_natDegree_of_mem_supp i hi

private theorem slice_axis_zero (t : Ω) (p : k[X]) :
    slice t (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) p) = C (p.aeval t) := by
  rw [← aeval_algHom_apply, slice, MvPolynomial.aeval_X]
  simp only [Matrix.cons_val_zero]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem slice_axis_one (t : Ω) (p : k[X]) :
    slice t (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) p) = p.map (algebraMap k Ω) := by
  rw [← aeval_algHom_apply, slice, MvPolynomial.aeval_X]
  exact aeval_X_left_eq_map _

private theorem degree_prod_roots {ι : Type*} [Fintype ι] (u : ι → Ω) :
    (∏ j, (X - C (u j))).natDegree ≤ Fintype.card ι := by
  classical
  exact (natDegree_prod_le _ _).trans <| by simp

theorem derivative_prod_roots {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → Ω) (j : ι) :
    (∏ i, (X - C (u i))).derivative.eval (u j) = ∏ i ∈ univ.erase j, (u j - u i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), derivative_mul]
  simp [eval_add, eval_mul, eval_prod]

private theorem root_perturb {ι : Type*} [Fintype ι] [DecidableEq ι] (u x : ι → Ω) (j : ι) :
    (∏ i, (C (u j - u i) - X * C (x i))).derivative.eval 0 =
      -(x j) * ∏ i ∈ univ.erase j, (u j - u i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), derivative_mul]
  simp only [sub_self, map_zero, zero_sub, derivative_neg, derivative_mul, derivative_X, one_mul, derivative_C, mul_zero, add_zero, eval_add, eval_mul, eval_neg, eval_X, eval_C, eval_prod, eval_sub, zero_mul, neg_zero, zero_add, sub_zero]
  ring

variable [CharZero k]

/-- A polynomial whose univariate specialization has the prescribed geometric roots, constructed
from bounded-degree witnesses for its scalar norm at base-field values. -/
private theorem interpolate_characteristic {ι : Type*} [Fintype ι] (t : Ω) (u : ι → Ω) (D : ℕ)
    (h : ∀ b : k, ∃ p : k[X], p.natDegree ≤ D ∧
      p.aeval t = ∏ j : ι, (algebraMap k Ω b - u j)) :
    ∃ q : MvPolynomial (Fin 2) k, q.totalDegree ≤ D + Fintype.card ι ∧
      slice t q = ∏ j : ι, (X - C (u j)) := by
  classical
  let e := Fintype.card ι
  choose p hp he using h
  let q : MvPolynomial (Fin 2) k := ∑ j : Fin (e+1),
    aeval (MvPolynomial.X 0) (p (nodes k e j)) * aeval (MvPolynomial.X 1) (basis k e j)
  refine ⟨q, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun j _ => ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_on_axis _ _).trans (hp _)) ((totalDegree_on_axis _ _).trans (basis_degree _ _).le))
  · dsimp only [q]
    rw [map_sum]
    simp_rw [map_mul, slice_axis_zero, slice_axis_one, he]
    symm
    simpa only [eval_prod, eval_sub, eval_X, eval_C] using
      interp_map (k := k) e _ (degree_prod_roots u)

/-- Finite table formulation of the normalized plane-model construction. The inputs `u a`,
`y i a` are geometric generic sheets over the base coordinate `t`; `hnorm` says that norms of
affine linear forms come from univariate polynomials of degree at most `D`. Returns a projection
equation with the specified generic fiber and degree-controlled numerators for every coordinate.
-/
theorem of_sheets {ι κ : Type*} [Fintype ι] [Nonempty κ]
    (t : Ω) (u : ι → Ω) (y : κ → ι → Ω) (D : ℕ)
    (hnorm : ∀ (i : κ) (s b : k), ∃ p : k[X], p.natDegree ≤ D ∧ p.aeval t =
      ∏ j : ι, (algebraMap k Ω b - (u j + algebraMap k Ω s * y i j))) :
    ∃ (f : MvPolynomial (Fin 2) k) (N : κ → MvPolynomial (Fin 2) k),
      f.totalDegree ≤ D + Fintype.card ι ∧
      (∀ i, (N i).totalDegree ≤ D + Fintype.card ι) ∧
      slice t f = ∏ j : ι, (X - C (u j)) ∧
      ∀ i j, MvPolynomial.aeval ![t,u j] (N i) =
        y i j * MvPolynomial.aeval ![t,u j] (MvPolynomial.pderiv 1 f) := by
  classical
  let e := Fintype.card ι
  choose q hd hq using fun i s => interpolate_characteristic t
    (fun j => u j + algebraMap k Ω s * y i j) D (hnorm i s)
  let f := q (Classical.arbitrary κ) (0 : k)
  have hf : slice t f = ∏ j : ι, (X - C (u j)) := by simp [f, hq]
  let w (l : Fin (e+1)) : k := -(basis k e l).derivative.eval 0
  let N (i : κ) : MvPolynomial (Fin 2) k := ∑ l, MvPolynomial.C (w l) * q i (nodes k e l)
  refine ⟨f, N, hd _ _, fun i => (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun l _ => (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hd i (nodes k e l))), hf, ?_⟩
  intro i j
  let P : Polynomial Ω := ∏ a, (C (u j - u a) - X * C (y i a))
  have hdeg : P.natDegree ≤ e := (natDegree_prod_le _ _).trans <| calc
    _ ≤ ∑ _a : ι, 1 := Finset.sum_le_sum fun a _ => (natDegree_sub_le _ _).trans (by
      rw [natDegree_C]; exact max_le (by decide) ((natDegree_mul_le.trans (by simp))))
    _ = e := by simp [e]
  have hpval (l : Fin (e+1)) :
      P.eval (algebraMap k Ω (nodes k e l)) = MvPolynomial.aeval ![t,u j] (q i (nodes k e l)) := by
    rw [← eval_slice, hq]
    simp only [P, eval_prod, eval_sub, eval_C, eval_mul, eval_X]
    exact Finset.prod_congr rfl fun _ _ => by ring
  have hdf : MvPolynomial.aeval ![t,u j] (MvPolynomial.pderiv 1 f) =
      ∏ a ∈ univ.erase j, (u j - u a) := by
    rw [← eval_slice, ← derivative_slice, hf, derivative_prod_roots]
  have hw := derivative_weights (k := k) e P hdeg
  rw [show P.derivative.eval 0 = _ from root_perturb u (y i) j] at hw
  simp_rw [hpval] at hw
  simp only [N, w, map_sum, map_mul, MvPolynomial.aeval_C, map_neg, neg_mul,
    Finset.sum_neg_distrib, hdf]
  rw [← hw, neg_mul, neg_neg]

end Plane

section Division
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

private def tower : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k[X] :=
  MvPolynomial.aeval ![C X, X]

private theorem tower_cancel (p : MvPolynomial (Fin 2) k) : (tower p).aevalAeval
    (MvPolynomial.X 0) (MvPolynomial.X 1) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [tower]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, hp]; congr 1; fin_cases j <;> simp [tower]

private theorem map_tower (t : Ω) (p : MvPolynomial (Fin 2) k) :
    (tower p).map (aeval t).toRingHom = slice t p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [tower, slice]
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, Polynomial.map_mul, map_mul, hp]; congr 1; fin_cases j <;> simp [tower, slice]

/-- Over a transcendental base coordinate, the plane equation for the geometric generic sheets
generates all polynomial relations vanishing on them. Uses monic polynomial division, hence
introduces neither extra denominator nor stray components on special fibers. -/
theorem dvd_of_vanish_on_sheets {ι : Type*} [Fintype ι] {t : Ω} (ht : Transcendental k t)
    {u : ι → Ω} (hu : Function.Injective u) {f : MvPolynomial (Fin 2) k}
    (hf : slice t f = ∏ j : ι, (X - C (u j))) (g : MvPolynomial (Fin 2) k)
    (hg : ∀ i, MvPolynomial.aeval ![t,u i] g = 0) : f ∣ g := by
  have ht' := transcendental_iff_injective.mp ht
  have hmon : (slice t f).Monic := hf ▸ monic_prod_X_sub_C _ _
  have hm : (tower f).Monic := monic_of_injective (f := (aeval t).toRingHom) ht' (by
    simpa only [map_tower] using hmon)
  have hdiv : slice t f ∣ slice t g := by
    rw [hf]
    exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hu) fun i => dvd_iff_isRoot.2
      ((eval_slice _ _ _).trans (hg i))
  have hdiv' : tower f ∣ tower g := (map_dvd_map (aeval t).toRingHom ht' hm).1 (by
    simpa only [map_tower] using hdiv)
  simpa only [tower_cancel] using (_root_.map_dvd (aevalAeval (MvPolynomial.X (0 : Fin 2))
    (MvPolynomial.X (1 : Fin 2)) : Polynomial k[X] →ₐ[k] MvPolynomial (Fin 2) k) hdiv')

end Division

section Norm
variable {k F L : Type*} [Field k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L]
  [Algebra k L] [IsScalarTower k F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
variable (Ω : Type*) [Field Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] [IsAlgClosed Ω]

omit [Algebra.IsSeparable F L] [IsAlgClosed Ω] in
/-- A moment-curve combination of the coordinate generators of the function field separates
their conjugate generic points. -/
theorem exists_separating_projection {d : ℕ} (x : Fin d → L)
    (hx : Function.Injective (fun σ : L →ₐ[F] Ω => fun j => σ (x j))) :
    ∃ c : k, Function.Injective (fun σ : L →ₐ[F] Ω =>
      σ (∑ j : Fin d, algebraMap k L c ^ j.val * x j)) := by
  classical
  let pt (σ : L →ₐ[F] Ω) (j : Fin d) := σ (x j)
  obtain ⟨c,hc⟩ := exists_separating_form (k := k) (Finset.univ.image pt)
  refine ⟨c, fun a b hab => hx <| hc (mem_image_of_mem _ (mem_univ a))
    (mem_image_of_mem _ (mem_univ b)) ?_⟩
  have hbase (σ : L →ₐ[F] Ω) : σ (algebraMap k L c) = algebraMap k Ω c :=
    (σ.restrictScalars k).commutes c
  simpa only [map_sum, map_mul, map_pow, hbase, pt] using hab

/-- A finite separable function field of a curve represented over a transcendental base `t`.
If one real linear coordinate `u` separates the generic sheets, bounds on norms of affine
linear forms produce a bivariate irreducible equation and rational expressions for all the
original coordinates with its vertical partial derivative as common denominator. -/
theorem exists_model {κ : Type*} [Nonempty κ] (t : F) (ht : Transcendental k t) (u : L) (x : κ → L)
    (hu : Function.Injective (fun σ : L →ₐ[F] Ω => σ u))
    (hnorm : ∀ (i : κ) (s b : k), ∃ p : k[X], p.natDegree ≤ Module.finrank F L ∧ p.aeval t =
      Algebra.norm F (algebraMap k L b - (u + algebraMap k L s * x i))) :
    ∃ (f : MvPolynomial (Fin 2) k) (N : κ → MvPolynomial (Fin 2) k),
      f.totalDegree ≤ 2*Module.finrank F L ∧ (∀ i, (N i).totalDegree ≤ 2*Module.finrank F L) ∧
      Irreducible f ∧ RingHom.ker (MvPolynomial.aeval ![algebraMap F L t,u]) = Ideal.span {f} ∧
      MvPolynomial.aeval ![algebraMap F L t,u] f = 0 ∧
      MvPolynomial.aeval ![algebraMap F L t,u] (MvPolynomial.pderiv 1 f) ≠ 0 ∧
      (∀ i, MvPolynomial.aeval ![algebraMap F L t,u] (N i) =
        x i * MvPolynomial.aeval ![algebraMap F L t,u] (MvPolynomial.pderiv 1 f)) := by
  classical
  let T := algebraMap F Ω t
  have heval (p : k[X]) : p.aeval T = algebraMap F Ω (p.aeval t) :=
    aeval_algHom_apply (IsScalarTower.toAlgHom k F Ω) t p
  have hbase (σ : L →ₐ[F] Ω) (c : k) : σ (algebraMap k L c) = algebraMap k Ω c :=
    (σ.restrictScalars k).commutes c
  let τ : L →ₐ[F] Ω := IsAlgClosed.lift
  have htrans : Transcendental k T := transcendental_iff_injective.2 fun a b hab =>
    transcendental_iff_injective.1 ht <| (algebraMap F Ω).injective <| (heval a).symm.trans
      (hab.trans (heval b))
  have hpoint (σ : L →ₐ[F] Ω) (q : MvPolynomial (Fin 2) k) :
      σ (MvPolynomial.aeval ![algebraMap F L t,u] q) = MvPolynomial.aeval ![T,σ u] q := by
    rw [show σ (MvPolynomial.aeval ![algebraMap F L t,u] q) = _ from
      MvPolynomial.comp_aeval_apply _ (σ.restrictScalars k) q]
    congr 2
    funext j
    fin_cases j <;> simp [T]
  obtain ⟨f,N,hfD,hND,hf,hN⟩ := of_sheets (k := k) T (fun σ : L →ₐ[F] Ω => σ u)
    (fun i (σ : L →ₐ[F] Ω) => σ (x i)) (Module.finrank F L) (fun i s b => by
      obtain ⟨p,hp,htp⟩ := hnorm i s b
      refine ⟨p,hp,?_⟩
      rw [heval p,htp, Algebra.norm_eq_prod_embeddings _ Ω]
      simp only [map_sub, map_add, map_mul, hbase])
  have τinj : Function.Injective τ := τ.injective
  have hz : MvPolynomial.aeval ![algebraMap F L t,u] f = 0 := τinj <| by
    rw [hpoint, map_zero, ← eval_slice, hf, eval_prod]
    exact Finset.prod_eq_zero (mem_univ τ) (by simp)
  have hden : MvPolynomial.aeval ![algebraMap F L t,u] (MvPolynomial.pderiv 1 f) ≠ 0 := by
    intro h
    have hn := hpoint τ (MvPolynomial.pderiv 1 f)
    rw [h, map_zero, ← eval_slice, ← derivative_slice, hf, derivative_prod_roots (fun σ : L →ₐ[F] Ω => σ u) τ] at hn
    exact Finset.prod_ne_zero_iff.mpr (fun σ hσ => sub_ne_zero.2 (hu.ne
      (Finset.ne_of_mem_erase hσ).symm)) hn.symm
  have hk : RingHom.ker (MvPolynomial.aeval ![algebraMap F L t,u]) = Ideal.span {f} := by
    apply le_antisymm
    · intro q hq
      exact Ideal.mem_span_singleton.2 (dvd_of_vanish_on_sheets htrans hu hf q (fun σ => by
        rw [← hpoint, RingHom.mem_ker.1 hq, map_zero]))
    · exact Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 hz))
  have hirr : Irreducible f := by
    have hne : f ≠ 0 := fun h => hden (by simp [h])
    apply ((Ideal.span_singleton_prime hne).mp ?_).irreducible
    rw [← hk]
    exact RingHom.ker_isPrime _
  refine ⟨f,N,by simpa only [AlgHom.card, two_mul] using hfD, fun i => by
    simpa only [AlgHom.card, two_mul] using hND i, hirr, hk, hz, hden, ?_⟩
  intro i
  exact τinj (by rw [map_mul, hpoint, hpoint, hN])

end Norm


section Lift
variable {k A F L : Type*} [CommRing k] [CommRing A] [Field F] [Field L]
  [Algebra k A] [Algebra k F] [Algebra k L]

/-- Polynomial identities with rationally specified generators are preserved at every
specialization where the common denominator is a unit. The conclusion compares with an
arbitrary element `c` of the parameter ring, not just zero, so also proves the inverse
identities for the two base coordinates. -/
theorem rational_specialize {κ : Type*}
    (φ : A →ₐ[k] F) (ψ : A →ₐ[k] L) (hker : RingHom.ker φ ≤ RingHom.ker ψ)
    (δ : A) (N : κ → A) (x : κ → F) (y : κ → L)
    (hD : ψ δ ≠ 0) (hx : ∀ i, φ (N i) = x i * φ δ) (hy : ∀ i, ψ (N i) = y i * ψ δ)
    (p : MvPolynomial κ k) (c : A) (h : MvPolynomial.aeval x p = φ c) :
    MvPolynomial.aeval y p = ψ c := by
  have aux (q : MvPolynomial κ k) : ∃ (m : ℕ) (a : A),
      φ a = MvPolynomial.aeval x q * (φ δ)^m ∧ ψ a = MvPolynomial.aeval y q * (ψ δ)^m := by
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨0,algebraMap k A c,by simp,by simp⟩
    | add p q hp hq =>
      obtain ⟨m,a,ha,hb⟩ := hp
      obtain ⟨n,b,hc,hd⟩ := hq
      refine ⟨m+n,a*δ^n+b*δ^m,?_,?_⟩ <;>
        simp only [map_add, map_mul, map_pow, ha, hb, hc, hd, pow_add] <;> ring
    | mul_X p j hp =>
      obtain ⟨m,a,ha,hb⟩ := hp
      refine ⟨m+1,a*N j,?_,?_⟩ <;>
        simp only [map_mul, MvPolynomial.aeval_X, pow_succ, hx, hy, ha, hb] <;> ring
  obtain ⟨m,a,ha,hb⟩ := aux p
  have hz : a-c*δ^m ∈ RingHom.ker φ := RingHom.mem_ker.2 (by simp [ha, h])
  have hz' := RingHom.mem_ker.1 (hker hz)
  rw [map_sub, map_mul, map_pow, hb, sub_eq_zero] at hz'
  exact mul_right_cancel₀ (pow_ne_zero _ hD) hz'

end Lift

section PlaneLift
variable {k F L : Type*} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L]

/-- On the nonsingular open `∂₂ f ≠ 0` of the plane model, `z ↦ (N_i(z)/∂₂ f(z))_i`
lifts every plane point to the original curve. The relative identity also recovers the two
projection coordinates by passing the corresponding linear forms as `p`, and the plane
indeterminates as `a`. -/
theorem lift_relation {κ : Type*} {v : Fin 2 → F} {x : κ → F}
    {f : MvPolynomial (Fin 2) k} {N : κ → MvPolynomial (Fin 2) k}
    (hker : RingHom.ker (MvPolynomial.aeval v) = Ideal.span {f})
    (hN : ∀ i, MvPolynomial.aeval v (N i) = x i * MvPolynomial.aeval v (MvPolynomial.pderiv 1 f))
    (z : Fin 2 → L) (hf : MvPolynomial.aeval z f = 0)
    (hD : MvPolynomial.aeval z (MvPolynomial.pderiv 1 f) ≠ 0)
    (p : MvPolynomial κ k) (a : MvPolynomial (Fin 2) k)
    (hp : MvPolynomial.aeval x p = MvPolynomial.aeval v a) :
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (N i) /
      MvPolynomial.aeval z (MvPolynomial.pderiv 1 f)) p = MvPolynomial.aeval z a := by
  refine rational_specialize _ _ ?_ _ _ _ _ hD hN (fun i => (div_mul_cancel₀ _ hD).symm) p a hp
  rw [hker]
  exact Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 hf))

end PlaneLift

end
end Erdos1083.PlaneModel
