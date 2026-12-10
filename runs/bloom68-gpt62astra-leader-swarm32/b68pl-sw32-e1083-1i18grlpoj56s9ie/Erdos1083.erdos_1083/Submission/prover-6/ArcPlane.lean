import Submission.DistanceEstimateImports

/-! # Arc Plane and its supporting estimates -/

section File_PlaneModel
/-  # Plane models of normalized algebraic curves -/
open Finset Polynomial
namespace Erdos1083.PlaneModel
noncomputable section
section Separation
variable {k Ω : Type*} [Field k] [Infinite k] [Field Ω] [Algebra k Ω]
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
def slice (t : Ω) : MvPolynomial (Fin 2) k →ₐ[k] Polynomial Ω :=
  MvPolynomial.aeval ![C t, X]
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
end File_PlaneModel

section File_PlaneModelInterface
/-  # Plane models from bounded affine-linear norm data -/
open Finset Polynomial
open scoped IntermediateField
namespace Erdos1083.PlaneModel
noncomputable section
section Degree
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]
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
end File_PlaneModelInterface

section File_ArcTopology
/-  # Compact regular graphs between a guard level and finite sites -/
namespace Erdos1083.ArcTopology
open Set Filter Metric
open scoped Topology
abbrev Plane := ℝ × ℝ
structure Chart (Q : Set Plane) where
  I : Set ℝ
  J : Set ℝ
  openI : IsOpen I
  openJ : IsOpen J
  f : ℝ → ℝ
  cont : ContinuousOn f I
  trace : ∀ x ∈ I, (x, f x) ∈ Q
  unique : ∀ p ∈ Q, p.1 ∈ I → p.2 ∈ J → f p.1 = p.2
def ChartedOn (Q K : Set Plane) := ∀ p ∈ K, ∃ c : Chart Q, p.1 ∈ c.I ∧ p.2 ∈ c.J
theorem unique_section {Q K : Set Plane} (atlas : ChartedOn Q K) {S : Set ℝ}
    {f g : ℝ → ℝ} (hS : IsPreconnected S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfK : ∀ x ∈ S, (x,f x) ∈ K) (hfQ : ∀ x ∈ S, (x,f x) ∈ Q)
    (hgQ : ∀ x ∈ S, (x,g x) ∈ Q) {a : ℝ} (ha : a ∈ S) (hag : f a = g a) :
    EqOn f g S := by
  let := isPreconnected_iff_preconnectedSpace.mp hS
  let A : Set S := {x | f x = g x}
  have fc : Continuous (fun x : S ↦ f x) := continuousOn_iff_continuous_domRestrict.mp hf
  have gc : Continuous (fun x : S ↦ g x) := continuousOn_iff_continuous_domRestrict.mp hg
  have ho : IsOpen A := isOpen_iff_mem_nhds.2 (by
    intro x hx
    have eqx : f x = g x := hx
    obtain ⟨c,hI,hJ⟩ := atlas _ (hfK x x.2)
    have hJ' : g x ∈ c.J := eqx ▸ hJ
    filter_upwards [(continuous_subtype_val.continuousAt.eventually_mem (c.openI.mem_nhds hI)),
      (fc.continuousAt.eventually_mem (c.openJ.mem_nhds hJ)),
      (gc.continuousAt.eventually_mem (c.openJ.mem_nhds hJ'))] with y hi hj hk
    exact (c.unique _ (hfQ _ y.2) hi hj).symm.trans (c.unique _ (hgQ _ y.2) hi hk))
  have hc : IsClosed A := isClosed_eq fc gc
  have hall := (show IsClopen A from ⟨hc,ho⟩).eq_univ ⟨⟨a,ha⟩, hag⟩
  intro x hx
  exact (show (⟨x,hx⟩ : S) ∈ A by rw [hall]; trivial)
private theorem uniform_chart {Q K : Set Plane} (atlas : ChartedOn Q K) (hK : IsCompact K)
    (hKQ : K ⊆ Q) : ∃ h > (0:ℝ), ∀ p ∈ K, ∃ f : ℝ → ℝ,
      f p.1 = p.2 ∧ ContinuousOn f (Icc (p.1-h) p.1) ∧
      ∀ t ∈ Icc (p.1-h) p.1, (t,f t) ∈ Q := by
  obtain ⟨r,hr,hh⟩ := lebesgue_number_lemma_of_metric (c := fun c : Chart Q ↦ c.I ×ˢ c.J)
    hK (fun c ↦ c.openI.prod c.openJ) (fun p hp ↦ by
      obtain ⟨c,hi,hj⟩ := atlas p hp; exact mem_iUnion.mpr ⟨c,hi,hj⟩)
  refine ⟨r/2,by positivity,?_⟩
  intro p hp
  obtain ⟨c,hc⟩ := hh p hp
  have hI : Icc (p.1-r/2) p.1 ⊆ c.I := by
    intro t ht
    have d : dist (t,p.2) p < r := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨Real.dist_eq t p.1 ▸ abs_lt.mpr (by constructor <;> linarith [ht.1,ht.2]),by simpa⟩
    exact (hc d).1
  have hp' := hc (Metric.mem_ball_self hr)
  exact ⟨c.f,c.unique _ (hKQ hp) hp'.1 hp'.2, c.cont.mono hI,fun t ht ↦ c.trace t (hI ht)⟩
structure Strip (Q : Set Plane) (guard : Plane → ℝ) (δ : ℝ) (p : Plane) where
  left : ℝ
  f : ℝ → ℝ
  lt_right : left < p.1
  dest : f p.1 = p.2
  cont : ContinuousOn f (Icc left p.1)
  trace : ∀ t ∈ Icc left p.1, (t,f t) ∈ Q
  level : guard (left,f left) = δ
  good : ∀ t ∈ Ioc left p.1, δ < guard (t,f t)
namespace Strip
variable {Q : Set Plane} {guard : Plane → ℝ} {δ : ℝ} {p : Plane}
def witness (s : Strip Q guard δ p) : Plane := (s.left, s.f s.left)
theorem witness_mem (s : Strip Q guard δ p) : s.witness ∈ Q :=
  s.trace _ (left_mem_Icc.mpr s.lt_right.le)
theorem in_guard (s : Strip Q guard δ p) {t : ℝ} (ht : t ∈ Icc s.left p.1) :
    δ ≤ guard (t,s.f t) := by
  rcases ht.1.eq_or_lt with e | e
  · rw [← e, s.level]
  · exact (s.good t ⟨e,ht.2⟩).le
private noncomputable def append {q : Plane} (s : Strip Q guard δ q) (f : ℝ → ℝ)
    (hq : q.1 < p.1) (h1 : f q.1 = q.2) (h2 : f p.1 = p.2)
    (hc : ContinuousOn f (Icc q.1 p.1))
    (ht : ∀ t ∈ Icc q.1 p.1, (t,f t) ∈ Q)
    (hg : ∀ t ∈ Icc q.1 p.1, δ < guard (t,f t)) : Strip Q guard δ p := by
  let F t := if t ≤ q.1 then s.f t else f t
  refine ⟨s.left,F,s.lt_right.trans hq,by simp [F,not_le.mpr hq,h2],?_,?_,?_,?_⟩
  · apply ContinuousOn.if (p := fun t ↦ t ≤ q.1)
    · intro t h; have : t ∈ frontier (Iic q.1) := h.2
      have : t = q.1 := by simpa using this
      subst t; exact s.dest.trans h1.symm
    · apply s.cont.mono; intro t h
      have l : t ∈ closure (Iic q.1) := h.2
      rw [isClosed_Iic.closure_eq] at l; exact ⟨h.1.1,l⟩
    · apply hc.mono; intro t h
      have l : t ∈ closure (Ioi q.1) := by
        convert h.2 using 2
        ext z; exact (not_le (a := z) (b := q.1)).symm
      rw [closure_Ioi] at l; exact ⟨l,h.1.2⟩
  · intro t h; dsimp [F]; split_ifs with he
    · exact s.trace t ⟨h.1,he⟩
    · exact ht t ⟨le_of_not_ge he,h.2⟩
  · simpa [F,s.lt_right.le] using s.level
  · intro t h; dsimp [F]; split_ifs with he
    · exact s.good t ⟨h.1,he⟩
    · exact hg t ⟨le_of_not_ge he,h.2⟩
end Strip
private lemma no_level_gt {G : ℝ → ℝ} {δ a b : ℝ} (h : ContinuousOn G (Icc a b))
    (hb : δ < G b) {t : ℝ} (ht : t ∈ Icc a b) (hn : ∀ u ∈ Icc t b, G u ≠ δ) : δ < G t := by
  by_contra! hv
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.2 (h.mono (Icc_subset_Icc ht.1 le_rfl))
    (show δ ∈ Icc (G t) (G b) from ⟨hv,hb.le⟩)
  exact hn u hu he
theorem exists_strip {Q : Set Plane} {guard : Plane → ℝ} {δ : ℝ}
    (atlas : ChartedOn Q {p | p ∈ Q ∧ δ ≤ guard p})
    (hc : IsCompact {p | p ∈ Q ∧ δ ≤ guard p}) (hg : ContinuousOn guard Q)
    (p : Plane) (hp : p ∈ Q) (hgp : δ < guard p) : Nonempty (Strip Q guard δ p) := by
  let K := {p | p ∈ Q ∧ δ ≤ guard p}
  obtain ⟨h,hh,charts⟩ := uniform_chart atlas hc (fun _ h ↦ h.1)
  obtain ⟨lo,hlo⟩ := (hc.image continuous_fst).bddBelow
  have lo_mem (p' : Plane) (h' : p' ∈ K) : lo ≤ p'.1 := hlo ⟨p',h',rfl⟩
  have aux (N : ℕ) : ∀ q : Plane, q ∈ Q → δ < guard q → q.1 < lo + (N:ℝ)*h →
      Nonempty (Strip Q guard δ q) := by
    induction N with
    | zero =>
      intro q hq hgood hlt; have := lo_mem q ⟨hq,hgood.le⟩
      simp only [Nat.cast_zero, zero_mul, add_zero] at hlt; order
    | succ n ih =>
      intro q hq hgood hlt
      obtain ⟨f,hd,hf,hT⟩ := charts _ ⟨hq,hgood.le⟩
      let a := q.1-h
      let G t := guard (t,f t)
      have ha : a < q.1 := by unfold a; linarith
      have hg' : ContinuousOn G (Icc a q.1) := hg.comp (continuousOn_id.prodMk hf) hT
      have hGq : δ < G q.1 := by simpa [G,hd] using hgood
      let T := Icc a q.1 ∩ G ⁻¹' {δ}
      by_cases hne : T.Nonempty
      · have hmem : sSup T ∈ T := by
          apply IsClosed.csSup_mem (hg'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) hne
          exact ⟨q.1,fun t ht ↦ ht.1.2⟩
        obtain ⟨⟨hu,hv⟩,(he : G (sSup T) = δ)⟩ := hmem
        have hv' : sSup T < q.1 := hv.lt_of_ne (by rintro eq; rw [eq] at he; linarith)
        refine ⟨⟨sSup T,f,hv',hd,hf.mono (Icc_subset_Icc hu le_rfl),
          fun t ht ↦ hT t ⟨hu.trans ht.1,ht.2⟩,he,?_⟩⟩
        intro t ht
        refine no_level_gt hg' hGq ⟨hu.trans ht.1.le,ht.2⟩ ?_
        intro v hve hbad
        have hw : v ∈ T := ⟨⟨hu.trans (ht.1.le.trans hve.1),hve.2⟩,hbad⟩
        exact (ht.1.trans_le hve.1).not_ge (le_csSup ⟨q.1,fun x hx ↦ hx.1.2⟩ hw)
      · have allgood : ∀ t ∈ Icc a q.1, δ < G t := by
          intro t ht
          apply no_level_gt hg' hGq ht
          intro v hve he; exact hne ⟨v,⟨⟨ht.1.trans hve.1,hve.2⟩,he⟩⟩
        have hat : a ∈ Icc a q.1 := left_mem_Icc.mpr ha.le
        obtain ⟨s⟩ := ih (a,f a) (hT a hat) (allgood a hat) (by
          dsimp [a]; rw [Nat.cast_succ] at hlt; linarith)
        exact ⟨s.append f ha rfl hd hf hT allgood⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((p.1-lo)/h)
  exact aux N p hp hgp (by linarith [(div_lt_iff₀ hh).mp hN])
namespace Strip
variable {Q : Set Plane} {guard : Plane → ℝ} {δ : ℝ} {p q : Plane}
private theorem overlap {s : Strip Q guard δ p} {r : Strip Q guard δ q}
    (atlas : ChartedOn Q {v | v ∈ Q ∧ δ ≤ guard v}) {S : Set ℝ}
    (hS : IsPreconnected S) (hs : S ⊆ Icc s.left p.1) (hr : S ⊆ Icc r.left q.1)
    {t : ℝ} (ht : t ∈ S) (he : s.f t = r.f t) : EqOn s.f r.f S :=
  unique_section atlas hS (s.cont.mono hs) (r.cont.mono hr)
    (fun x hx ↦ ⟨s.trace x (hs hx), s.in_guard (hs hx)⟩)
    (fun x hx ↦ s.trace x (hs hx)) (fun x hx ↦ r.trace x (hr hx)) ht he
theorem witness_eq_of_meet {s : Strip Q guard δ p} {r : Strip Q guard δ q}
    (atlas : ChartedOn Q {v | v ∈ Q ∧ δ ≤ guard v}) {t : ℝ}
    (hts : t ∈ Icc s.left p.1) (htr : t ∈ Icc r.left q.1) (he : s.f t = r.f t) :
    s.witness = r.witness := by
  let a := max s.left r.left
  have hat : a ≤ t := max_le hts.1 htr.1
  have hs := Icc_subset_Icc (le_max_left s.left r.left) hts.2
  have hr := Icc_subset_Icc (le_max_right s.left r.left) htr.2
  have e := overlap atlas isPreconnected_Icc hs hr (right_mem_Icc.mpr hat) he
    (left_mem_Icc.mpr hat)
  rcases lt_trichotomy s.left r.left with hl|hl|hl
  · rw [max_eq_right hl.le] at e
    have h := s.good _ ⟨hl, htr.1.trans hts.2⟩; rw [e, r.level] at h; exact h.false.elim
  · rw [hl, max_self] at e
    exact Prod.ext hl (by change s.f s.left = r.f r.left; rwa [hl])
  · rw [max_eq_left hl.le] at e
    have h := r.good _ ⟨hl, hts.1.trans htr.2⟩; rw [← e, s.level] at h; exact h.false.elim
theorem agree {s : Strip Q guard δ p} {r : Strip Q guard δ q}
    (atlas : ChartedOn Q {v | v ∈ Q ∧ δ ≤ guard v}) (he : s.witness = r.witness)
    {t : ℝ} (hts : t ∈ Icc s.left p.1) (htr : t ≤ q.1) : s.f t = r.f t := by
  have e1 : s.left = r.left := congrArg Prod.fst he
  have e2 : s.f s.left = r.f r.left := congrArg Prod.snd he
  rw [← e1] at e2
  exact overlap atlas isPreconnected_Icc (Icc_subset_Icc le_rfl hts.2) (Icc_subset_Icc e1.ge htr)
    (left_mem_Icc.mpr hts.1) e2 (right_mem_Icc.mpr hts.1)
end Strip
theorem finite_cover {Q : Set Plane} {guard : Plane → ℝ} {δ : ℝ}
    (atlas : ChartedOn Q {p | p ∈ Q ∧ δ ≤ guard p})
    (hc : IsCompact {p | p ∈ Q ∧ δ ≤ guard p}) (hg : ContinuousOn guard Q)
    (S : Finset Plane) (hS : ∀ p ∈ S, p ∈ Q ∧ δ < guard p) :
    ∃ W : Finset Plane, (∀ w ∈ W, w ∈ Q ∧ guard w = δ) ∧
      ∃ (p : W → Plane) (s : ∀ w : W, Strip Q guard δ (p w)),
        (∀ w, (s w).witness = w.val) ∧
        ∀ v ∈ S, ∃ w : W, v.1 ∈ Ioc (s w).left (p w).1 ∧ (s w).f v.1 = v.2 := by
  classical
  let s (z : S) := (exists_strip atlas hc hg z.val (hS z.val z.2).1 (hS z.val z.2).2).some
  let W := Finset.univ.image (fun z : S ↦ (s z).witness)
  have iw (w : W) : ∃ z : S, (s z).witness = w.val ∧
      ∀ y : S, (s y).witness = w.val → y.val.1 ≤ z.val.1 := by
    let T := Finset.univ.filter fun z : S ↦ (s z).witness = w.val
    obtain ⟨k,-,hk⟩ := Finset.mem_image.mp w.2
    have hne : T.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
    obtain ⟨z,hz,hm⟩ := T.exists_max_image (fun z ↦ z.val.1) hne
    exact ⟨z,(Finset.mem_filter.mp hz).2,fun y hy ↦ hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩
  choose z hz hm using iw
  refine ⟨W,?_,fun w ↦ (z w).val,fun w ↦ s (z w),hz,?_⟩
  · intro w hw
    obtain ⟨y,-,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(s y).witness_mem,(s y).level⟩
  · intro v hv
    let y : S := ⟨v,hv⟩
    let w : W := ⟨(s y).witness, Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩
    have he : (s (z w)).witness = (s y).witness := hz w
    have e1 : (s (z w)).left = (s y).left := congrArg Prod.fst he
    have hright := hm w y rfl
    refine ⟨w,⟨e1 ▸ (s y).lt_right,hright⟩,?_⟩
    exact ((s y).agree atlas he.symm (right_mem_Icc.mpr (s y).lt_right.le) hright).symm.trans (s y).dest
end Erdos1083.ArcTopology
end File_ArcTopology

section File_ArcPlane
/-  # Plane polynomial graph charts and curvature -/
namespace Erdos1083.ArcPlane
open Erdos1083.ArcTopology MvPolynomial Set Filter
open scoped Topology ContDiff
abbrev Poly := MvPolynomial (Fin 2) ℝ
noncomputable def ev (f : Poly) (z : Plane) : ℝ := eval ![z.1,z.2] f
@[simp] theorem ev_C (c : ℝ) (z : Plane) : ev (C c) z = c := by simp [ev]
@[simp] theorem ev_X0 (z : Plane) : ev (X 0) z = z.1 := by simp [ev]
@[simp] theorem ev_X1 (z : Plane) : ev (X 1) z = z.2 := by simp [ev]
@[simp] theorem ev_add (p q : Poly) (z : Plane) : ev (p+q) z = ev p z + ev q z := map_add ..
@[simp] theorem ev_mul (p q : Poly) (z : Plane) : ev (p*q) z = ev p z * ev q z := map_mul ..
@[simp] theorem ev_sub (p q : Poly) (z : Plane) : ev (p-q) z = ev p z - ev q z := map_sub ..
@[simp] theorem ev_pow (p : Poly) (n : ℕ) (z : Plane) : ev (p^n) z = ev p z ^ n := map_pow ..
theorem ev_smooth (p : Poly) {n : ℕ∞ω} : ContDiff ℝ n (ev p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [funext (ev_C c)] using (contDiff_const (c := c) (E := Plane))
  | add p q ihp ihq => simpa only [funext (ev_add p q)] using ihp.add ihq
  | mul_X p i ih =>
    fin_cases i
    · change ContDiff ℝ n (ev (p*X (0:Fin 2))); simpa only [funext (ev_mul p _),ev_X0] using ih.mul (contDiff_fst (E := ℝ) (F := ℝ))
    · change ContDiff ℝ n (ev (p*X (1:Fin 2))); simpa only [funext (ev_mul p _),ev_X1] using ih.mul (contDiff_snd (E := ℝ) (F := ℝ))
noncomputable def differential (f : Poly) (z : Plane) : Plane →L[ℝ] ℝ :=
  ev (pderiv 0 f) z • ContinuousLinearMap.fst ℝ ℝ ℝ + ev (pderiv 1 f) z • ContinuousLinearMap.snd ℝ ℝ ℝ
@[simp] lemma differential_apply (p : Poly) (z v : Plane) :
    differential p z v = ev (pderiv 0 p) z*v.1 + ev (pderiv 1 p) z*v.2 := rfl
theorem ev_derivative (p : Poly) (z : Plane) : HasFDerivAt (ev p) (differential p z) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : differential (C c) z = 0 := by apply ContinuousLinearMap.ext; intro x; simp [ev]
    simpa only [funext (ev_C c), h] using hasFDerivAt_const (𝕜 := ℝ) c z
  | add p q ihp ihq =>
    have h : differential (p+q) z = differential p z + differential q z := by apply ContinuousLinearMap.ext; intro x; simp; ring
    simpa only [funext (ev_add p q), h, Pi.add_def] using ihp.add ihq
  | mul_X p i ih =>
    fin_cases i
    · change HasFDerivAt (ev (p * X (0:Fin 2))) (differential (p * X (0:Fin 2)) z) z
      rw [show ev (p * X (0:Fin 2)) = ev p * Prod.fst from funext fun x ↦ by simp]
      rw [show differential (p*X (0:Fin 2)) z = ev p z • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • differential p z by
        apply ContinuousLinearMap.ext; intro x; simp [pderiv_X,ev]; ring]
      exact ih.mul hasFDerivAt_fst
    · change HasFDerivAt (ev (p * X (1:Fin 2))) (differential (p * X (1:Fin 2)) z) z
      rw [show ev (p * X (1:Fin 2)) = ev p * Prod.snd from funext fun x ↦ by simp]
      rw [show differential (p*X (1:Fin 2)) z = ev p z • ContinuousLinearMap.snd ℝ ℝ ℝ + z.2 • differential p z by
        apply ContinuousLinearMap.ext; intro x; simp [pderiv_X,ev]; ring]
      exact ih.mul hasFDerivAt_snd
private lemma inv_partial {p : Poly} {z : Plane} (hy : ev (pderiv 1 p) z ≠ 0) :
    (fderiv ℝ (ev p) z ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  rw [(ev_derivative p z).fderiv]
  let L := differential p z ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL (r : ℝ) : L r = ev (pderiv 1 p) z*r := by simp [L]
  have hk : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr (by intro x y hxy; simpa [hL,hy] using hxy)
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr (fun y ↦ ⟨y / ev (pderiv 1 p) z,by change L _ = _; rw [hL]; field_simp⟩)
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hr,rfl⟩
def Z (p : Poly) := {z : Plane | ev p z = 0}
theorem polynomial_charted (p : Poly) (K : Set Plane) (hk : ∀ z ∈ K,
    ev p z = 0 ∧ ev (pderiv 1 p) z ≠ 0) : ChartedOn (Z p) K := by
  intro z hz
  obtain ⟨he,hy⟩ := hk z hz
  let h := (ev_smooth p (n := 2)).contDiffAt (x := z)
  let f := h.implicitFunction (by decide : (2 : ℕ∞ω) ≠ 0) (inv_partial hy)
  have hff : ContDiffAt ℝ 2 f z.1 := h.contDiffAt_implicitFunction (by decide) (inv_partial hy)
  have hu : ∀ᶠ v : Plane in 𝓝 z, ev p v = 0 ↔ f v.1 = v.2 := by
    rw [← he]; exact h.eventually_apply_eq_iff_implicitFunction ..
  obtain ⟨I,J,hi,hzI,hj,hzJ,hIJ⟩ := mem_nhds_prod_iff'.1 hu
  obtain ⟨A,hA,ha⟩ := contDiffAt_zero.mp (hff.of_le (by decide))
  have ht : ∀ᶠ x in 𝓝 z.1, ev p (x,f x) = 0 := by rw [← he]; exact h.eventually_apply_implicitFunction ..
  obtain ⟨B,hB,hob,hzB⟩ := mem_nhds_iff.1 (ht.and (mem_of_superset hA (fun _ hx ↦ hx)))
  let c : Chart (Z p) := ⟨B ∩ I, J, hob.inter hi, hj, f,
    ha.mono (fun x hx ↦ (hB hx.1).2), fun x hx ↦ (hB hx.1).1,
    fun x hx hI hJ ↦ (hIJ ⟨hI.2,hJ⟩).mp hx⟩
  exact ⟨c,⟨hzB,hzI⟩,hzJ⟩
noncomputable abbrev dx (P : Poly) : Poly := pderiv 0 P
noncomputable abbrev dy (P : Poly) : Poly := pderiv 1 P
noncomputable def curvature (P : Poly) : Poly :=
  dx (dx P) * (dy P)^2 - (dy (dx P)+dx (dy P)) * dx P * dy P + dy (dy P) * (dx P)^2
private theorem d_on_graph (P : Poly) {f : ℝ → ℝ} {x v : ℝ} (dv : HasDerivAt f v x) :
    HasDerivAt (fun t ↦ ev P (t,f t)) (ev (dx P) (x,f x) + ev (dy P) (x,f x)*v) x := by
  have d := (ev_derivative P (x,f x)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk dv)
  simpa only [Function.comp_def, differential_apply, id_eq, mul_one] using d
theorem on_graph_deriv (P : Poly) {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (hZ : ∀ᶠ t in 𝓝 x, ev P (t,f t) = 0) (hy : ev (dy P) (x,f x) ≠ 0) :
    HasDerivAt f (-ev (dx P) (x,f x) / ev (dy P) (x,f x)) x := by
  let z : Plane := (x,f x)
  let smooth := (ev_smooth P (n := 2)).contDiffAt (x := z)
  let ft := smooth.implicitFunction (by decide : (2 : ℕ∞ω) ≠ 0) (inv_partial hy)
  have hft : ContDiffAt ℝ 2 ft x := smooth.contDiffAt_implicitFunction (by decide) (inv_partial hy)
  have eqt : f =ᶠ[𝓝 x] ft := by
    have hT := (continuousAt_id.prodMk hc).tendsto
    have local_iff : ∀ᶠ q in 𝓝 z, ev P q = ev P z ↔ ft q.1 = q.2 :=
      smooth.eventually_apply_eq_iff_implicitFunction (by decide) (inv_partial hy)
    filter_upwards [hT.eventually local_iff,hZ] with u hu hz
    exact (hu.mp (hz.trans hZ.self_of_nhds.symm)).symm
  have d₀ := (hft.differentiableAt (by decide)).hasDerivAt.congr_of_eventuallyEq eqt
  have d := d_on_graph P d₀
  have e₀ := (d.congr_of_eventuallyEq (show (fun _ ↦ (0:ℝ)) =ᶠ[𝓝 x] (fun t ↦ ev P (t,f t)) from hZ.mono (fun _ ht ↦ ht.symm))).deriv
  rw [deriv_const] at e₀
  rw [show -ev (dx P) (x,f x) / ev (dy P) (x,f x) = deriv ft x from (div_eq_iff hy).2 (by linarith)]
  exact d₀
theorem on_graph_deriv2 (P : Poly) {f : ℝ → ℝ} {I : Set ℝ} (hi : IsOpen I)
    (hc : ContinuousOn f I) (hZ : ∀ t ∈ I, ev P (t,f t) = 0)
    {x : ℝ} (hx : x ∈ I) (hy : ev (dy P) (x,f x) ≠ 0) :
    HasDerivAt (deriv f) (-ev (curvature P) (x,f x) / (ev (dy P) (x,f x))^3) x := by
  let G (Q : Poly) (t : ℝ) := ev Q (t,f t)
  have d1 (t) (ht : t ∈ I) (h : G (dy P) t ≠ 0) : HasDerivAt f (-G (dx P) t / G (dy P) t) t :=
    on_graph_deriv _ (hc.continuousAt (hi.mem_nhds ht)) ((hi.eventually_mem ht).mono hZ) h
  have d0 := d1 x hx hy
  have hcy : ContinuousAt (G (dy P)) x := (ev_smooth _ (n := 1)).continuous.continuousAt.comp
    (continuousAt_id.prodMk (hc.continuousAt (hi.mem_nhds hx)))
  have heq : deriv f =ᶠ[𝓝 x] fun t ↦ -G (dx P) t / G (dy P) t := by
    filter_upwards [hi.eventually_mem hx, hcy.eventually_ne hy] with t ht hd
    exact (d1 t ht hd).deriv
  have du := ((d_on_graph (dx P) d0).neg.div (d_on_graph (dy P) d0) hy).congr_of_eventuallyEq heq
  apply du.congr_deriv
  dsimp [G,curvature]; simp only [ev_add,ev_sub,ev_mul,ev_pow]
  field_simp; ring
theorem no_three_on_line (P : Poly) {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hZ : ∀ t ∈ Icc a b, ev P (t,f t) = 0)
    (hy : ∀ t ∈ Ioo a b, ev (dy P) (t,f t) ≠ 0)
    (hκ : ∀ t ∈ Ioo a b, ev (curvature P) (t,f t) ≠ 0)
    {u v w : ℝ} (hu : a ≤ u) (hv : u < v) (hw : v < w) (hb : w ≤ b) (m k : ℝ)
    (h1 : f u = m*u+k) (h2 : f v = m*v+k) (h3 : f w = m*w+k) : False := by
  let J := Ioo a b
  let g t := f t - m*t
  let dg t := deriv f t - m
  let d2 t := -ev (curvature P) (t,f t) / (ev (dy P) (t,f t))^3
  have hd2 t (ht : t ∈ J) : HasDerivAt (deriv f) (d2 t) t :=
    on_graph_deriv2 P isOpen_Ioo (hc.mono Ioo_subset_Icc_self) (fun t hh ↦ hZ t (Ioo_subset_Icc_self hh)) ht (hy t ht)
  have hd t (ht : t ∈ J) : HasDerivAt g (dg t) t := by
    have hft := on_graph_deriv P ((hc.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht))
      ((isOpen_Ioo.eventually_mem ht).mono (fun t hh ↦ hZ t (Ioo_subset_Icc_self hh))) (hy t ht)
    simpa only [g,dg,hft.deriv,Pi.sub_def,id_eq,mul_one] using hft.sub ((hasDerivAt_id t).const_mul m)
  have hdc t (ht : t ∈ J) : HasDerivAt dg (d2 t) t := (hd2 t ht).sub_const m
  have hgc : ContinuousOn g (Icc a b) := hc.sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨c,hc',hzero⟩ := exists_hasDerivAt_eq_zero hv
    (hgc.mono (Icc_subset_Icc hu (hw.le.trans hb))) (show g u = g v by dsimp [g]; rw [h1,h2]; ring)
    (fun t ht ↦ hd t ⟨hu.trans_lt ht.1,ht.2.trans_le (hw.le.trans hb)⟩)
  obtain ⟨d,hd',hzero'⟩ := exists_hasDerivAt_eq_zero hw
    (hgc.mono (Icc_subset_Icc (hu.trans hv.le) hb)) (show g v = g w by dsimp [g]; rw [h2,h3]; ring)
    (fun t ht ↦ hd t ⟨(hu.trans hv.le).trans_lt ht.1,ht.2.trans_le hb⟩)
  have hcd : c < d := hc'.2.trans hd'.1
  have incl : Icc c d ⊆ J := fun t ht ↦ ⟨(hu.trans_lt hc'.1).trans_le ht.1,ht.2.trans_lt (hd'.2.trans_le hb)⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero hcd (fun t ht ↦ (hdc t (incl ht)).continuousAt.continuousWithinAt)
    (hzero.trans hzero'.symm) (fun t ht ↦ hdc t (incl (Ioo_subset_Icc_self ht)))
  exact (div_ne_zero (neg_ne_zero.mpr (hκ _ (incl (Ioo_subset_Icc_self hz))))
    (pow_ne_zero _ (hy _ (incl (Ioo_subset_Icc_self hz))))) he
theorem totalDegree_partial_le (P : Poly) (j : Fin 2) : (pderiv j P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hn : coeff m (pderiv j P) ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hn
  have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hn))
  rw [Finsupp.sum_add_index] at this
  · exact Nat.le_trans (Nat.le_add_right ..) this
  · simp
  · simp
theorem curvature_degree (P : Poly) : (curvature P).totalDegree ≤ 3 * P.totalDegree := by
  let d := P.totalDegree
  have dyD : (dy P).totalDegree ≤ d := totalDegree_partial_le ..
  have dxD : (dx P).totalDegree ≤ d := totalDegree_partial_le ..
  have dxx : (dx (dx P)).totalDegree ≤ d := (totalDegree_partial_le (dx P) 0).trans dxD
  have dyx : (dy (dx P)).totalDegree ≤ d := (totalDegree_partial_le (dx P) 1).trans dxD
  have dxy : (dx (dy P)).totalDegree ≤ d := (totalDegree_partial_le (dy P) 0).trans dyD
  have dyy : (dy (dy P)).totalDegree ≤ d := (totalDegree_partial_le (dy P) 1).trans dyD
  unfold curvature; apply (totalDegree_add ..).trans; apply max_le
  · apply (totalDegree_sub ..).trans; apply max_le
    · apply (totalDegree_mul ..).trans; have := totalDegree_pow (dy P) 2; omega
    · apply (totalDegree_mul ..).trans; have := totalDegree_mul (dy (dx P) + dx (dy P)) (dx P)
      have := totalDegree_add (dy (dx P)) (dx (dy P)); omega
  · apply (totalDegree_mul ..).trans; have := totalDegree_pow (dx P) 2; omega
noncomputable def test (P : Poly) : Poly := dy P * curvature P
theorem test_degree (P : Poly) : (test P).totalDegree ≤ 4*P.totalDegree := by
  apply (totalDegree_mul ..).trans
  have : (dy P).totalDegree ≤ P.totalDegree := totalDegree_partial_le ..
  have := curvature_degree P; omega
theorem exists_bent (P : Poly) {z : Plane} (hz : z ∈ Z P) (hy : ev (dy P) z ≠ 0)
    (hnl : ∀ m k : ℝ, {t | ev P (t,m*t+k) = 0}.Finite) :
    ∃ v ∈ Z P, ev (test P) v ≠ 0 := by
  let Q := {q : Plane | ev P q = 0 ∧ ev (dy P) q ≠ 0}
  obtain ⟨C,hi,hj⟩ := polynomial_charted P Q (fun _ h ↦ h) z ⟨hz,hy⟩
  have hsv : C.f z.1 = z.2 := C.unique _ hz hi hj
  have hd : ContinuousAt (fun t ↦ ev (dy P) (t,C.f t)) z.1 := (ev_smooth _ (n:=1)).continuous.continuousAt.comp
    (continuousAt_id.prodMk (C.cont.continuousAt (C.openI.mem_nhds hi)))
  have hsite : ev (dy P) (z.1,C.f z.1) ≠ 0 := by simpa only [hsv] using hy
  obtain ⟨a,b,hab,HI⟩ := ((C.openI.eventually_mem hi).and (hd.eventually_ne hsite)).exists_Ioo_subset
  have hI : Ioo a b ⊆ C.I := fun t ht ↦ (HI ht).1
  have hY t (ht : t ∈ Ioo a b) : ev (dy P) (t,C.f t) ≠ 0 := (HI ht).2
  have hZ t (ht : t ∈ Ioo a b) : ev P (t,C.f t) = 0 := C.trace _ (hI ht)
  have hC := C.cont.mono hI
  by_contra! h
  have hκ t (ht : t ∈ Ioo a b) : ev (curvature P) (t,C.f t) = 0 := by
    have d := h _ (hZ t ht); rw [test,ev_mul] at d; exact (mul_eq_zero.mp d).resolve_left (hY t ht)
  have D₁ t (ht : t ∈ Ioo a b) := on_graph_deriv P (C.cont.continuousAt (C.openI.mem_nhds (hI ht)))
    ((isOpen_Ioo.eventually_mem ht).mono hZ) (hY t ht)
  have D₂ t (ht : t ∈ Ioo a b) : HasDerivAt (deriv C.f) 0 t := by
    simpa [hκ t ht] using on_graph_deriv2 P isOpen_Ioo hC hZ ht (hY t ht)
  obtain ⟨m,hm⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (fun t ht ↦ (D₂ t ht).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (c := (0:ℝ))) (fun t ht ↦ by simp [(D₂ t ht).deriv])
  have hm' t (ht : t ∈ Ioo a b) : deriv C.f t = m := by simpa using hm ht
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (fun t ht ↦ (D₁ t ht).differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℝ (fun t : ℝ ↦ m*t) (Ioo a b) by fun_prop)
    (fun t ht ↦ by rw [hm' t ht]; simp)
  apply (Set.Ioo_infinite (lt_trans hab.1 hab.2))
  exact (hnl m c).subset (fun t ht ↦ show ev P (t,m*t+c) = 0 by rw [← show C.f t = m*t+c from hc ht]; exact hZ t ht)
def ZeroBudget (P : Poly) (e : ℕ) : Prop := ∀ (T : Poly), (∃ z ∈ Z P, ev T z ≠ 0) →
  ∀ Y : Finset Plane, (∀ z ∈ Y, z ∈ Z P ∧ ev T z = 0) → Y.card ≤ e*T.totalDegree
structure Family (P : Poly) (S : Finset Plane) where
  bad : Finset Plane
  walls : Finset Plane
  point : walls → Plane
  graph : walls → ℝ → ℝ
  cont : ∀ w, ContinuousOn (graph w) (Icc w.val.1 (point w).1)
  trace : ∀ w t, t ∈ Icc w.val.1 (point w).1 → (t,graph w t) ∈ Z P
  regular : ∀ w t, t ∈ Icc w.val.1 (point w).1 → ev (dy P) (t,graph w t) ≠ 0
  cover : ∀ v ∈ S, v ∉ bad → ∃ w, v.1 ∈ Ioc w.val.1 (point w).1 ∧ graph w v.1 = v.2
  disjoint : ∀ (v w : walls) (t : ℝ), t ∈ Icc v.val.1 (point v).1 → t ∈ Icc w.val.1 (point w).1 →
    graph v t = graph w t → v = w
  noncollinear : ∀ w u v t m k, w.val.1 ≤ u → u < v → v < t → t ≤ (point w).1 →
    graph w u = m*u+k → graph w v = m*v+k → graph w t ≠ m*t+k
theorem exists_family {P : Poly} {e : ℕ} (budget : ZeroBudget P e)
    (H : ∃ v ∈ Z P, ev (test P) v ≠ 0)
    (S : Finset Plane) (hS : ∀ z ∈ S, z ∈ Z P) :
    ∃ C : Family P S, C.bad.card ≤ 4*e*P.totalDegree ∧
      C.walls.card ≤ e*(8*P.totalDegree+2) := by
  classical
  let B := S.filter (fun z ↦ ev (test P) z = 0)
  have hb : B.card ≤ 4*e*P.totalDegree := calc
    _ ≤ _ := budget _ H _ (fun z hz ↦ ⟨hS _ (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩)
    _ ≤ e*(4*P.totalDegree) := Nat.mul_le_mul_left _ (test_degree P)
    _ = _ := by ring
  let T := S \ B
  by_cases hne : T.Nonempty
  swap
  · let f : Family P S := { bad:=B, walls:=∅, point:=fun w ↦ w, graph:=fun _ _ ↦ 0
                            cont:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2)
                            trace:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2)
                            regular:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2)
                            cover:=fun v hv h ↦ (hne ⟨v,Finset.mem_sdiff.mpr ⟨hv,h⟩⟩).elim
                            disjoint:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2)
                            noncollinear:=fun w ↦ False.elim (Finset.notMem_empty w.val w.2) }
    exact ⟨f,hb, Nat.zero_le _⟩
  let r2 (z : Plane) := z.1^2+z.2^2
  obtain ⟨z,hz,hR⟩ := T.exists_max_image r2 hne
  let R := r2 z+1
  let guard (p : Plane) := max 0 (R-r2 p)*(ev (test P) p)^2
  have hc : Continuous guard := by unfold guard r2; exact (continuous_const.max (continuous_const.sub
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).mul ((ev_smooth _ (n:=1)).continuous.pow 2)
  have hpos (p : Plane) (hp : p ∈ T) : 0 < guard p := by
    have h : ev (test P) p ≠ 0 := fun he ↦ (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,he⟩)
    apply mul_pos (lt_of_lt_of_le _ (le_max_right _ _)) (sq_pos_of_ne_zero h)
    dsimp [R]; linarith [hR p hp]
  obtain ⟨v,hv,hlo⟩ := T.exists_min_image guard hne
  let δ := guard v / 2
  have hδ : 0 < δ := by unfold δ; exact half_pos (hpos v hv)
  have Hge (v : Plane) (hv : δ ≤ guard v) : 0 < R-r2 v ∧ ev (test P) v ≠ 0 := by
    have hp := hδ.trans_le hv
    constructor
    · by_contra! h; simp [guard,max_eq_left h] at hp
    · intro h; simp [guard,h] at hp
  let K := {p | p ∈ Z P ∧ δ ≤ guard p}
  have hgyn (p : Plane) (hp : p ∈ K) : ev (dy P) p ≠ 0 := by
    have m := (Hge p hp.2).2; rw [test,ev_mul] at m; exact left_ne_zero_of_mul m
  have hcl : IsClosed K := (isClosed_singleton.preimage (ev_smooth P (n:=1)).continuous).inter (isClosed_le continuous_const hc)
  have hcmp : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl (s := Icc (-(R+1)) (R+1) ×ˢ Icc (-(R+1)) (R+1)) ?_
    intro p hp
    have t := (Hge p hp.2).1
    dsimp [r2] at t
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg (p.1),sq_nonneg (p.2),sq_nonneg (p.1+1/2),sq_nonneg (p.1-1/2),sq_nonneg (p.2+1/2),sq_nonneg (p.2-1/2)]
  have atlas := polynomial_charted P K fun z hz ↦ ⟨hz.1,hgyn z hz⟩
  have ht (t : Plane) (ht : t ∈ T) : t ∈ Z P ∧ δ < guard t := ⟨hS t (Finset.mem_sdiff.mp ht).1,
    lt_of_lt_of_le (half_lt_self (hpos v hv)) (hlo t ht)⟩
  obtain ⟨W,hw,p,s,hs,hcover⟩ := finite_cover atlas hcmp hc.continuousOn T ht
  have hleft (w : W) : (s w).left = w.val.1 := congrArg Prod.fst (hs w)
  have hK (w : W) (t) (ht : t ∈ Icc (s w).left (p w).1) : (t,(s w).f t) ∈ K :=
    ⟨(s w).trace t ht, (s w).in_guard ht⟩
  let F : Family P S := {
    bad := B
    walls := W
    point := p
    graph := fun w ↦ (s w).f
    cont := fun w ↦ hleft w ▸ (s w).cont
    trace := fun w t ht ↦ (s w).trace t (hleft w ▸ ht)
    regular := fun w t ht ↦ hgyn _ (hK w t (hleft w ▸ ht))
    cover := fun v hv h ↦ by simpa only [hleft] using hcover v (Finset.mem_sdiff.mpr ⟨hv,h⟩)
    disjoint := fun w u t htw htu he ↦ Subtype.ext ((hs w).symm.trans (((s w).witness_eq_of_meet atlas
      (hleft w ▸ htw) (hleft u ▸ htu) he).trans (hs u)))
    noncollinear := fun w u v t m k hu hv ht hbu h1 h2 h3 ↦
      no_three_on_line P (s w).cont (s w).trace (fun z hz ↦ hgyn _ (hK _ z (Ioo_subset_Icc_self hz)))
        (fun z hz ↦ right_ne_zero_of_mul ((by simpa only [test,ev_mul] using (Hge _ (hK w z (Ioo_subset_Icc_self hz)).2).2)))
        (hleft w ▸ hu) hv ht hbu m k h1 h2 h3 }
  refine ⟨F,hb,?_⟩
  let L : Poly := C R - X 0 ^ 2 - X 1 ^ 2
  let q : Poly := L * (test P)^2 - C δ
  have hq (z : Plane) (h : δ ≤ guard z) : ev q z = guard z-δ := by
    simp only [q,L,ev_sub,ev_mul,ev_pow,ev_C,ev_X0,ev_X1,guard,max_eq_right (Hge z h).1.le,r2]; ring
  have hL : L.totalDegree ≤ 2 := by
    apply (totalDegree_sub ..).trans; apply max_le
    · apply (totalDegree_sub ..).trans; simp
    · simp
  have hqd : q.totalDegree ≤ 8*P.totalDegree+2 := by
    apply (totalDegree_sub ..).trans; apply max_le _ (by simp)
    apply (totalDegree_mul ..).trans; have := totalDegree_pow (test P) 2; have := test_degree P; omega
  have hqn : ∃z ∈ Z P, ev q z ≠ 0 := ⟨v,(ht v hv).1,by rw [hq v (ht v hv).2.le]; exact sub_ne_zero.mpr (ht v hv).2.ne'⟩
  exact (budget _ hqn _ (fun w hu ↦ ⟨(hw w hu).1,by rw [hq w (hw w hu).2.ge,(hw w hu).2, sub_self]⟩)).trans (Nat.mul_le_mul_left _ hqd)
theorem exists_family_of_model {P : Poly} {e : ℕ} (χ : Poly → Prop)
    (hz : ∀ q, χ q → ∀ z ∈ Z P, ev q z = 0)
    (budget : ∀ q, ¬χ q → ∀ Y : Finset Plane, (∀ z ∈ Y, z ∈ Z P ∧ ev q z = 0) →
      Y.card ≤ e*q.totalDegree)
    (hfy : ¬χ (dy P)) (hnl : ∀ (m k : ℝ), ¬χ (X 1-(C m*X 0+C k)))
    (S : Finset Plane) (hS : ∀ z ∈ S, z ∈ Z P) :
    ∃ C : Family P S, C.bad.card ≤ 4*e*P.totalDegree ∧ C.walls.card ≤ e*(8*P.totalDegree+2) := by
  classical
  by_cases h : ∃ z ∈ S, ev (dy P) z ≠ 0
  swap
  · push Not at h
    let f : Family P S := { bad:=S, walls:=∅, point:=fun w ↦ w, graph:=fun _ _ ↦ 0
                            cont:=fun w ↦ (Finset.notMem_empty w.val w.2).elim
                            trace:=fun w ↦ (Finset.notMem_empty w.val w.2).elim
                            regular:=fun w ↦ (Finset.notMem_empty w.val w.2).elim
                            cover:=fun _ hv hn ↦ (hn hv).elim
                            disjoint:=fun w ↦ (Finset.notMem_empty w.val w.2).elim
                            noncollinear:=fun w ↦ (Finset.notMem_empty w.val w.2).elim }
    refine ⟨f, (budget _ hfy S (fun z hz ↦ ⟨hS z hz,h z hz⟩)).trans ?_,Nat.zero_le _⟩
    exact (Nat.mul_le_mul_left e (totalDegree_partial_le P 1)).trans
      (Nat.mul_le_mul_right _ (by omega : e ≤ 4*e))
  obtain ⟨v,hv,hg⟩ := h
  apply exists_family (fun q hq ↦ budget q (fun hχ ↦ hq.elim fun w hw ↦ hw.2 (hz q hχ w hw.1)))
    (exists_bent P (hS _ hv) hg ?_) S hS
  intro m k
  let T : Poly := X 1 - (C m*X 0+C k)
  by_contra H
  obtain ⟨U,hU,hcard⟩ := Set.Infinite.exists_subset_card_eq H (e*T.totalDegree+1)
  let f (t : ℝ) : Plane := (t,m*t+k)
  have B := budget T (hnl m k) (U.image f) (by
    intro z hz; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hU ht, by simp [T,f]⟩)
  rw [Finset.card_image_of_injective _ (fun _ _ heq ↦ congrArg Prod.fst heq),hcard] at B
  omega
end Erdos1083.ArcPlane
end File_ArcPlane

