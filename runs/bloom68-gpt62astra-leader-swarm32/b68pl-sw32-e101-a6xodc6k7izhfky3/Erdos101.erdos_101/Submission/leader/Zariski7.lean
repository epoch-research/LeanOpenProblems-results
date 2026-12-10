import Mathlib
/-! # Complex density of principal opens at arbitrary affine specializations -/
namespace Erdos101.Zariski7
open Polynomial Ideal Algebra Filter Module
open scoped Polynomial Topology Classical
noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

lemma maximal_character (Q : Ideal A) [Q.IsMaximal] : ∃ c : A →ₐ[ℂ] ℂ, RingHom.ker c = Q := by
  let := Ideal.Quotient.field Q
  let : Module.Finite ℂ (A ⧸ Q) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let c' : (A ⧸ Q) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  use c'.comp (Ideal.Quotient.mkₐ ℂ Q)
  ext x
  change c' (Ideal.Quotient.mk Q x) = 0 ↔ _
  rw [map_eq_zero_iff c' c'.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Extend a complex character across an integral map, allowed a kernel in
that map provided all its elements vanish under the chosen character. -/
lemma lift_character {H : Type*} [CommRing H] [Algebra ℂ H] (h : H →ₐ[ℂ] A)
    (hh : h.toRingHom.IsIntegral) (c : H →ₐ[ℂ] ℂ) (ker : RingHom.ker h ≤ RingHom.ker c) :
    ∃ φ : A →ₐ[ℂ] ℂ, φ.comp h = c := by
  let := h.toRingHom.toAlgebra
  let : Algebra.IsIntegral H A := ⟨hh⟩
  let J := RingHom.ker c
  have : J.IsMaximal := RingHom.ker_isMaximal_of_surjective c fun z => ⟨algebraMap ℂ H z,c.commutes z⟩
  obtain ⟨Q,hQ,hQ'⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) J ker
  obtain ⟨φ,hφ⟩ := maximal_character Q
  use φ; ext x
  have hz : x-algebraMap ℂ H (c x) ∈ J := by change c _ = 0; simp
  have he : h (x-algebraMap ℂ H (c x)) ∈ Q := by
    change x-algebraMap ℂ H (c x) ∈ Ideal.comap (algebraMap H A) Q
    rwa [hQ']
  rw [← hφ] at he
  change φ (h (x - algebraMap ℂ H (c x))) = 0 at he
  simpa [sub_eq_zero] using he

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra R A] [IsScalarTower ℂ R A]
    [IsDomain A] [IsTorsionFree R A] [Algebra.IsIntegral R A] [IsIntegrallyClosed R]

lemma extend_with_root (x : A) (c : R →ₐ[ℂ] ℂ) {y : ℂ}
    (hy : ((minpoly R x).map c.toRingHom).IsRoot y) :
    ∃ φ : A →ₐ[ℂ] ℂ, (∀ t : R, φ (algebraMap R A t) = c t) ∧ φ x = y := by
  let h := (Polynomial.aeval x : R[X] →ₐ[R] A).restrictScalars ℂ
  let g : R[X] →ₐ[ℂ] ℂ := ⟨Polynomial.eval₂RingHom c y, fun z => by simp [Polynomial.algebraMap_apply]⟩
  have hh : h.toRingHom.IsIntegral := by
    apply RingHom.IsIntegral.tower_top Polynomial.C
    have eq : h.toRingHom.comp C = algebraMap R A := by ext; simp [h]
    rw [eq]; exact algebraMap_isIntegral_iff.mpr inferInstance
  have hg : RingHom.ker h ≤ RingHom.ker g := by
    intro f hf
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) (show aeval x f = 0 from hf)
    change g f = 0; rw [hq,map_mul]
    have hy' : g (minpoly R x) = 0 := by simpa [g,←Polynomial.eval_map] using hy.eq_zero
    simp [hy']
  obtain ⟨φ,hr⟩ := lift_character h hh g hg
  refine ⟨φ, fun t => ?_, ?_⟩
  · simpa [h,g] using DFunLike.congr_fun hr (C t)
  · simpa [h,g] using DFunLike.congr_fun hr X

lemma nonzero_const (x : A) (hx : x ≠ 0) : (minpoly R x).coeff 0 ≠ 0 := by
  intro hc
  have hi : IsIntegral R x := Algebra.IsIntegral.isIntegral _
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr hc
  have h0 : q ≠ 0 := by intro hz; exact (minpoly.ne_zero hi) (by simp [hq,hz])
  have ha := minpoly.aeval R x
  rw [hq,map_mul,aeval_X] at ha
  have hd := minpoly.isIntegrallyClosed_dvd hi ((mul_eq_zero.mp ha).resolve_left hx)
  have ht := natDegree_le_of_dvd hd h0
  rw [hq,natDegree_X_mul h0] at ht; omega

lemma induced_root (c : R →ₐ[ℂ] ℂ) (φ : A →ₐ[ℂ] ℂ)
    (h : ∀ t : R, φ (algebraMap R A t) = c t) (x : A) :
    ((minpoly R x).map c.toRingHom).IsRoot (φ x) := by
  have h' : (algebraMap ℂ ℂ).comp c.toRingHom = φ.toRingHom.comp (algebraMap R A) :=
    RingHom.ext fun t => (h t).symm
  have ht := Polynomial.map_aeval_eq_aeval_map h' (minpoly R x) x
  rw [minpoly.aeval,map_zero] at ht
  exact ht.symm

abbrev Params (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev ptChar {n : ℕ} (t : Fin n → ℂ) := MvPolynomial.aeval (R := ℂ) t
abbrev specPoly {n : ℕ} (p : (Params n)[X]) (t : Fin n → ℂ) := p.map (MvPolynomial.eval t)

lemma dense_avoid {n : ℕ} {f : Params n} (hf : f ≠ 0) (t₀ : Fin n → ℂ) {U : Set (Fin n → ℂ)}
    (hu : U ∈ 𝓝 t₀) : ∃ t ∈ U, MvPolynomial.eval t f ≠ 0 := by
  by_contra! h
  obtain ⟨ε,hε,ht⟩ := Metric.mem_nhds_iff.mp hu
  rw [ball_pi _ hε] at ht
  exact hf (MvPolynomial.funext_set _ (fun i => infinite_of_mem_nhds (t₀ i) (Metric.ball_mem_nhds _ hε))
    (fun t ht' => (h _ (ht ht')).trans (map_zero _).symm))

lemma cont_spec {n : ℕ} (p : (Params n)[X]) : Continuous fun tz : (Fin n → ℂ) × ℂ =>
    (specPoly p tz.1).eval tz.2 := by
  simp only [specPoly, eval_map,eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ => ((p.coeff i).continuous_eval.comp continuous_fst).mul
    (continuous_snd.pow _)

lemma cont_cauchy {n : ℕ} {p : (Params n)[X]} (hm : p.Monic) :
    Continuous fun t : Fin n → ℂ => (specPoly p t).cauchyBound := by
  simp only [specPoly,cauchyBound,hm.natDegree_map,(hm.map _).leadingCoeff,nnnorm_one,div_one,coeff_map]
  exact (Continuous.finset_sup_apply fun i _ => (p.coeff i).continuous_eval.nnnorm).add continuous_const

/-- Small value for a monic split polynomial gives a nearby genuine root;
no simplicity of that root in the original fiber is needed. -/
lemma nearby_root {p : ℂ[X]} (hm : p.Monic) {z : ℂ} {ε : ℝ} (he : 0 < ε)
    (hn : ‖p.eval z‖ < ε ^ p.natDegree) : ∃ w, p.IsRoot w ∧ dist z w < ε := by
  by_contra! h
  have hs := IsAlgClosed.splits p
  have hh (y : ℂ) (hy : y ∈ p.roots) : ε ≤ ‖z-y‖ := by simpa only [dist_eq_norm] using h _ ((mem_roots hm.ne_zero).mp hy)
  have hmul := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun _ : ℂ => ε) (fun w => ‖z-w‖) (by intros; positivity) hh
  have hval : (p.roots.map (fun w => ‖z-w‖)).prod = ‖p.eval z‖ := by
    rw [hs.eval_eq_prod_roots_of_monic hm]
    simpa using (p.roots.prod_hom' normHom (fun x : ℂ => z-x))
  rw [hval,Multiset.map_const',Multiset.prod_replicate,←hs.natDegree_eq_card_roots] at hmul
  exact (not_le.mpr hn) hmul

/-- One varying scalar can be prescribed near an arbitrary, even singular,
point of a monic hypersurface while avoiding any proper polynomial exceptional
set in the base. -/
lemma near_hypersurface {n : ℕ} {f : Params n} (hf : f ≠ 0) {p : (Params n)[X]} (hm : p.Monic)
    {t₀ : Fin n → ℂ} {z₀ : ℂ} (hz : (specPoly p t₀).IsRoot z₀) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : Fin n → ℂ) (z : ℂ), dist t t₀ < ε ∧ MvPolynomial.eval t f ≠ 0 ∧ (specPoly p t).IsRoot z ∧ dist z z₀ < ε := by
  have ht : Tendsto (fun s : Fin n → ℂ => ‖(specPoly p s).eval z₀‖) (𝓝 t₀) (𝓝 0) := by
    have hv := ((cont_spec p).comp (continuous_id.prodMk (continuous_const (y := z₀)))).norm.continuousAt (x := t₀)
    change Tendsto _ _ (𝓝 ‖(specPoly p t₀).eval z₀‖) at hv
    rw [hz.eq_zero,_root_.norm_zero] at hv; exact hv
  have hU := (ht.eventually_lt_const (pow_pos he p.natDegree)).and (show ∀ᶠ x in 𝓝 t₀, dist x t₀ < ε from Metric.ball_mem_nhds _ he)
  obtain ⟨t,⟨hvt,hd⟩,hgood⟩ := dense_avoid hf t₀ (U := {x | ‖(specPoly p x).eval z₀‖ < ε ^ p.natDegree ∧ dist x t₀ < ε}) hU
  obtain ⟨z,hz,hn⟩ := nearby_root (z := z₀) (hm.map (MvPolynomial.eval t)) he (by simpa only [hm.natDegree_map] using hvt)
  exact ⟨t,z,hd,hgood,hz,(dist_comm z₀ z) ▸ hn⟩


section normalize


/-- Principal-open density in a normalized integral affine chart. The finitely
many monitored coordinates need not generate the algebra. -/
theorem normalized_approx (n : ℕ) [Algebra (Params n) A] [IsScalarTower ℂ (Params n) A]
    [Algebra.IsIntegral (Params n) A] [Module.IsTorsionFree (Params n) A] {ι : Type*} [Fintype ι] (x : ι → A) (φ₀ : A →ₐ[ℂ] ℂ) (f : A) (hf : f ≠ 0) :
    ∃ cc : ℕ → (A →ₐ[ℂ] ℂ), (∀ k, cc k f ≠ 0) ∧ Tendsto (fun k i => cc k (x i)) atTop (𝓝 (fun i => φ₀ (x i))) := by
  classical
  let R₀ := Params n
  let c₀ : R₀ →ₐ[ℂ] ℂ := φ₀.comp (Algebra.algHom ℂ R₀ A)
  let t₀ := c₀ ∘ MvPolynomial.X
  have comm₀ (t : R₀) : φ₀ (algebraMap R₀ A t) = ptChar t₀ t := DFunLike.congr_fun (MvPolynomial.aeval_unique c₀) t
  let P (i : ι) := minpoly R₀ (x i)
  have mon (i : ι) : (P i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  let B (i : ι) := ((specPoly (P i) t₀).roots.toFinset).erase (φ₀ (x i))
  let θ : A := ∏ i, ∏ y ∈ B i, (x i - algebraMap ℂ A y)
  let V (z : ι → ℂ) := ∏ i, ∏ y ∈ B i, (z i - y)
  have evalV (φ : A →ₐ[ℂ] ℂ) : V (φ ∘ x) = φ θ := by simp [V,θ]
  have hθ : φ₀ θ ≠ 0 := by
    rw [← evalV]; simp only [V, Finset.prod_ne_zero_iff, Function.comp_apply, sub_ne_zero]
    exact fun i _ y hy => (Finset.ne_of_mem_erase hy).symm
  have cV : Continuous V := by dsimp only [V]; fun_prop
  let a₀ := (minpoly R₀ f).coeff 0
  have ha₀ : a₀ ≠ 0 := nonzero_const f hf
  let Q := minpoly R₀ θ
  have mq : Q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have zq : (specPoly Q t₀).IsRoot (φ₀ θ) := induced_root (ptChar t₀) φ₀ comm₀ _
  choose t w ht' hg hw hw' using fun k : ℕ => near_hypersurface ha₀ mq zq (ε := 1/((k:ℝ)+1)) (by positivity)
  have ht : Tendsto t atTop (𝓝 t₀) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (ht' k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hz : Tendsto w atTop (𝓝 (φ₀ θ)) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (hw' k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  choose cc ccT ccθ using fun k => extend_with_root θ (ptChar (t k)) (hw k)
  have ccx (i : ι) (k) : (specPoly (P i) (t k)).IsRoot (cc k (x i)) := induced_root _ _ (ccT k) _
  have hf' (k : ℕ) : cc k f ≠ 0 := by
    intro h
    have := induced_root _ _ (ccT k) f
    apply hg k
    simpa [h,a₀,coeff_zero_eq_eval_zero,IsRoot.def,ptChar] using this
  have bounded (i : ι) : ∃ M : ℝ, ∀ k, cc k (x i) ∈ Metric.closedBall 0 M := by
    have hv := (NNReal.continuous_coe.comp (cont_cauchy (mon i))).continuousAt.tendsto.comp ht
    obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ hv).subset_closedBall 0
    use M; intro k
    have h₁ := hM (Set.mem_range_self k)
    have h₂ := (ccx i k).norm_lt_cauchyBound ((mon i).map _).ne_zero
    rw [Metric.mem_closedBall,dist_zero_right] at h₁ ⊢
    have h3 : ‖cc k (x i)‖ < ((specPoly (P i) (t k)).cauchyBound:ℝ) := by exact_mod_cast h₂
    exact h3.le.trans ((le_abs_self _).trans h₁)
  choose M hM using bounded
  obtain ⟨y,_,j,hj,hconv⟩ := (isCompact_univ_pi fun i => isCompact_closedBall (0:ℂ) (M i)).tendsto_subseq
    (x := fun k i => cc k (x i)) fun k i _ => hM i k
  have cy (i : ι) := (tendsto_pi_nhds.mp hconv) i
  have roots (i : ι) : (specPoly (P i) t₀).IsRoot (y i) := by
    apply Eq.symm
    have he := (cont_spec (P i)).continuousAt.tendsto.comp ((ht.comp hj.tendsto_atTop).prodMk_nhds (cy i))
    apply tendsto_nhds_unique _ he
    change Tendsto (fun k => (specPoly (P i) (t (j k))).eval (cc (j k) (x i))) atTop (𝓝 0)
    simp only [fun k => (ccx i (j k)).eq_zero]; exact tendsto_const_nhds
  have hval : V y = φ₀ θ := by
    apply tendsto_nhds_unique (cV.continuousAt.tendsto.comp hconv)
    change Tendsto (fun k => V (cc (j k) ∘ x)) atTop (𝓝 (φ₀ θ))
    simp only [evalV,ccθ]; exact hz.comp hj.tendsto_atTop
  have yeq : y = φ₀ ∘ x := by
    ext i
    by_contra ne
    have mem : y i ∈ B i := Finset.mem_erase.mpr ⟨ne, Multiset.mem_toFinset.mpr ((mem_roots ((mon i).map _).ne_zero).mpr (roots i))⟩
    apply hθ; rw [← hval]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero mem (sub_self _))
  rw [yeq] at hconv
  exact ⟨cc ∘ j,fun k => hf' _,hconv⟩

end normalize

/-- All principal-open, finite-test approximations on an arbitrary finitely
generated integral complex algebra. No assumption on nonsingularity or on the
dimension of the original specialization. -/
theorem character_approx {ι : Type*} [Fintype ι] (x : ι → A) (φ₀ : A →ₐ[ℂ] ℂ)
    (f : A) (hf : f ≠ 0) : ∃ cc : ℕ → (A →ₐ[ℂ] ℂ),
      (∀ k, cc k f ≠ 0) ∧ Tendsto (fun k i => cc k (x i)) atTop (𝓝 (fun i => φ₀ (x i))) := by
  obtain ⟨n,π,hπ,hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let := π.toRingHom.toAlgebra
  let : IsScalarTower ℂ (Params n) A := IsScalarTower.of_algebraMap_eq fun z => (π.commutes z).symm
  let : Module.IsTorsionFree (Params n) A := Module.isTorsionFree_iff_algebraMap_injective.mpr hπ
  let : Algebra.IsIntegral (Params n) A := ⟨hint⟩
  exact normalized_approx n x φ₀ f hf

variable {σ : Type*} [Fintype σ]

/-- A complex point of an irreducible affine algebraic set is a Euclidean
limit of genuine points in any of its nonempty principal open loci. -/
theorem prime_open {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime] {f : MvPolynomial σ ℂ} (hf : f ∉ P)
    {z₀ : σ → ℂ} (hz : ∀ p ∈ P, MvPolynomial.eval z₀ p = 0) :
    ∃ z : ℕ → (σ → ℂ), (∀ k, (∀ p ∈ P, MvPolynomial.eval (z k) p = 0) ∧ MvPolynomial.eval (z k) f ≠ 0) ∧
      Tendsto z atTop (𝓝 z₀) := by
  let q := Ideal.Quotient.mkₐ ℂ P
  let x := q ∘ MvPolynomial.X
  let φ := Ideal.Quotient.liftₐ P (MvPolynomial.aeval z₀) (by simpa only [MvPolynomial.aeval_eq_eval] using hz)
  have hq : q f ≠ 0 := fun h => hf ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  obtain ⟨cc, hu, cv⟩ := character_approx x φ (q f) hq
  have hφ (i) : φ (x i) = z₀ i := by simp [φ, x,q]
  have he (k) (p) : MvPolynomial.eval (fun i => cc k (x i)) p = cc k (q p) := by
    simpa only [MvPolynomial.aeval_eq_eval,AlgHom.coe_comp,Function.comp_def,x] using
      (DFunLike.congr_fun (MvPolynomial.aeval_unique ((cc k).comp q)) p).symm
  use fun k i => cc k (x i)
  constructor
  · intro k; refine ⟨fun p hp => ?_,by rw [he]; exact hu k⟩
    rw [he,show q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  · simpa only [hφ] using cv

/-- Every point of the complex Zariski closure of an arbitrary *locally
closed* affine stratum is in its actual Euclidean closure. Express all the
finite inequations as one nonvanishing polynomial `f`. No horizontal-mod-p
transfer assumption is made in this lemma. -/
theorem stratum_approx (S : Set (MvPolynomial σ ℂ)) (f : MvPolynomial σ ℂ) (z₀ : σ → ℂ)
    (hz : ∀ p : MvPolynomial σ ℂ, (∀ z : σ → ℂ, (∀ s ∈ S, MvPolynomial.eval z s = 0) →
      MvPolynomial.eval z f ≠ 0 → MvPolynomial.eval z p = 0) → MvPolynomial.eval z₀ p = 0) :
    ∃ z : ℕ → (σ → ℂ), (∀ k, (∀ p ∈ S, MvPolynomial.eval (z k) p = 0) ∧ MvPolynomial.eval (z k) f ≠ 0) ∧
      Tendsto z atTop (𝓝 z₀) := by
  classical
  let U := {z : σ → ℂ | (∀ s ∈ S, MvPolynomial.eval z s = 0) ∧ MvPolynomial.eval z f ≠ 0}
  let I := MvPolynomial.vanishingIdeal ℂ U
  let T : Submonoid (MvPolynomial σ ℂ) := {
    carrier := {x | ∃ v : MvPolynomial σ ℂ, ∃ m : ℕ, MvPolynomial.eval z₀ v ≠ 0 ∧ x = v*f^m}
    mul_mem' := by
      rintro _ _ ⟨v,m,hv,rfl⟩ ⟨w,k,hw,rfl⟩; refine ⟨v*w,m+k,?_,?_⟩
      · simpa using mul_ne_zero hv hw
      · rw [pow_add]; ring
    one_mem' := ⟨1,0,by simp,by simp⟩ }
  have hd : Disjoint (I : Set (MvPolynomial σ ℂ)) (T : Set (MvPolynomial σ ℂ)) := by
    rw [Set.disjoint_left]
    rintro p hp ⟨v,m,hv,rfl⟩
    apply hv (hz v ?_)
    intro z hs hf
    have h := hp z (show z ∈ U from ⟨hs,hf⟩)
    change MvPolynomial.eval z (v*f^m) = 0 at h
    rw [map_mul,map_pow] at h; exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hf)
  obtain ⟨P,hP,hIP,hD⟩ := I.exists_le_prime_disjoint T hd
  have hft : f ∈ T := ⟨1,1,by simp,by simp⟩
  have hpz (p : MvPolynomial σ ℂ) (hp : p ∈ P) : MvPolynomial.eval z₀ p = 0 := by
    by_contra hn
    exact Set.disjoint_left.mp hD hp (show p ∈ T from ⟨p,0,hn,by simp⟩)
  obtain ⟨z,hz',cv⟩ := prime_open (P := P) (fun hf => Set.disjoint_left.mp hD hf hft) hpz
  exact ⟨z,fun k => ⟨fun p hp => (hz' k).1 p (hIP (fun w hw => hw.1 p hp)),(hz' k).2⟩,cv⟩


/-- Zariski closure and Euclidean closure agree for a basic locally closed
affine set (all inequalities combined into a single inequation). -/
theorem closure_stratum (S : Set (MvPolynomial σ ℂ)) (f : MvPolynomial σ ℂ) :
    let U := {z : σ → ℂ | (∀ s ∈ S, MvPolynomial.eval z s = 0) ∧ MvPolynomial.eval z f ≠ 0}
    closure U = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ U) := by
  dsimp only
  let U := {z : σ → ℂ | (∀ s ∈ S, MvPolynomial.eval z s = 0) ∧ MvPolynomial.eval z f ≠ 0}
  ext z₀; constructor
  · intro hz p hp
    have hs : IsClosed {z : σ → ℂ | MvPolynomial.eval z p = 0} := isClosed_eq p.continuous_eval continuous_const
    exact closure_minimal (t := {z : σ → ℂ | MvPolynomial.eval z p = 0}) (fun z hz => hp z hz) hs hz
  · intro hz
    have hc p (h : ∀ z : σ → ℂ, (∀ s ∈ S, MvPolynomial.eval z s = 0) →
        MvPolynomial.eval z f ≠ 0 → MvPolynomial.eval z p = 0) : MvPolynomial.eval z₀ p = 0 :=
      hz p (fun z hu => h z hu.1 hu.2)
    obtain ⟨z,hm,cv⟩ := stratum_approx S f z₀ hc
    exact mem_closure_of_tendsto cv (Eventually.of_forall hm)

/-- Valuation-ring convenience form. `ρ` is any complex algebra residue
character of an arbitrary domain, not necessarily of finite type. The lifted
sequence retains all polynomial identities on `x` and the designated nonzero
polynomial, simultaneously tending to `ρ ∘ x`. -/
theorem specialize {O : Type*} [CommRing O] [IsDomain O] [Algebra ℂ O]
    (ρ : O →ₐ[ℂ] ℂ) (x : σ → O) (f : MvPolynomial σ ℂ) (hf : MvPolynomial.aeval x f ≠ 0) :
    ∃ z : ℕ → (σ → ℂ), (∀ k, (∀ p : MvPolynomial σ ℂ, MvPolynomial.aeval x p = 0 →
       MvPolynomial.eval (z k) p = 0) ∧ MvPolynomial.eval (z k) f ≠ 0) ∧ Tendsto z atTop (𝓝 (ρ ∘ x)) := by
  let P := RingHom.ker (MvPolynomial.aeval (R := ℂ) x)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hp : f ∉ P := hf
  refine prime_open hp fun p h => ?_
  have he := MvPolynomial.comp_aeval_apply x ρ p
  rw [show MvPolynomial.aeval x p = 0 from h, map_zero, MvPolynomial.aeval_eq_eval] at he
  exact he.symm

end
end Erdos101.Zariski7

#print axioms Erdos101.Zariski7.character_approx
#print axioms Erdos101.Zariski7.closure_stratum
#print axioms Erdos101.Zariski7.specialize
