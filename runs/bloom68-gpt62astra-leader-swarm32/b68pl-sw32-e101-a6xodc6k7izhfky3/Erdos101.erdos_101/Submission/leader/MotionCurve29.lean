import FormalConjecturesUtil

/-! # Function-curve model preserving a finite-dimensional expression space

Integral Noether normalization, rational fibers chosen against all algebraic lifts,
a generically faithful polynomial arc, and scalar rank preservation. -/

namespace Erdos101.MotionCurve29
open Polynomial Finset Module
variable {k A B : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

abbrev Fiber (g : B →ₐ[k] A) (z : B →ₐ[k] k) := {f : A →ₐ[k] k // f.comp g = z}

/-- Integral, finite-type maps have only finitely many rational points in a fiber. -/
lemma finite_fiber [Algebra.FiniteType k A] (g : B →ₐ[k] A) (hg : g.IsIntegral) (z : B →ₐ[k] k) :
    Finite (Fiber g z) := by
  classical
  obtain ⟨n,ψ,hψ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k A›
  let t (i : Fin n) : A := ψ (MvPolynomial.X i)
  have hint (i : Fin n) : ∃ p : B[X], p.Monic ∧ p.eval₂ g.toRingHom (t i) = 0 := hg (t i)
  choose p hm hh using hint
  let V (i : Fin n) := ((p i).map z.toRingHom).roots.toFinset
  have inV (f : Fiber g z) (i : Fin n) : f.val (t i) ∈ V i := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots ((hm i).map z.toRingHom).ne_zero).mpr
    change (((p i).map z.toRingHom).eval (f.val (t i))) = 0
    rw [eval_map]
    have he : f.val.toRingHom.comp g.toRingHom = z.toRingHom := congrArg AlgHom.toRingHom f.property
    rw [←he]
    calc _ = f.val ((p i).eval₂ g.toRingHom (t i)) := ((p i).hom_eval₂ g.toRingHom f.val.toRingHom (t i)).symm
         _ = 0 := by rw [hh,map_zero]
  let F (f : Fiber g z) : ∀ i, ↥(V i) := fun i => ⟨_,inV f i⟩
  apply Finite.of_injective F
  intro f f' h
  have he : f.val.comp ψ = f'.val.comp ψ := MvPolynomial.algHom_ext fun i =>
    congrArg Subtype.val (congrFun h i)
  apply Subtype.ext
  ext a
  obtain ⟨p,rfl⟩ := hψ a
  exact DFunLike.congr_fun he _

section Projection
variable [IsDomain A] [Infinite k] {s : ℕ}
local notation "P₀" => MvPolynomial (Fin s) k

/-- Excluding one nonzero element in every fiber above a Zariski-open base locus. -/
lemma exists_separating_fiber (g : P₀ →ₐ[k] A) (hg : g.IsIntegral) (a : A) (ha : a ≠ 0) :
    ∃ z : P₀ →ₐ[k] k, ∀ f : Fiber g z, f.val a ≠ 0 := by
  classical
  let := g.toRingHom.toAlgebra
  have hx : IsIntegral P₀ a := hg a
  have hc := Ideal.comap_ne_bot_of_integral_mem ha (Ideal.mem_span_singleton_self a) hx
  obtain ⟨p,hp,hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  have hdiv : a ∣ g p := Ideal.mem_span_singleton.mp hp
  have hpoint : ∃ z : Fin s → k, MvPolynomial.eval z p ≠ 0 := by
    by_contra! hn
    exact hp0 (MvPolynomial.funext fun y => by simpa using hn y)
  obtain ⟨z,hz⟩ := hpoint
  refine ⟨MvPolynomial.aeval z,fun f he => hz ?_⟩
  obtain ⟨d,hd⟩ := hdiv
  have he' := DFunLike.congr_fun f.property p
  change f.val (g p) = MvPolynomial.aeval z p at he'
  rw [hd,map_mul,he,zero_mul] at he'
  simpa only [MvPolynomial.aeval_eq_eval] using he'.symm

end Projection

section Rank

/-- The common kernel, inside `V`, of all the chosen evaluations. -/
noncomputable def commonKer {ι : Type*} (V : Submodule k A) (f : ι → A →ₐ[k] k) :
    Submodule k V := ⨅ j, ( (f j).toLinearMap.comp V.subtype ).ker

lemma mem_commonKer {ι : Type*} {V : Submodule k A} {f : ι → A →ₐ[k] k} {x : V} :
    x ∈ commonKer V f ↔ ∀ j, f j x = 0 := by simp [commonKer]

variable [IsDomain A] [Infinite k] [Algebra.FiniteType k A] {s : ℕ}
local notation "P₀" => MvPolynomial (Fin s) k

/-- A fixed number of polynomial basepoints suffice to separate `V` under EVERY
    choice of lifts of the basepoints to the original affine variety. -/
theorem separating_fibers (g : P₀ →ₐ[k] A) (hg : g.IsIntegral) (V : Submodule k A)
    [FiniteDimensional k V] : ∃ z : Fin (finrank k V) → P₀ →ₐ[k] k,
      ∀ f : ∀ i, Fiber g (z i), ∀ x ∈ V, (∀ i, (f i).val x = 0) → x = 0 := by
  classical
  let r := finrank k V
  have aux (m : ℕ) : ∃ z : Fin m → P₀ →ₐ[k] k,
      ∀ f : ∀ i, Fiber g (z i), finrank k (commonKer V (fun i => (f i).val)) ≤ r-m := by
    induction m with
    | zero =>
      refine ⟨Fin.elim0,fun _ => ?_⟩
      apply (Submodule.finrank_le _)
    | succ m ih =>
      obtain ⟨z,hz⟩ := ih
      let F := ∀ i, Fiber g (z i)
      let (i : Fin m) : Finite (Fiber g (z i)) := finite_fiber g hg _
      let : Fintype F := Fintype.ofFinite _
      let K (h : F) := commonKer V (fun i => (h i).val)
      let bad := (univ : Finset F).filter fun h => K h ≠ ⊥
      have pick (h : ↥bad) : ∃ a ∈ K h.val, a ≠ 0 :=
        Submodule.exists_mem_ne_zero_of_ne_bot (mem_filter.mp h.property).2
      choose a ha ha0 using pick
      let e := ∏ h, ((a h : V) : A)
      have he : e ≠ 0 := prod_ne_zero_iff.mpr (fun h _ => fun hh => ha0 h (Subtype.ext hh))
      obtain ⟨z',hz'⟩ := exists_separating_fiber g hg e he
      refine ⟨Fin.snoc z z',?_⟩
      intro h
      let f : F := fun i => ⟨(h i.castSucc).val,by simpa using (h i.castSucc).property⟩
      let f' : Fiber g z' := ⟨(h (Fin.last m)).val,by simpa using (h (Fin.last m)).property⟩
      let W := commonKer V (fun i => (h i).val)
      have hle : W ≤ K f := fun x hx => mem_commonKer.mpr (fun i => mem_commonKer.mp hx i.castSucc)
      by_cases hf : K f = ⊥
      · have hW : W = ⊥ := bot_unique (hf ▸ hle)
        change finrank k W ≤ _
        rw [hW,finrank_bot]
        exact Nat.zero_le _
      · let b : ↥bad := ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
        have no : f'.val ((a b : V) : A) ≠ 0 := by
          have hn := hz' f'
          dsimp only [e] at hn
          rw [map_prod,prod_ne_zero_iff] at hn
          exact hn b (mem_univ _)
        have hlt : W < K f := lt_of_le_of_ne hle fun hn => by
          have hx : a b ∈ W := hn ▸ ha b
          exact no (mem_commonKer.mp hx (Fin.last m))
        have hd := Submodule.finrank_lt_finrank_of_lt hlt
        have hf := hz f
        change finrank k W ≤ _
        change finrank k (K f) ≤ _ at hf
        omega
  obtain ⟨z,hz⟩ := aux r
  refine ⟨z,fun h x hx hh => ?_⟩
  let K := commonKer V (fun i => (h i).val)
  have hd : finrank k K = 0 := Nat.eq_zero_of_le_zero (by simpa only [Nat.sub_self] using hz h)
  have hx' : (⟨x,hx⟩ : V) ∈ K := mem_commonKer.mpr hh
  have hz' : (⟨⟨x,hx⟩,hx'⟩ : K) = 0 := (Module.finrank_zero_iff.mp hd).elim _ _
  exact congrArg (fun v : K => ((v.val : V) : A)) hz'

end Rank
end Erdos101.MotionCurve29

namespace Erdos101.MotionCurve29
open Polynomial
variable {k R A : Type*} [Field k] [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]

/-- Integrality survives mapping all coefficients through a commuting square. -/
lemma integral_image {L T : Type*} [CommRing L] [CommRing T] [Algebra L T]
    (g : R →ₐ[k] A) (hg : g.IsIntegral) (p : R →+* L) (f : A →+* T)
    (hf : f.comp g.toRingHom = (algebraMap L T).comp p) (a : A) : IsIntegral L (f a) := by
  obtain ⟨P,hP,hr⟩ := hg a
  refine ⟨P.map p, hP.map p, ?_⟩
  change Polynomial.eval₂ (algebraMap L T) (f a) (P.map p) = 0
  rw [eval₂_map, ←hf, ← P.hom_eval₂ g.toRingHom f, hr, map_zero]

/-- Every lift into an extension of a closed field is already a rational point when
    its image on the base (over which the source is integral) is rational. -/
lemma rational_lift [IsAlgClosed k] {L : Type*} [Field L] [Algebra k L]
    (g : R →ₐ[k] A) (hg : g.IsIntegral) (z : R →ₐ[k] k) (η : A →ₐ[k] L)
    (he : η.comp g = (Algebra.ofId k L).comp z) :
    ∃ δ : A →ₐ[k] k, δ.comp g = z ∧ (Algebra.ofId k L).comp δ = η := by
  classical
  let H := integralClosure k L
  have hη (a : A) : η a ∈ H :=
    integral_image g hg z.toRingHom η.toRingHom (congrArg AlgHom.toRingHom he) a
  let D := η.codRestrict H hη
  let e : k ≃ₐ[k] H := AlgEquiv.ofBijective (Algebra.ofId k H)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let δ := e.symm.toAlgHom.comp D
  have hh (a : A) : algebraMap k L (δ a) = η a :=
    congrArg Subtype.val (e.apply_symm_apply (D a))
  refine ⟨δ,?_,AlgHom.ext hh⟩
  ext a
  apply (algebraMap k L).injective
  exact (hh (g a)).trans (DFunLike.congr_fun he a)

/-- An integral injection lifts every point over an algebraically closed field.
    The extension may be infinitely generated; only one maximal ideal is used. -/
theorem lift_point [IsAlgClosed k] (g : R →ₐ[k] A) (hi : Function.Injective g)
    (hg : g.IsIntegral) (z : R →ₐ[k] k) : ∃ f : A →ₐ[k] k, f.comp g = z := by
  classical
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨hg⟩
  let P := RingHom.ker z
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective z
    (fun a => ⟨algebraMap k R a, by simp⟩)
  obtain ⟨Q,hQ,hqp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) P (by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap R A)).mp hi]; exact bot_le)
  let := Ideal.Quotient.field Q
  let η := Ideal.Quotient.mkₐ k Q
  have hsq : η.comp g = (Algebra.ofId k (A ⧸ Q)).comp z := by
    ext r
    have hh : r - algebraMap k R (z r) ∈ P := by change z _ = 0; simp
    have hh' : g (r - algebraMap k R (z r)) ∈ Q := by rwa [←hqp] at hh
    have hz : η (g (r-algebraMap k R (z r))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hh'
    simpa [η,map_sub,sub_eq_zero] using hz
  obtain ⟨δ,hδ,-⟩ := rational_lift g hg z η hsq
  exact ⟨δ,hδ⟩

end Erdos101.MotionCurve29

namespace Erdos101.MotionCurve29
open Polynomial Finset
variable {k L : Type*} [Field k] [Field L] [Algebra k L] {s : ℕ}
local notation "P₀" => MvPolynomial (Fin s) k

/-- One extra generic endpoint ensures a faithful parameterization while interpolating
    any given finite sequence of rational points at distinct scalar times. -/
theorem polynomial_arc [Infinite L] (η : P₀ →ₐ[k] L) (hi : Function.Injective η) {m : ℕ}
    (z : Fin m → P₀ →ₐ[k] k) : ∃ π : P₀ →ₐ[k] L[X], Function.Injective π ∧
    ∀ i, ∃ t : L, ((Polynomial.aeval t).restrictScalars k).comp π = (Algebra.ofId k L).comp (z i) := by
  classical
  let t (j : Fin (m+1)) : L := Infinite.natEmbedding _ j.val
  have ht : Function.Injective t := (Infinite.natEmbedding _).injective.comp Fin.val_injective
  let h : Fin (m+1) → P₀ →ₐ[k] L := Fin.snoc (fun i => (Algebra.ofId k L).comp (z i)) η
  let q (b : Fin s) := (Lagrange.interpolate univ t) fun j => h j (MvPolynomial.X b)
  let π : P₀ →ₐ[k] L[X] := MvPolynomial.aeval q
  have he (j : Fin (m+1)) : (((Polynomial.aeval (t j)).restrictScalars k).comp π) = h j := by
    apply MvPolynomial.algHom_ext
    intro b
    change (Polynomial.aeval (t j)) (π (MvPolynomial.X b)) = _
    dsimp only [π]; rw [MvPolynomial.aeval_X]
    simpa only [Polynomial.aeval_def,Algebra.algebraMap_self,eval₂_id] using
      Lagrange.eval_interpolate_at_node (fun j => h j (MvPolynomial.X b)) ht.injOn (mem_univ j)
  refine ⟨π,?_,fun i => ⟨t i.castSucc,by simpa only [h,Fin.snoc_castSucc] using he i.castSucc⟩⟩
  have hh := he (Fin.last m)
  simp only [h,Fin.snoc_last] at hh
  rw [←hh] at hi
  exact Function.Injective.of_comp hi

/-- A faithful embedding on the base extends faithfully to any integral domain
    integral over that base in an algebraically closed target. -/
theorem faithful_lift {R A M : Type*} [CommRing R] [IsDomain R] [Algebra k R]
    [CommRing A] [IsDomain A] [Algebra k A] [Field M] [IsAlgClosed M] [Algebra k M]
    (g : R →ₐ[k] A) (hg : g.IsIntegral) (hi : Function.Injective g)
    (f : R →ₐ[k] M) (hf : Function.Injective f) :
    ∃ ψ : A →ₐ[k] M, Function.Injective ψ ∧ ψ.comp g = f := by
  classical
  let := g.toRingHom.toAlgebra
  let := f.toRingHom.toAlgebra
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  have : Algebra.IsIntegral R A := ⟨hg⟩
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => (g.commutes x).symm)
  have : IsScalarTower k R M := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => (f.commutes x).symm)
  let t : A →ₐ[R] M := IsAlgClosed.lift
  let ψ := t.restrictScalars k
  have he : ψ.comp g = f := AlgHom.ext fun r => t.commutes r
  refine ⟨ψ,?_,he⟩
  apply (RingHom.injective_iff_ker_eq_bot ψ).mpr
  by_contra hn
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨r,hr,hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.comap_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral (R := R) x))
  apply hr0
  apply hf
  rw [←DFunLike.congr_fun he r,map_zero]
  exact hr

end Erdos101.MotionCurve29

namespace Erdos101.MotionCurve29
open Polynomial Finset Module

abbrev CurveClosure (L : Type*) [Field L] := AlgebraicClosure (RatFunc L)
noncomputable abbrev CurveIntegral (L : Type*) [Field L] := integralClosure L[X] (CurveClosure L)
variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [CommRing A] [IsDomain A] [Algebra k A] {s : ℕ}
local notation "P₀" => MvPolynomial (Fin s) k

/-- A single curve mapping algebraically, faithfully, and with its coordinate
    functions regular over the affine `t`-line. Each prescribed base fiber has
    (at least) one specialization on this same model. -/
theorem integral_arc [IsAlgClosed k] [Infinite L] [IsAlgClosed L]
    (g : P₀ →ₐ[k] A) (hi : Function.Injective g) (hg : g.IsIntegral)
    (η : P₀ →ₐ[k] L) (hη : Function.Injective η) {m : ℕ} (z : Fin m → P₀ →ₐ[k] k) :
    ∃ ψ : A →ₐ[k] CurveIntegral L, Function.Injective ψ ∧ ∀ i,
      ∃ (ev : CurveIntegral L →ₐ[L] L) (δ : Fiber g (z i)),
        (ev.restrictScalars k).comp ψ = (Algebra.ofId k L).comp δ.val := by
  classical
  let M := CurveClosure L
  let D := CurveIntegral L
  let ρ := IsScalarTower.toAlgHom k L[X] M
  have hρ : Function.Injective ρ := ((algebraMap (RatFunc L) M).injective.comp
    (RatFunc.algebraMap_injective L) : Function.Injective ((algebraMap (RatFunc L) M) ∘
      (algebraMap L[X] (RatFunc L))))
  obtain ⟨π,hπ,hp⟩ := polynomial_arc η hη z
  obtain ⟨φ,hφ,he⟩ := faithful_lift g hg hi (ρ.comp π) (hρ.comp hπ)
  have hm (a : A) : φ a ∈ D := integral_image g hg π.toRingHom φ.toRingHom
    (congrArg AlgHom.toRingHom he) a
  let ψ : A →ₐ[k] D := φ.codRestrict (D.restrictScalars k) hm
  have heD : ψ.comp g = (IsScalarTower.toAlgHom k L[X] D).comp π := by
    apply AlgHom.ext; intro r
    exact Subtype.ext (DFunLike.congr_fun he r)
  let ρD := IsScalarTower.toAlgHom L L[X] D
  have hD : Function.Injective ρD := fun a b h => hρ (congrArg Subtype.val h)
  have hD' : ρD.IsIntegral := Algebra.IsIntegral.isIntegral
  refine ⟨ψ,fun a b h => hφ (congrArg Subtype.val h),?_⟩
  intro i
  obtain ⟨c,hc⟩ := hp i
  obtain ⟨ev,hev⟩ := lift_point ρD hD hD' (Polynomial.aeval c)
  let f : A →ₐ[k] L := (ev.restrictScalars k).comp ψ
  have hbase : f.comp g = (Algebra.ofId k L).comp (z i) := by
    apply AlgHom.ext; intro r
    change ev ((ψ.comp g) r) = _
    rw [heD]
    change (ev.comp ρD) (π r) = _
    rw [hev]
    exact DFunLike.congr_fun hc r
  obtain ⟨δ,hδ,heδ⟩ := rational_lift g hg (z i) f hbase
  exact ⟨ev,⟨δ,hδ⟩,heδ.symm⟩

omit [IsDomain A] in
/-- An injective family of scalar evaluations of a basis gives an invertible scalar
    matrix, so preserves the linear independence of its lifts over an extension field. -/
lemma independent_of_evaluations {n : ℕ} {D : Type*} [CommRing D] [Algebra L D]
    (v : Fin n → A) (hv : LinearIndependent k v) (u : Fin n → D)
    (ev : Fin n → D →ₐ[L] L) (δ : Fin n → A →ₐ[k] k)
    (he : ∀ i j, ev i (u j) = algebraMap k L (δ i (v j)))
    (hs : ∀ x ∈ Submodule.span k (Set.range v), (∀ i, δ i x = 0) → x = 0) :
    LinearIndependent L u := by
  classical
  let M : Matrix (Fin n) (Fin n) k := fun i j => δ i (v j)
  have hM : LinearIndependent k M.col := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro a ha
    apply hv
    apply hs
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · intro i
      have hh := congrFun ha i
      rw [map_sum]
      rw [Finset.sum_apply] at hh
      change ∑ j, a j * δ i (v j) = 0 at hh
      simpa using hh
  have hM' : LinearIndependent L ((algebraMap k L).mapMatrix M).col := by
    rw [Matrix.linearIndependent_cols_iff_isUnit] at hM ⊢
    exact hM.map _
  rw [Fintype.linearIndependent_iff] at hM' ⊢
  intro a ha
  apply hM'
  ext i
  have hh := congrArg (ev i) ha
  rw [Finset.sum_apply]
  change ∑ j, a j * algebraMap k L (δ i (v j)) = 0
  simpa [he] using hh

end Erdos101.MotionCurve29

namespace Erdos101.MotionCurve29
open Polynomial Finset Module

abbrev Constants (k : Type*) [Field k] (s : ℕ) :=
  AlgebraicClosure (FractionRing (MvPolynomial (Fin s) k))

variable {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
variable [Infinite k] [IsAlgClosed k] [Algebra.FiniteType k A]

set_option maxHeartbeats 1200000 in
/-- An affine finite-type domain over an algebraically closed field embeds in a
    single function field of one variable, preserving linear independence of any
    prescribed finite family after extension of scalars to the curve constants. -/
theorem embed_algebra {r : ℕ} (v : Fin r → A) (hv : LinearIndependent k v) :
    ∃ s : ℕ, ∃ M : IntermediateField (RatFunc (Constants k s)) (CurveClosure (Constants k s)),
      FiniteDimensional (RatFunc (Constants k s)) M ∧ ∃ ψ : A →ₐ[k] M,
        Function.Injective ψ ∧ LinearIndependent (Constants k s) (fun i => ψ (v i)) := by
  classical
  obtain ⟨s,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin s) k
  let L := Constants k s
  let B := RatFunc L
  let Ω := CurveClosure L
  let D := CurveIntegral L
  let η : P →ₐ[k] L := IsScalarTower.toAlgHom k P L
  have hη : Function.Injective η :=
    (algebraMap (FractionRing P) L).injective.comp (IsFractionRing.injective P (FractionRing P))
  let V := Submodule.span k (Set.range v)
  have hcard : finrank k V = r := by simpa only [Fintype.card_fin] using finrank_span_eq_card hv
  have : FiniteDimensional k V := Module.Finite.span_of_finite _ (Set.finite_range v)
  have hh := separating_fibers g hg V
  rw [hcard] at hh
  obtain ⟨z,hz⟩ := hh
  obtain ⟨ψ,hψ,he⟩ := integral_arc g hi hg η hη z
  choose ev δ hδ using he
  have hψv : LinearIndependent L (fun i => ψ (v i)) := independent_of_evaluations v hv _ ev
    (fun i => (δ i).val) (fun i j => DFunLike.congr_fun (hδ i) (v j)) (hz δ)
  let φ : A →ₐ[k] Ω := ((D.restrictScalars k).val).comp ψ
  have hinj : Function.Injective φ := Subtype.val_injective.comp hψ
  have hφv : LinearIndependent L (fun i => φ (v i)) :=
    hψv.map' ((D.restrictScalars L).val.toLinearMap)
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨n,e,hs⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k A›
  let y : Fin n → Ω := fun i => φ (e (MvPolynomial.X i))
  let M := IntermediateField.adjoin B (Set.range y)
  have hM : FiniteDimensional B M := IntermediateField.finiteDimensional_adjoin
    fun _ _ => Algebra.IsIntegral.isIntegral _
  let N := M.toSubalgebra.restrictScalars k
  have hmem (a : A) : φ a ∈ N := by
    obtain ⟨p,rfl⟩ := hs a
    refine MvPolynomial.induction_on (motive := fun q => φ (e q) ∈ N) p ?_ ?_ ?_
    · intro c
      have he : e (MvPolynomial.C c) = algebraMap k A c := e.commutes c
      rw [he,φ.commutes]
      exact N.algebraMap_mem c
    · intro p q hp hq
      rw [map_add,map_add]; exact N.add_mem hp hq
    · intro p i hp
      rw [map_mul,map_mul]
      have hy : y i ∈ M := IntermediateField.subset_adjoin B (Set.range y) (Set.mem_range_self i)
      exact N.mul_mem hp hy
  let Ψ := φ.codRestrict N hmem
  have hΨ : Function.Injective Ψ := fun a b he => hinj (congrArg (fun z : M => (z : Ω)) he)
  refine ⟨s,M,hM,Ψ,hΨ,?_⟩
  exact LinearIndependent.of_comp (M.toSubalgebra.restrictScalars L).val.toLinearMap hφv

/-- The result for a field of fractions of the finite-type seed algebra. -/
theorem embed_fraction_field {r : ℕ} (v : Fin r → A) (hv : LinearIndependent k v)
    (K : Type*) [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] :
    ∃ s : ℕ, ∃ M : IntermediateField (RatFunc (Constants k s)) (CurveClosure (Constants k s)),
      FiniteDimensional (RatFunc (Constants k s)) M ∧ ∃ ψ : K →ₐ[k] M,
      LinearIndependent (Constants k s) (fun i => ψ (algebraMap A K (v i))) := by
  obtain ⟨s,M,hm,φ,hi,hv'⟩ := embed_algebra v hv
  refine ⟨s,M,hm,IsFractionRing.liftAlgHom hi,?_⟩
  simpa using hv'

/-- The field-theoretic formulation, with an arbitrary finitely generated source
    field extension and no preselected affine algebra. -/
theorem embed_field {K : Type*} [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    {r : ℕ} (v : Fin r → K) (hv : LinearIndependent k v) :
    ∃ s : ℕ, ∃ M : IntermediateField (RatFunc (Constants k s)) (CurveClosure (Constants k s)),
      FiniteDimensional (RatFunc (Constants k s)) M ∧ ∃ ψ : K →ₐ[k] M,
      LinearIndependent (Constants k s) (fun i => ψ (v i)) := by
  classical
  obtain ⟨σ,hσ⟩ := (Algebra.essFiniteType_iff k K).mp ‹Algebra.EssFiniteType k K›
  let S := σ ∪ univ.image v
  let T := Algebra.adjoin k (↑S : Set K)
  have hsub : Algebra.adjoin k (↑σ : Set K) ≤ T := Algebra.adjoin_mono fun x hx => mem_union_left _ hx
  have hin (i : Fin r) : v i ∈ T := Algebra.subset_adjoin (show v i ∈ S from
    mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  let w (i : Fin r) : T := ⟨v i,hin i⟩
  have hw : LinearIndependent k w := LinearIndependent.of_comp T.val.toLinearMap hv
  have : Algebra.FiniteType k T := by
    constructor; rw [Subalgebra.fg_top]; exact ⟨S,rfl⟩
  have : IsFractionRing T K := IsFractionRing.of_field T K fun x => by
    obtain ⟨b,hb,hu,hxb⟩ := hσ x
    exact ⟨⟨_,hsub hxb⟩,⟨b,hsub hb⟩, (mul_div_cancel_right₀ x hu.ne_zero).symm⟩
  exact embed_fraction_field w hw K

end Erdos101.MotionCurve29

namespace Erdos101.MotionCurve29
open Finset Module

private lemma functional {k E ι : Type*} [Field k] [AddCommGroup E] [Module k E] (v : ι → E)
    (hv : LinearIndependent k v) (a : ι → k) : ∃ f : E →ₗ[k] k, ∀ i, f (v i) = a i := by
  classical
  let g := Finsupp.linearCombination k v
  have hker : g.ker = ⊥ := linearIndependent_iff_ker.mp hv
  refine ⟨(Finsupp.linearCombination k a).comp g.leftInverse,fun i => ?_⟩
  have he : g (Finsupp.single i 1) = v i := by simp [g]
  rw [LinearMap.comp_apply,←he,g.leftInverse_apply_of_inj hker]
  simp

/-- Testing one basis over the new constant field suffices to test
    simultaneously every finite family in the original span. -/
lemma preserve_space {k L K M : Type*} [Field k] [Field L] [Algebra k L] [Field K] [Algebra k K]
    [AddCommGroup M] [Module k M] [Module L M] [IsScalarTower k L M]
    (ψ : K →ₗ[k] M) (V : Submodule k K) [FiniteDimensional k V]
    (hψ : LinearIndependent L (fun j => ψ (((finBasis k V) j : V) : K)))
    {r : ℕ} (u : Fin r → K) (hu : ∀ i, u i ∈ V) (hli : LinearIndependent k u) :
    LinearIndependent L (fun i => ψ (u i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro cs hc b
  obtain ⟨f,hf⟩ := functional u hli (fun j => if j = b then 1 else 0)
  let B := finBasis k V
  obtain ⟨g,hg⟩ := functional _ hψ (fun j => algebraMap k L (f (B j)))
  have eqn (x : V) : g (ψ x.val) = algebraMap k L (f x.val) := by
    have hlin : (g.restrictScalars k).comp (ψ.comp V.subtype) =
                (Algebra.linearMap k L).comp (f.comp V.subtype) := by
      apply B.ext
      exact hg
    exact DFunLike.congr_fun hlin x
  have he (j : Fin r) : g (ψ (u j)) = if j = b then 1 else 0 := by
    rw [eqn (⟨_,hu j⟩ : V),hf]; split_ifs <;> simp
  have hsum := congrArg g hc
  simpa [he,Finset.sum_ite_irrel] using hsum

private theorem preserve_on_curve {k L K : Type*} [Field k] [Field L] [Algebra k L] [Field K] [Algebra k K]
    {M : IntermediateField (RatFunc L) (CurveClosure L)} (ψ : K →ₐ[k] M)
    (V : Submodule k K) [FiniteDimensional k V]
    (hψ : LinearIndependent L (fun j => ψ (((finBasis k V) j : V) : K)))
    {r : ℕ} (u : Fin r → K) (hu : ∀ i, u i ∈ V) (hli : LinearIndependent k u) :
    LinearIndependent L (fun i => ψ (u i)) := by
  have ht : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a =>
    Subtype.ext (IsScalarTower.algebraMap_apply k L (CurveClosure L) a))
  exact preserve_space (k := k) (L := L) (K := K) (M := ↥M) ψ.toLinearMap V hψ u hu hli

set_option maxHeartbeats 1200000 in
/-- **One-curve model preserving a finite-dimensional space**. For any finite-
    dimensional seed-expression space `V ⊆ K`, one embedding works for *all*
    linearly independent tuples in `V`. There is no bound on the number of tests.
    `Constants k s` is an algebraically closed extension of `k` and the curve field
    `M` is a finite extension of the rational function field over those constants. -/
theorem embed_space {k K : Type*} [Field k] [Infinite k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] (V : Submodule k K) [FiniteDimensional k V] :
    ∃ s : ℕ, ∃ M : IntermediateField (RatFunc (Constants k s)) (CurveClosure (Constants k s)),
      FiniteDimensional (RatFunc (Constants k s)) M ∧ ∃ ψ : K →ₐ[k] M,
        ∀ (r : ℕ) (u : Fin r → K), (∀ i, u i ∈ V) → LinearIndependent k u →
          LinearIndependent (Constants k s) (fun i => ψ (u i)) := by
  let B := finBasis k V
  have hv : LinearIndependent k (fun i => (B i).val) := B.linearIndependent.map' V.subtype V.ker_subtype
  obtain ⟨s,M,hd,ψ,hψ⟩ := embed_field (fun i => (B i).val) hv
  refine ⟨s,M,hd,ψ,?_⟩
  intro r u hu hli
  exact preserve_on_curve ψ V hψ u hu hli

end Erdos101.MotionCurve29

#print axioms Erdos101.MotionCurve29.embed_space
