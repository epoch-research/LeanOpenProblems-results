import Submission.BaseSupport
import Submission.FiberRank31

/-! # Cylinders over affine polynomial ideals

Left-tagged coordinates are visible; right-tagged ones are free hidden coordinates.
-/

namespace Erdos1083.Cylinder

open MvPolynomial Function
variable {σ τ K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Reorder a polynomial in `(x,y)` as a polynomial in `y` over `K[x]`. -/
noncomputable def unfoldVars (σ τ K : Type*) [CommRing K] : MvPolynomial (σ ⊕ τ) K ≃ₐ[K]
    MvPolynomial τ (MvPolynomial σ K) :=
  (renameEquiv K (Equiv.sumComm σ τ)).trans (sumAlgEquiv K τ σ)

@[simp] lemma unfoldVars_Xl (i : σ) : unfoldVars σ τ K (X (.inl i)) = C (X i) := by
  simp [unfoldVars, renameEquiv_apply]

@[simp] lemma unfoldVars_Xr (i : τ) : unfoldVars σ τ K (X (.inr i)) = X i := by
  simp [unfoldVars, renameEquiv_apply]

@[simp] lemma unfoldVars_C (c : K) : unfoldVars σ τ K (C c) = C (C c) := by
  simp [unfoldVars, renameEquiv_apply]

lemma unfoldVars_rename (p : MvPolynomial σ K) :
    unfoldVars σ τ K (rename Sum.inl p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp [hf]

/-- Free polynomial extension in variables `τ` of a visible polynomial map. -/
noncomputable def extend (τ : Type*) (φ : MvPolynomial σ K →ₐ[K] A) :
    MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial τ A :=
  (MvPolynomial.mapAlgHom φ).comp (unfoldVars σ τ K).toAlgHom

noncomputable def cylinder (τ : Type*) (I : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial (σ ⊕ τ) K) := I.map (rename Sum.inl).toRingHom

@[simp] lemma extend_rename (φ : MvPolynomial σ K →ₐ[K] A) (p : MvPolynomial σ K) :
    extend τ φ (rename Sum.inl p) = C (φ p) := by simp [extend,unfoldVars_rename]

lemma ker_extend (φ : MvPolynomial σ K →ₐ[K] A) :
    RingHom.ker (extend τ φ) = cylinder τ (RingHom.ker φ) := by
  let e := unfoldVars σ τ K
  have hcomp : e.symm.toRingHom.comp (C : MvPolynomial σ K →+* MvPolynomial τ (MvPolynomial σ K)) =
      (rename (Sum.inl : σ → σ ⊕ τ)).toRingHom := by
    apply RingHom.ext; intro p
    apply e.injective
    change e (e.symm (C p)) = e (rename Sum.inl p)
    rw [e.apply_symm_apply, unfoldVars_rename]
  change RingHom.ker ((MvPolynomial.mapAlgHom (σ := τ) φ).toRingHom.comp e.toRingHom) = _
  rw [← RingHom.comap_ker]
  have hh := MvPolynomial.ker_mapAlgHom (σ := τ) φ
  change RingHom.ker (MvPolynomial.mapAlgHom (σ := τ) φ).toRingHom = _ at hh
  rw [hh]
  calc
    _ = ((RingHom.ker φ).map (C : _ →+* MvPolynomial τ (MvPolynomial σ K))).map e.symm.toRingHom :=
      Ideal.comap_symm e.symm.toRingEquiv
    _ = _ := by rw [Ideal.map_map,hcomp]; rfl

lemma ker_extend_mk (I : Ideal (MvPolynomial σ K)) :
    RingHom.ker (extend τ (Ideal.Quotient.mkₐ K I)) = cylinder τ I := by
  rw [ker_extend]
  change cylinder τ (RingHom.ker (Ideal.Quotient.mk I)) = _
  rw [Ideal.mk_ker]

/-- Quotient presentation as a polynomial ring over the coordinate quotient. -/
noncomputable def quotientEquiv (I : Ideal (MvPolynomial σ K)) :
    (MvPolynomial (σ ⊕ τ) K ⧸ cylinder τ I) ≃ₐ[K] MvPolynomial τ (MvPolynomial σ K ⧸ I) :=
  (Ideal.quotientEquivAlgOfEq K (ker_extend_mk I).symm).trans <|
    Ideal.quotientKerAlgEquivOfSurjective (f := extend τ (Ideal.Quotient.mkₐ K I))
      ((MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).comp
        (unfoldVars σ τ K).surjective)

lemma prime_cylinder (I : Ideal (MvPolynomial σ K)) [I.IsPrime] : (cylinder τ I).IsPrime := by
  rw [← ker_extend_mk]; exact RingHom.ker_isPrime _

@[simp] lemma comap_cylinder (I : Ideal (MvPolynomial σ K)) :
    (cylinder τ I).comap (rename (Sum.inl : σ → σ ⊕ τ)).toRingHom = I := by
  ext p
  rw [← ker_extend_mk]
  change extend τ (Ideal.Quotient.mkₐ K I) (rename Sum.inl p) = 0 ↔ p ∈ I
  rw [extend_rename, C_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Extension by free variables induces a bijection on the minimal primes of any ideal. -/
lemma mem_minimalPrimes_iff (I : Ideal (MvPolynomial σ K)) (Q : Ideal (MvPolynomial (σ ⊕ τ) K)) :
    Q ∈ (cylinder τ I).minimalPrimes ↔ ∃ P ∈ I.minimalPrimes, cylinder τ P = Q := by
  let inc := (rename (R := K) (Sum.inl : σ → σ ⊕ τ)).toRingHom
  constructor
  · intro hQ
    have := hQ.isPrime
    have hh : I ≤ Q.comap inc := Ideal.map_le_iff_le_comap.mp hQ.le
    obtain ⟨P,hP,hPQ⟩ := Ideal.exists_minimalPrimes_le hh
    let := hP.isPrime
    have he : cylinder τ P ≤ Q := Ideal.map_le_iff_le_comap.mpr hPQ
    exact ⟨P,hP,le_antisymm he (hQ.2 ⟨prime_cylinder P,Ideal.map_mono hP.le⟩ he)⟩
  · rintro ⟨P,hP,rfl⟩
    let := hP.isPrime
    refine ⟨⟨prime_cylinder P, Ideal.map_mono hP.le⟩, ?_⟩
    intro Q ⟨hQ,hIQ⟩ hQP
    apply Ideal.map_le_iff_le_comap.mpr
    apply hP.2 ⟨Q.comap_isPrime inc,Ideal.map_le_iff_le_comap.mp hIQ⟩
    have := Ideal.comap_mono (f := inc) hQP
    exact this.trans_eq (comap_cylinder P)

/-- The affine transcendence dimension grows by exactly the number of free variables. -/
lemma dim_cylinder [Finite σ] [Fintype τ] (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    (Algebra.trdeg K (MvPolynomial (σ ⊕ τ) K ⧸ cylinder τ I)).toNat =
      (Algebra.trdeg K (MvPolynomial σ K ⧸ I)).toNat + Fintype.card τ := by
  let S := MvPolynomial σ K ⧸ I
  have he := congr_arg Cardinal.toNat (@AlgEquiv.lift_trdeg_eq K
    (MvPolynomial (σ ⊕ τ) K ⧸ cylinder τ I) (MvPolynomial τ S) _ _ _ _ _ (quotientEquiv I))
  simp only [Cardinal.toNat_lift] at he
  have ht := lift_trdeg_add_eq K S (MvPolynomial τ S)
  rw [MvPolynomial.trdeg_of_isDomain] at ht
  have hf : Algebra.trdeg K S < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have h := congr_arg Cardinal.toNat ht
  rw [Cardinal.toNat_add (Cardinal.lift_lt_aleph0.mpr hf)
      (Cardinal.lift_lt_aleph0.mpr (Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite τ)))] at h
  exact he.trans (by simpa [S] using h.symm)


/-- The sum of exponents of a monomial. -/
def wt {ι : Type*} (m : ι →₀ ℕ) := m.sum fun _ a ↦ a

lemma wt_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) : wt (a.sumElim b) = wt a + wt b :=
  Finsupp.sum_sumElim ..

/-- Exponents of the hidden monomials in the simplex of degree at most `D`. -/
abbrev Exp (ι : Type*) (D : ℕ) := {m : ι →₀ ℕ // wt m ≤ D}

noncomputable instance expFintype {ι : Type*} [Fintype ι] (D : ℕ) : Fintype (Exp ι D) := by
  classical
  have he (m : Exp ι D) (j : ι) : m.val j ≤ D := by
    apply le_trans _ m.2
    rw [wt,Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  let f : Exp ι D → (ι → Fin (D+1)) := fun m j ↦ ⟨m.val j, Nat.lt_succ_of_le (he m j)⟩
  exact Fintype.ofInjective f fun a b hab ↦ Subtype.ext (Finsupp.ext (fun j ↦ congr_arg Fin.val (congr_fun hab j)))

lemma extend_rename_inr (φ : MvPolynomial σ K →ₐ[K] A) (p : MvPolynomial τ K) :
    extend τ φ (rename Sum.inr p) = MvPolynomial.map (algebraMap K A) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [extend]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp [extend] at hf ⊢; rw [hf]

private lemma extend_product (φ : MvPolynomial σ K →ₐ[K] A) (p : MvPolynomial σ K)
    (b : τ →₀ ℕ) : extend τ φ (rename Sum.inl p * rename Sum.inr (monomial b 1)) =
      monomial b (φ p) := by
  rw [map_mul,extend_rename,extend_rename_inr,map_monomial,map_one,C_mul_monomial,mul_one]

lemma extend_monomial (φ : MvPolynomial σ K →ₐ[K] A) (a : σ →₀ ℕ) (b : τ →₀ ℕ) (c : K) :
    extend τ φ (monomial (a.sumElim b) c) = monomial b (φ (monomial a c)) := by
  simpa only [rename_monomial,monomial_mul,mul_one,← Finsupp.sumElim_eq_add]
    using extend_product φ (monomial a c) b

open Erdos1083.Hilbert Finset

private noncomputable def assemble [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) :
    ((e : Exp τ D) → filteredImage φ (D - wt e.1)) →ₗ[K] MvPolynomial τ A where
  toFun g := ∑ e, monomial e.val (g e).val
  map_add' g h := by simp [Finset.sum_add_distrib]
  map_smul' c g := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro e _
    change monomial e.val (c • (g e).val) = c • monomial e.val (g e).val
    rw [MvPolynomial.smul_monomial]

private lemma coeff_assemble [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ)
    (g : (e : Exp τ D) → filteredImage φ (D - wt e.1)) (e : Exp τ D) :
    coeff e.val (assemble φ D g) = (g e).val := by
  classical
  unfold assemble
  simp only [LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
  simp

private lemma assemble_injective [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) :
    Injective (assemble (τ := τ) φ D) := by
  intro x y h
  funext e
  exact Subtype.ext (by simpa [coeff_assemble] using congr_arg (coeff e.val) h)

/-- The filtered piece consists of independent coefficient slices, with degree dropping
by the weight of the hidden exponent. -/
lemma hilbert_cylinder [Fintype σ] [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) :
    imageHilbert (extend τ φ) D = ∑ e : Exp τ D, imageHilbert φ (D - wt e.val) := by
  classical
  have hrow (g : (e : Exp τ D) → filteredImage φ (D - wt e.val)) :
      assemble φ D g ∈ filteredImage (extend τ φ) D := by
    refine Submodule.sum_mem _ (fun e _ ↦ ?_)
    obtain ⟨p,hp,hp'⟩ := (g e).property
    refine ⟨rename Sum.inl p * rename Sum.inr (monomial e.val 1), ?_, ?_⟩
    · apply (mem_restrictTotalDegree _ _ _).mpr
      have hpd := (mem_restrictTotalDegree _ _ _).mp hp
      apply (totalDegree_mul _ _).trans
      have hleft := (totalDegree_rename_le (Sum.inl : σ → σ ⊕ τ) p).trans hpd
      have hright := (totalDegree_rename_le (Sum.inr : τ → σ ⊕ τ) (monomial e.val (1 : K))).trans
        (totalDegree_monomial_le e.val 1)
      have hsum := add_le_add hleft hright
      exact hsum.trans_eq (Nat.sub_add_cancel e.property)
    · exact (extend_product φ p e.val).trans (congr_arg _ hp')
  have hrange : (assemble (τ := τ) φ D).range = filteredImage (extend τ φ) D := by
    refine le_antisymm (by rintro q ⟨g,rfl⟩; exact hrow g) ?_
    rintro _ ⟨p,hp,rfl⟩
    have hD := (mem_restrictTotalDegree _ _ _).mp hp
    change extend τ φ p ∈ _
    rw [as_sum p,map_sum]
    apply Submodule.sum_mem
    intro m hm
    let a := Finsupp.comapDomain Sum.inl m Sum.inl_injective.injOn
    let b := Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn
    have hab : a.sumElim b = m := Finsupp.comapDomain_sumElim_comapDomain m
    have htot : wt a + wt b ≤ D := by rw [← wt_sumElim, hab]; exact (le_totalDegree hm).trans hD
    let e : Exp τ D := ⟨b,by omega⟩
    let q : MvPolynomial σ K := monomial a (coeff m p)
    let c : filteredImage φ (D - wt e.val) := ⟨φ q, q, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_monomial_le a _).trans (by change wt a ≤ D - wt b; omega)), rfl⟩
    refine ⟨Pi.single e c, ?_⟩
    rw [← hab,extend_monomial]
    change (∑ e' : Exp τ D, monomial e'.val ((Pi.single (M := fun j : Exp τ D ↦ filteredImage φ (D-wt j.val)) e c e').val)) = _
    rw [Finset.sum_eq_single e]
    · rw [Pi.single_eq_same,hab]
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · simp
  rw [imageHilbert,← hrange,LinearMap.finrank_range_of_inj (assemble_injective φ D),Module.finrank_pi_fintype]
  rfl

lemma hilbert_injective [Fintype σ] (φ : MvPolynomial σ K →ₐ[K] A) (hφ : Injective φ) (D : ℕ) :
    imageHilbert φ D = (D+Fintype.card σ).choose (Fintype.card σ) := by
  rw [imageHilbert,filteredImage, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  · rw [Erdos1083.FiberRank.finrank_restrictTotalDegree, Nat.add_comm D (Fintype.card σ),
      ← Nat.choose_symm_add]
  · intro x y h; exact Subtype.ext (hφ h)

/-- Convolution of base monomial counts with the hidden exponents gives the full simplex.
Here we apply the coefficient decomposition itself to the unrestricted visible algebra. -/
lemma simplex_convolution (τ : Type*) [Fintype τ] (D j : ℕ) :
    (∑ e : Exp τ D, (D - wt e.val + j).choose j) =
      (D + (j + Fintype.card τ)).choose (j + Fintype.card τ) := by
  let idP := AlgHom.id ℚ (MvPolynomial (Fin j) ℚ)
  have he : Injective (extend τ idP) :=
    (MvPolynomial.map_injective idP.toRingHom Function.injective_id).comp (unfoldVars _ _ _).injective
  have h := hilbert_cylinder (τ := τ) idP D
  simpa [hilbert_injective _ he, hilbert_injective idP Function.injective_id] using h.symm

lemma upper_cylinder [Fintype σ] [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (e j : ℕ)
    (h : ∀ D, imageHilbert φ D ≤ e * (D+j).choose j) (D : ℕ) :
    imageHilbert (extend τ φ) D ≤ e * (D + (j + Fintype.card τ)).choose (j + Fintype.card τ) := by
  rw [hilbert_cylinder,← simplex_convolution,Finset.mul_sum]
  exact sum_le_sum (fun i _ ↦ h (D - wt i.val))

lemma lower_cylinder [Fintype σ] [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (e j t : ℕ)
    (h : ∀ D, e * (D+j).choose j ≤ imageHilbert φ (D+t)) (D : ℕ) :
    e * (D + (j + Fintype.card τ)).choose (j + Fintype.card τ) ≤ imageHilbert (extend τ φ) (D+t) := by
  classical
  rw [hilbert_cylinder,← simplex_convolution,Finset.mul_sum]
  let incl : Exp τ D → Exp τ (D+t) := fun m ↦ ⟨m.val,by have := m.property; omega⟩
  have hi : Injective incl := fun x y h ↦ Subtype.ext (congr_arg (fun z : Exp τ (D+t) ↦ z.val) h)
  let H (q : Exp τ (D+t)) := imageHilbert φ (D+t-wt q.val)
  calc
    _ ≤ ∑ m : Exp τ D, H (incl m) := by
      apply Finset.sum_le_sum
      intro m _
      have hm := m.property
      have hh : D+t-wt m.val = D-wt m.val+t := by omega
      simpa [H,incl,hh] using h (D - wt m.val)
    _ = ∑ m ∈ univ.image incl, H m := (sum_image hi.injOn).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg (f := H) (fun _ ↦ Nat.zero_le _)

/-- Evaluation through the polynomial cylinder presentation agrees with taking the quotient
by the actual extended ideal, in every filtered degree. -/
lemma hilbert_quotient [Fintype σ] [Fintype τ] (I : Ideal (MvPolynomial σ K)) (D : ℕ) :
    imageHilbert (Ideal.Quotient.mkₐ K (cylinder τ I)) D =
    imageHilbert (extend τ (Ideal.Quotient.mkₐ K I)) D := by
  have hh (p : MvPolynomial (σ ⊕ τ) K) : Ideal.Quotient.mkₐ K (cylinder τ I) p = 0 ↔
      extend τ (Ideal.Quotient.mkₐ K I) p = 0 := by
    change Ideal.Quotient.mk (cylinder τ I) p = 0 ↔ p ∈ RingHom.ker (extend τ (Ideal.Quotient.mkₐ K I))
    rw [Ideal.Quotient.eq_zero_iff_mem,ker_extend_mk]
  exact le_antisymm (BaseSupport.imageHilbert_le_of_ker_le _ _ _ (fun p _ ↦ (hh p).mpr))
    (BaseSupport.imageHilbert_le_of_ker_le _ _ _ (fun p _ ↦ (hh p).mp))


/-- An endomorphism fixing all visible coordinates fixes every extended ideal on the nose.
In particular the Kummer cover of a cylinder is still the very same cylinder. -/
lemma map_fixed (I : Ideal (MvPolynomial σ K)) (g : MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial (σ ⊕ τ) K)
    (hg : ∀ i : σ, g (X (.inl i)) = X (.inl i)) : (cylinder τ I).map g.toRingHom = cylinder τ I := by
  have hh : g.comp (rename Sum.inl) = rename Sum.inl := by
    apply MvPolynomial.algHom_ext
    intro i; simpa using hg i
  exact (Ideal.map_mapₐ _ g).trans (congr_arg (fun h : MvPolynomial σ K →ₐ[K] MvPolynomial (σ ⊕ τ) K ↦
    I.map h.toRingHom) hh)

/-- Every component containing a lifted eligible sample is no bigger than the sample's
lifted owner. This transports exactly the side-condition used in branchwise descent. -/
lemma lifted_owns (I P : Ideal (MvPolynomial σ K)) (Q : Ideal (MvPolynomial (σ ⊕ τ) K))
    [Finite σ] [Fintype τ] (hP : P ∈ I.minimalPrimes)
    (h0 : P ≤ Q.comap (rename Sum.inl).toRingHom)
    (hown : ∀ J ∈ I.minimalPrimes, J ≤ Q.comap (rename Sum.inl).toRingHom →
      (Algebra.trdeg K (MvPolynomial σ K ⧸ J)).toNat ≤ (Algebra.trdeg K (MvPolynomial σ K ⧸ P)).toNat) :
    cylinder τ P ≤ Q ∧ ∀ L ∈ (cylinder τ I).minimalPrimes, L ≤ Q →
      (Algebra.trdeg K (MvPolynomial (σ ⊕ τ) K ⧸ L)).toNat ≤
      (Algebra.trdeg K (MvPolynomial (σ ⊕ τ) K ⧸ cylinder τ P)).toNat := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr h0,fun L hL hLQ ↦ ?_⟩
  obtain ⟨J,hJ,rfl⟩ := (mem_minimalPrimes_iff _ _).mp hL
  let := hP.isPrime
  let := hJ.isPrime
  rw [dim_cylinder,dim_cylinder]
  exact Nat.add_le_add_right (hown _ hJ (Ideal.map_le_iff_le_comap.mp hLQ)) _

/-- Exact transfer of both defining inequalities of the intrinsic affine-degree witness.
All shifts are unchanged. The Hilbert function is literally the bounded-degree image of
the quotient map, as used by the affine-degree API. -/
lemma transfer_bounds [Fintype σ] [Fintype τ] (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (e t : ℕ)
    (j : ℕ := (Algebra.trdeg K (MvPolynomial σ K ⧸ I)).toNat)
    (hu : ∀ D, imageHilbert (Ideal.Quotient.mkₐ K I) D ≤ e * (D+j).choose j)
    (hl : ∀ D, e * (D+j).choose j ≤ imageHilbert (Ideal.Quotient.mkₐ K I) (D+t)) :
    (∀ D, imageHilbert (Ideal.Quotient.mkₐ K (cylinder τ I)) D ≤
      e * (D+(j+Fintype.card τ)).choose (j+Fintype.card τ)) ∧
    (∀ D, e * (D+(j+Fintype.card τ)).choose (j+Fintype.card τ) ≤
      imageHilbert (Ideal.Quotient.mkₐ K (cylinder τ I)) (D+t)) := by
  simp only [hilbert_quotient]
  exact ⟨upper_cylinder _ _ _ hu, lower_cylinder _ _ _ _ hl⟩

end Erdos1083.Cylinder
