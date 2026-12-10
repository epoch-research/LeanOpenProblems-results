import Mathlib

/-! # A canonical countable real model for a measurable family of ordered number fields. -/
namespace Erdos101.OrderModel30
noncomputable section
open Set MeasureTheory

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- A linearly ordered algebraic extension of the rationals is Archimedean: the
    natural valuation ring contains the rationals, and is integrally closed. -/
theorem archimedean_of_algebraic [Algebra.IsAlgebraic ℚ K] : Archimedean K := by
  let v := (ArchimedeanClass.addValuation K).toValuation
  let f := (Rat.castHom K).codRestrict v.integer (fun q => ArchimedeanClass.mk_ratCast_nonneg (R := K) q)
  let : Algebra ℚ v.integer := f.toAlgebra
  let : IsScalarTower ℚ v.integer K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine archimedean_iff_nat_le.2 fun x => ArchimedeanClass.exists_nat_ge_of_mk_nonneg ?_
  exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp
    (IsIntegral.tower_top (A := v.integer) ((show IsAlgebraic ℚ x from Algebra.IsAlgebraic.isAlgebraic x).isIntegral))

variable (K) [NumberField K]

/-- The unique ordered embedding in `ℝ`; crucially this requires no stationary
    choice of a primitive element or of one of the embeddings of an abstract field. -/
def realHom : K →+*o ℝ :=
  letI := archimedean_of_algebraic (K := K)
  Classical.choice (Real.nonemptyOrderRingHom K)

def realAlgHom : K →ₐ[ℚ] ℝ := (realHom K).toRingHom.toRatAlgHom

@[simp] theorem realAlgHom_apply (x : K) : realAlgHom K x = realHom K x := rfl

theorem realHom_strict : StrictMono (realHom K) :=
  (OrderHomClass.mono (realHom K)).strictMono_of_injective (realHom K).toRingHom.injective

theorem realHom_transport [NumberField L] (f : K →+*o L) (x : K) :
    realHom L (f x) = realHom K x :=
  DFunLike.congr_fun (Subsingleton.elim ((realHom L).comp f) (realHom K)) x

/-- Models are actual embedded subfields, not isomorphism classes. -/
abbrev Model := {A : IntermediateField ℚ ℝ // FiniteDimensional ℚ A}

/-- The (countable-valued) concrete number field selected by the order. -/
def model : Model := ⟨(realAlgHom K).fieldRange, (realAlgHom K).equivFieldRange.toLinearEquiv.finiteDimensional⟩

def canon : K ≃ₐ[ℚ] (model K).1 := (realAlgHom K).equivFieldRange

theorem canon_coe (x : K) : ((canon K x : (model K).1) : ℝ) = realHom K x := rfl

theorem model_transport [NumberField L] (f : K ≃+*o L) : model K = model L := by
  apply Subtype.ext
  ext y
  change (∃ x : K, realHom K x = y) ↔ (∃ z : L, realHom L z = y)
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨f x,realHom_transport K f.toOrderRingHom x⟩
  · rintro ⟨z,rfl⟩; exact ⟨f.symm z,realHom_transport L f.symm.toOrderRingHom z⟩

abbrev RealAlg := {x : ℝ // IsAlgebraic ℚ x}
instance countRealAlg : Countable RealAlg := Algebraic.countable ℚ ℝ

/-- A countability proof by primitive elements, requiring no coding of ideals. -/
instance countModel : Countable Model := by
  let f : RealAlg → Model := fun x => ⟨IntermediateField.adjoin ℚ {x.1},
    IntermediateField.adjoin.finiteDimensional x.2.isIntegral⟩
  apply Function.Surjective.countable (f := f)
  rintro ⟨A,hA⟩
  let : FiniteDimensional ℚ A := hA
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ A
  refine ⟨⟨(a:ℝ), IsAlgebraic.algHom A.val (IsAlgebraic.of_finite ℚ a)⟩,Subtype.ext ?_⟩
  change IntermediateField.adjoin ℚ {(a:ℝ)} = A
  rw [← IntermediateField.lift_adjoin_simple ℚ A a]
  erw [ha]
  apply IntermediateField.lift_top

instance fieldCount (A : Model) : Countable A.1 := by
  let := A.2
  let g : A.1 → RealAlg := fun a => ⟨a, IsAlgebraic.algHom A.val.val (IsAlgebraic.of_finite ℚ a)⟩
  exact (show Function.Injective g from fun a b h => Subtype.ext (congrArg (fun t : RealAlg => t.val) h)).countable

variable {Ω : Type*} [MeasurableSpace Ω] (F : Ω → Type*) [∀ ω, Field (F ω)] [∀ ω, LinearOrder (F ω)]
  [∀ ω, IsStrictOrderedRing (F ω)] [∀ ω, NumberField (F ω)]

/-- One test for each rational cut suffices to evaluate a varying field section in `ℝ`. -/
theorem measurable_real (x : ∀ ω, F ω) (hx : ∀ q : ℚ, MeasurableSet {ω | (q : F ω) < x ω}) :
    Measurable fun ω => realHom (F ω) (x ω) := by
  apply measurable_of_Ioi
  intro a
  have eqs : (fun ω => realHom (F ω) (x ω)) ⁻¹' Ioi a =
      ⋃ q : {q : ℚ // a < (q:ℝ)}, {ω | ((q.1:ℚ) : F ω) < x ω} := by
    ext ω
    simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_ofPred_eq]
    constructor
    · intro ha
      obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn ha
      exact ⟨⟨q,h₁⟩,(realHom_strict (F ω)).lt_iff_lt.mp (by simpa only [map_ratCast] using h₂)⟩
    · rintro ⟨q,hq⟩
      exact q.2.trans (by simpa only [map_ratCast] using realHom_strict (F ω) hq)
  rw [eqs]
  exact MeasurableSet.iUnion (fun q => hx q.1)

def fiber (A : Model) : Set Ω := {ω | model (F ω) = A}

variable {J : Type*} [Countable J]

/-- For an exhaustive list of measurable sections (e.g. enumerated by fractions
    in closed-walk gains), the event of having a prescribed concrete field is measurable. -/
theorem measurable_fiber (e : J → ∀ ω, F ω) (hfull : ∀ ω, Function.Surjective fun j => e j ω)
    (hcut : ∀ j (q : ℚ), MeasurableSet {ω | (q : F ω) < e j ω}) (A : Model) :
    MeasurableSet (fiber F A) := by
  let f : J → Ω → ℝ := fun j ω => realHom (F ω) (e j ω)
  have mf (j) : Measurable (f j) := measurable_real F _ (hcut j)
  have he (ω : Ω) : ((model (F ω)).1 : Set ℝ) = Set.range (fun j => f j ω) := by
    ext a
    change (∃ x : F ω, realHom (F ω) x = a) ↔ ∃ j, f j ω = a
    exact ⟨fun ⟨x,hx⟩ => by obtain ⟨j,rfl⟩ := hfull ω x; exact ⟨j,hx⟩,
      fun ⟨j,hj⟩ => ⟨_,hj⟩⟩
  have hs : fiber F A = (⋂ j, {ω | f j ω ∈ A.1}) ∩ (⋂ a : A.1, ⋃ j, {ω | f j ω = (a:ℝ)}) := by
    ext ω
    simp only [fiber,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion]
    constructor
    · intro h
      have he' := he ω
      rw [h] at he'
      constructor
      · intro j; change f j ω ∈ (A.1 : Set ℝ); rw [he']; exact mem_range_self j
      · intro a; change (a : ℝ) ∈ Set.range (fun j => f j ω); rw [← he']; exact a.2
    · rintro ⟨left,right⟩
      apply Subtype.ext
      apply SetLike.coe_injective
      rw [he]
      exact Set.Subset.antisymm (range_subset_iff.mpr left) (fun a ha => right ⟨a,ha⟩)
  rw [hs]
  have hc : (A.1 : Set ℝ).Countable := fieldCount A
  exact (MeasurableSet.iInter fun j => mf j hc.measurableSet).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iUnion fun j => measurableSet_eq_fun (mf j) measurable_const)

/-- No ergodic decomposition: every positive marked set has positive intersection with
    a single *concrete* number field. -/
theorem positive_fiber (μ : Measure Ω) (B : Set Ω) (h : 0 < μ B) :
    ∃ A : Model, 0 < μ (B ∩ fiber F A) := by
  by_contra! contra
  have hh : B = ⋃ A : Model, B ∩ fiber F A := by
    ext ω
    simp [fiber]
  exact h.ne' (hh ▸ measure_iUnion_null (fun A => nonpos_iff_eq_zero.mp (contra A)))

/-- Actual compatible field identifications on a concrete fiber. -/
def identify (A : Model) (ω : fiber F A) : F ω.1 ≃ₐ[ℚ] A.1 :=
  (canon (F ω.1)).trans (IntermediateField.equivOfEq (congrArg Subtype.val ω.2))

@[simp] theorem identify_val (A : Model) (ω : fiber F A) (x : F ω.1) :
    ((identify F A ω x : A.1) : ℝ) = realHom (F ω.1) x := rfl

theorem identify_transport (A : Model) (ω ν : fiber F A) (g : F ω.1 ≃+*o F ν.1) (x : F ω.1) :
    identify F A ν (g x) = identify F A ω x :=
  Subtype.ext (realHom_transport (F ω.1) g.toOrderRingHom x)

/-- All sections become true measurable `A`-valued variables. -/
theorem identify_measurable (x : ∀ ω, F ω) (hx : ∀ q : ℚ, MeasurableSet {ω | (q : F ω) < x ω})
    (A : Model) : Measurable fun ω : fiber F A => identify F A ω (x ω.1) :=
  ((measurable_real F x hx).comp measurable_subtype_coe).subtype_mk

theorem preserves_fiber (T : Ω → Ω) (iso : ∀ω, F (T ω) ≃+*o F ω) (A : Model) :
    T ⁻¹' (fiber F A) = fiber F A := by ext ω; change (model _ = A) ↔ (model _ = A); rw [model_transport _ (iso ω)]

theorem preserves_restriction (μ : Measure Ω) (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (iso : ∀ ω, F (T ω) ≃+*o F ω) (A : Model) (hA : MeasurableSet (fiber F A)) :
    MeasurePreserving T ((μ (fiber F A))⁻¹ • μ.restrict (fiber F A))
      ((μ (fiber F A))⁻¹ • μ.restrict (fiber F A)) := by
  have hh := hT.restrict_preimage hA
  rw [preserves_fiber F T iso A] at hh
  exact hh.smul_measure _

section Charts
variable {k V W I : Type*} [Field k] [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
variable {d : ℕ}

/-- Synthesis in a finite tuple of named vectors. -/
def syn (p : I → V) (b : Fin d → I) : (Fin d → k) →ₗ[k] V := Fintype.linearCombination k (p ∘ b)

lemma syn_apply (p : I → V) (b : Fin d → I) (c : Fin d → k) : syn p b c = ∑ i, c i • p (b i) :=
  Fintype.linearCombination_apply ..

def Good (p : I → V) (b : Fin d → I) := (∀ c : Fin d → k, syn p b c = 0 → c = 0) ∧
    ∀ a, ∃ c : Fin d → k, syn p b c = p a

lemma Good.injective {p : I → V} {b : Fin d → I} (h : Good (k := k) p b) :
    Function.Injective (syn (k := k) p b) := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h.1)

theorem exists_good (p : I → V) [Module.Finite k (Submodule.span k (Set.range p))] :
    ∃ b : Fin (Module.finrank k (Submodule.span k (Set.range p))) → I, Good (k := k) p b := by
  classical
  obtain ⟨f,hf,hsp,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range p)
  choose b hb using hf
  have he : f = p ∘ b := (funext hb).symm
  subst f
  refine ⟨b,fun c hc => funext ((Fintype.linearIndependent_iff.1 hli) c hc),fun a => ?_⟩
  exact (Submodule.mem_span_range_iff_exists_fun k).1 (hsp.symm ▸ Submodule.subset_span (mem_range_self a))

variable {U : Type*} [MeasurableSpace U] {A : U → Type*} [∀ t, AddCommGroup (A t)] [∀ t, Module k (A t)]
  [Countable k] [Countable I] [MeasurableSpace k] [MeasurableSingletonClass k]

/-- The only input about variable ambient spaces is a countable family of zero-relation bits. -/
def BorelRelations (p : ∀ t, I → A t) : Prop :=
  ∀ (n : ℕ) (v : Fin n → I) (c : Fin n → k), MeasurableSet {t | syn (p t) v c = 0}

theorem BorelRelations.eq_site {p : ∀ t, I → A t} (h : BorelRelations (k := k) p)
    (v : Fin d → I) (c : Fin d → k) (a : I) : MeasurableSet {t | syn (p t) v c = p t a} := by
  have hh := h (d+1) (Fin.snoc (α := fun _ => I) v a) (Fin.snoc (α := fun _ => k) c (-1))
  simpa only [syn_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul,
    ← sub_eq_add_neg,sub_eq_zero] using hh

theorem BorelRelations.good {p : ∀ t, I → A t} (h : BorelRelations (k := k) p) (b : Fin d → I) :
    MeasurableSet {t | Good (k := k) (p t) b} := by
  exact (Measurable.and (Measurable.forall fun c => (measurableSet_setOfPred.mp (h d b c)).imp measurable_const)
    (Measurable.forall fun a => Measurable.exists (fun c => measurableSet_setOfPred.mp (h.eq_site b c a)))).setOf

lemma measurable_choice {B : Type*} [Countable B] [Nonempty B] [MeasurableSpace B] (P : U → B → Prop)
    (hex : ∀ t,∃ b, P t b) (hm : ∀ b,MeasurableSet {t | P t b}) :
    ∃ f : U → B, Measurable f ∧ ∀ t,P t (f t) := by
  classical
  obtain ⟨E,he⟩ := exists_surjective_nat B
  have hh (t : U) : ∃ n : ℕ, P t (E n) := by obtain ⟨x,hx⟩ := hex t; obtain ⟨n,rfl⟩ := he x; exact ⟨n,hx⟩
  exact ⟨fun t => E (Nat.find (hh t)),(measurable_of_countable E).comp
    (measurable_find hh (fun n => hm (E n))),fun t => Nat.find_spec (hh t)⟩

variable [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]

/-- Select an actual `k^d` chart for the span of the named vectors. Both tuple of
    basis labels and the coordinates of every individual label are Borel. -/
theorem BorelRelations.chart {p : ∀ t, I → A t} (h : BorelRelations (k := k) p)
    (hex : ∀ t,∃ b : Fin d → I,Good (k := k) (p t) b) :
    ∃ (b : U → Fin d → I) (q : I → U → Fin d → k), Measurable b ∧ (∀ i,Measurable (q i)) ∧
      (∀ t,Good (k := k) (p t) (b t)) ∧ ∀ i t,syn (p t) (b t) (q i t) = p t i := by
  classical
  obtain ⟨b,mb,hb⟩ := measurable_choice _ hex h.good
  have hq (i) : ∃ f : U → Fin d → k, Measurable f ∧ ∀ t,syn (p t) (b t) (f t) = p t i := by
    apply measurable_choice (fun t c => syn (p t) (b t) c = p t i) (fun t => (hb t).2 i)
    intro c
    have eqs : {t | syn (p t) (b t) c = p t i} = ⋃ v : Fin d → I,
        {t | b t = v} ∩ {t | syn (p t) v c = p t i} := by ext t; simp
    rw [eqs]
    exact MeasurableSet.iUnion (fun v => (measurableSet_eq_fun mb measurable_const).inter (h.eq_site v c i))
  choose q mq hdec using hq
  exact ⟨b,q,mb,mq,hb,hdec⟩

/-- Two chosen charts of a semantically transported projective lift differ by *one*
    matrix over the fixed field and the same input unary gauges. No equivariant
    enumeration of labels, choice of the same basis, or rescaling convention required. -/
theorem between {p : I → V} {p' : I → W} {b b' : Fin d → I} (hb : Good (k := k) p b)
    (hb' : Good (k := k) p' b') {q q' : I → Fin d → k}
    (hq : ∀ i,syn p b (q i) = p i) (hq' : ∀ i,syn p' b' (q' i) = p' i)
    (j : I → I) (s : I → k) (f : V →ₗ[k] W) (hf : Function.Injective f)
    (hg : ∀ i,f (p i) = s i • p' (j i)) :
    ∃ G : (Fin d → k) ≃ₗ[k] (Fin d → k), ∀ i,G (q i) = s i • q' (j i) := by
  let g := Fintype.linearCombination k (fun l => s (b l) • q' (j (b l)))
  have hg' (c) : syn p' b' (g c) = f (syn p b c) := by
    simp only [g, Fintype.linearCombination_apply, map_sum, map_smul,hq',syn_apply,hg]
  have inj : Function.Injective g := by
    intro c c' he
    exact hb.injective (hf (by simpa only [hg'] using congrArg (syn p' b') he))
  refine ⟨LinearEquiv.ofBijective g ⟨inj,LinearMap.injective_iff_surjective.1 inj⟩,fun i => hb'.injective ?_⟩
  change syn p' b' (g (q i)) = _
  rw [hg',hq,hg,map_smul,hq']

end Charts
end
end Erdos101.OrderModel30

#print axioms Erdos101.OrderModel30.archimedean_of_algebraic
#print axioms Erdos101.OrderModel30.model_transport
#print axioms Erdos101.OrderModel30.measurable_fiber
#print axioms Erdos101.OrderModel30.positive_fiber
#print axioms Erdos101.OrderModel30.identify_measurable
#print axioms Erdos101.OrderModel30.preserves_restriction
#print axioms Erdos101.OrderModel30.exists_good
#print axioms Erdos101.OrderModel30.BorelRelations.chart
#print axioms Erdos101.OrderModel30.between
