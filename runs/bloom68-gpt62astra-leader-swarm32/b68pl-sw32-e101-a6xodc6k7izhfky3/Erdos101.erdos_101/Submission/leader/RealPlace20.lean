import Mathlib

/-! Realizing finite algebraic seed fields in `ℝ` without quantifier elimination. -/
namespace Erdos101.RealPlace20

open Set Filter Topology Polynomial
open scoped nonZeroDivisors

noncomputable section

private lemma continuous_mv {ι : Type*} (p : MvPolynomial ι ℚ) :
    Continuous fun a : ι → ℝ => MvPolynomial.aeval a p := by
  simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using
    MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap ℚ ℝ) p)

/-- Rationally algebraically independent real coordinates are dense in every finite box. -/
theorem dense_indep (ι : Type*) [Fintype ι] :
    Dense {a : ι → ℝ | AlgebraicIndependent ℚ a} := by
  classical
  let U : {p : MvPolynomial ι ℚ // p ≠ 0} → Set (ι → ℝ) :=
    fun p => {a | MvPolynomial.aeval a p.1 ≠ (0:ℝ)}
  have hopen (p) : IsOpen (U p) := isOpen_ne_fun (continuous_mv p.1) continuous_const
  have hdense (p) : Dense (U p) := by
    apply dense_iff_inter_open.mpr
    rintro V hV ⟨a, ha⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hV a ha
    by_contra h
    have hh (b : ι → ℝ) (hb' : b ∈ Metric.ball a r) : MvPolynomial.aeval b p.1 = 0 := by
      by_contra h'
      exact h ⟨b, hb hb', h'⟩
    have hzero : MvPolynomial.map (algebraMap ℚ ℝ) p.1 = 0 := by
      apply MvPolynomial.funext_set (fun i => Metric.ball (a i) r)
      · intro i
        rw [Real.ball_eq_Ioo]
        exact Ioo_infinite (by linarith)
      · intro b hbm
        rw [← ball_pi a hr] at hbm
        rw [map_zero, MvPolynomial.eval_map]
        exact hh b hbm
    exact p.2 <| MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective (by simpa using hzero)
  have : Countable (MvPolynomial ι ℚ) :=
    Countable.of_equiv ((ι →₀ ℕ) →₀ ℚ) ⟨AddMonoidAlgebra.ofCoeff, AddMonoidAlgebra.coeff,
      fun _ => rfl, fun _ => rfl⟩
  refine (dense_iInter_of_isOpen hopen hdense).mono ?_
  intro a ha
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra h
  exact (mem_iInter.mp ha ⟨p,h⟩) hp

/-- Each coefficient is a rational polynomial in the parameters. -/
def specPoly {ι : Type*} (P : (MvPolynomial ι ℚ)[X]) (a : ι → ℝ) : ℝ[X] :=
  P.map (MvPolynomial.aeval a).toRingHom

private lemma continuous_spec {ι : Type*} (P : (MvPolynomial ι ℚ)[X]) (r : ℝ) :
    Continuous fun a => (specPoly P a).eval r := by
  classical
  simp only [specPoly, eval_map, eval₂_eq_sum]
  exact continuous_finsetSum _ fun n _ => (continuous_mv _).mul continuous_const

/-- A simple real specialization can be perturbed to an algebraically independent one.
No real closed field transfer theorem is needed, just Fermat's rule and the IVT. -/
theorem indep_root {ι : Type*} [Fintype ι] (P : (MvPolynomial ι ℚ)[X])
    {a : ι → ℝ} {b : ℝ} (hb : (specPoly P a).eval b = 0)
    (hder : (specPoly P a).derivative.eval b ≠ 0) :
    ∃ t : ι → ℝ, AlgebraicIndependent ℚ t ∧ ∃ x : ℝ, (specPoly P t).eval x = 0 := by
  obtain ⟨m, hm⟩ : ∃ x, (specPoly P a).eval x < 0 := by
    by_contra! h
    have hl : IsLocalMin (fun x => (specPoly P a).eval x) b :=
      Filter.Eventually.of_forall fun x => by simpa only [hb] using h x
    exact hder (hl.hasDerivAt_eq_zero ((specPoly P a).hasDerivAt b))
  obtain ⟨M, hM⟩ : ∃ x, (0:ℝ) < (specPoly P a).eval x := by
    by_contra! h
    have hl : IsLocalMax (fun x => (specPoly P a).eval x) b :=
      Filter.Eventually.of_forall fun x => by simpa only [hb] using h x
    exact hder (hl.hasDerivAt_eq_zero ((specPoly P a).hasDerivAt b))
  obtain ⟨t, ht, hm', hM'⟩ := (dense_indep ι).exists_mem_open
    ((isOpen_lt (continuous_spec P m) continuous_const).inter
     (isOpen_lt continuous_const (continuous_spec P M))) ⟨a, hm, hM⟩
  refine ⟨t, ht, ?_⟩
  exact intermediate_value_univ m M (specPoly P t).continuous ⟨hm'.le,hM'.le⟩

/-- The two-polynomial fragment of finite real realizability needed below. -/
def SimpleRealizable (F : Type*) [Field F] [CharZero F] : Prop :=
  ∀ d (P : (MvPolynomial (Fin d) ℚ)[X]) (t : Fin d → F) (x : F),
    P.eval₂ (MvPolynomial.aeval t).toRingHom x = 0 →
    P.derivative.eval₂ (MvPolynomial.aeval t).toRingHom x ≠ 0 →
    ∃ t₀ : Fin d → ℝ, ∃ y : ℝ, (specPoly P t₀).eval y = 0 ∧
      (specPoly P t₀).derivative.eval y ≠ 0

/-- Every finitely generated field with the simple-fiber transfer property embeds into `ℝ`.
The embedding need not preserve any previously specified order on the field. -/
theorem exists_real_embedding (F : Type*) [Field F] [CharZero F] [Algebra.EssFiniteType ℚ F]
    (hreal : SimpleRealizable F) : Nonempty (F →+* ℝ) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis ℚ F
  let d := Fintype.card s
  let t : Fin d → F := ((↑) : s → F) ∘ (Fintype.equivFin s).symm
  have ht : IsTranscendenceBasis ℚ t := hs.comp_equiv (Fintype.equivFin s).symm
  let A := MvPolynomial (Fin d) ℚ
  let K := FractionRing A
  let E := IntermediateField.adjoin ℚ (range t)
  let e : K ≃+* E := @AlgEquiv.toRingEquiv ℚ K E _ _ _ (OreLocalization.instAlgebra (R := A))
    (E.algebra' (R' := ℚ)) ht.1.aevalEquivField
  let j : A →+* E := e.toRingHom.comp (algebraMap A K)
  have hj : (algebraMap E F).comp j = (MvPolynomial.aeval t).toRingHom :=
    RingHom.ext fun a => ht.1.aevalEquivField_algebraMap_apply_coe a
  have : Algebra.IsAlgebraic E F := ht.isAlgebraic_field
  have : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp ℚ E F
  have : FiniteDimensional E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨x, hx⟩ := Field.exists_primitive_element E F
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  let p := minpoly E x
  let q := p.map e.symm.toRingHom
  let P := IsLocalization.integerNormalization A⁰ q
  obtain ⟨b, hb, hcleared⟩ := IsLocalization.integerNormalization_spec A⁰ q
  have h1 : P.map (algebraMap A K) = Polynomial.C (algebraMap A K b) * q := by
    rw [Polynomial.C_mul', IsScalarTower.algebraMap_smul K]
    exact hcleared
  have h2 : P.map j = Polynomial.C (j b) * p := by
    have hm := congrArg (Polynomial.map e.toRingHom) h1
    have hi : e.toRingHom.comp e.symm.toRingHom = RingHom.id E :=
      RingHom.ext fun a => e.apply_symm_apply a
    simpa only [q, Polynomial.map_map, Polynomial.map_mul, map_C, hi, Polynomial.map_id, j, RingHom.comp_apply] using hm
  have hjb : j b ≠ 0 := fun h => nonZeroDivisors.ne_zero hb <|
    (e.injective.comp (IsFractionRing.injective A K)) (h.trans j.map_zero.symm)
  have h3 : P.map (MvPolynomial.aeval t).toRingHom =
      Polynomial.C (algebraMap E F (j b)) * (p.map (algebraMap E F)) := by
    simpa only [Polynomial.map_map, hj, Polynomial.map_mul, map_C] using congrArg (Polynomial.map (algebraMap E F)) h2
  have hz : (p.map (algebraMap E F)).eval x = 0 := by
    rw [eval_map]; exact minpoly.aeval E x
  have hdz : (p.map (algebraMap E F)).derivative.eval x ≠ 0 := by
    rw [derivative_map, eval_map]
    exact (Algebra.IsSeparable.isSeparable E x).aeval_derivative_ne_zero (minpoly.aeval E x)
  obtain ⟨a, y, hpy, hdy⟩ := hreal d P t x (by rw [← eval_map, h3]; simp [hz]) (by
    rw [← eval_map, ← derivative_map, h3, derivative_C_mul, eval_mul, eval_C]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr hjb) hdz)
  obtain ⟨t', ht', y', hy'⟩ := indep_root P hpy hdy
  let l : K →+* ℝ := IsFractionRing.lift (A := A) (g := (MvPolynomial.aeval (R := ℚ) t').toRingHom) ht'
  let f : E →+* ℝ := l.comp e.symm.toRingHom
  have hf : f.comp j = (MvPolynomial.aeval t').toRingHom := by
    apply RingHom.ext
    intro a
    change l (e.symm (e (algebraMap A K a))) = _
    rw [e.symm_apply_apply]
    exact IsFractionRing.lift_algebraMap _ a
  have h4 : specPoly P t' = Polynomial.C (f (j b)) * p.map f := by
    simpa only [specPoly, Polynomial.map_map, hf, Polynomial.map_mul, map_C] using congrArg (Polynomial.map f) h2
  rw [h4, eval_mul, eval_C, eval_map] at hy'
  let rootMap := AdjoinRoot.lift f y' ((mul_eq_zero.mp hy').resolve_left ((_root_.map_ne_zero _).mpr hjb))
  let equiv := ((IntermediateField.adjoinRootEquivAdjoin E hint).trans
    (IntermediateField.equivOfEq hx)).trans IntermediateField.topEquiv
  exact ⟨rootMap.comp equiv.symm.toRingHom⟩

private lemma map_eval_family {ι R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (t : ι → R) (x : R)
    (P : (MvPolynomial ι ℚ)[X]) :
    f (P.eval₂ (MvPolynomial.aeval t).toRingHom x) =
      P.eval₂ (MvPolynomial.aeval (fun i => f (t i))).toRingHom (f x) := by
  rw [hom_eval₂]
  have h := congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval t f.toRatAlgHom)
  rw [show f.comp (MvPolynomial.aeval t).toRingHom =
    (MvPolynomial.aeval fun i => f (t i)).toRingHom from h]

lemma SimpleRealizable.of_ringHom {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E]
    (f : F →+* E) (h : SimpleRealizable E) : SimpleRealizable F := by
  intro d P t x hp hd
  apply h d P (fun i => f (t i)) (f x)
  · rw [← map_eval_family f, hp, map_zero]
  · rw [← map_eval_family f]
    exact (_root_.map_ne_zero _).mpr hd

/-- The only transfer from ultraproducts required here is evaluation of two polynomials. -/
theorem ultra_simple {α : Type*} (u : Ultrafilter α) :
    SimpleRealizable (Germ (u : Filter α) ℝ) := by
  classical
  let φ := Germ.coeRingHom (R := ℝ) (u : Filter α)
  have surj : Function.Surjective φ := fun g => Germ.inductionOn g fun v => ⟨v,rfl⟩
  intro d P t x hp hd
  choose a ha using fun i => surj (t i)
  obtain ⟨b,rfl⟩ := surj x
  let Y (q : (MvPolynomial (Fin d) ℚ)[X]) : α → ℝ := q.eval₂ (MvPolynomial.aeval a).toRingHom b
  have hY (q) : φ (Y q) = q.eval₂ (MvPolynomial.aeval t).toRingHom (φ b) := by
    unfold Y
    rw [map_eval_family, show (fun i => φ (a i)) = t from funext ha]
  have H0 : Y P =ᶠ[(u : Filter α)] 0 := Germ.coe_eq.mp (hY P |>.trans hp)
  have H1 : ∀ᶠ i in (u : Filter α), Y P.derivative i ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro h
    apply hd
    exact (hY _).symm.trans ((Germ.coe_eq (f := Y P.derivative) (g := 0)).mpr h)
  obtain ⟨i, hi, hi'⟩ := (H0.and H1).exists
  change Y P i = 0 at hi
  have hspec (q : (MvPolynomial (Fin d) ℚ)[X]) :
      (Y q) i = q.eval₂ (MvPolynomial.aeval (fun j => (a j) i)).toRingHom (b i) :=
    map_eval_family (Pi.evalRingHom (fun _ : α => ℝ) i) a b q
  refine ⟨fun j => a j i, b i, ?_, ?_⟩
  · simpa only [specPoly, eval_map, ← hspec] using hi
  · simpa only [specPoly, derivative_map, eval_map, ← hspec] using hi'

/-- A finitely generated subfield of *any* ultrapower of the reals is isomorphic to a
subfield of the reals themselves. This gives one simultaneous faithful realization of every
nonvanishing determinant in a countable diagram generated by finitely many seed sites. -/
theorem exists_real_embedding_of_ultrapower {α F : Type*} [Field F] [CharZero F]
    [Algebra.EssFiniteType ℚ F] (u : Ultrafilter α) (f : F →+* Germ (u : Filter α) ℝ) :
    Nonempty (F →+* ℝ) :=
  exists_real_embedding F ((ultra_simple u).of_ringHom f)

end
end Erdos101.RealPlace20
