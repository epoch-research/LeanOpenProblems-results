import FormalConjecturesUtil

/-!
# Transcendental points in infinite polynomial fibers

An ultrafilter on an infinite family of finite tuples supplies a field extension
and a nonconstant generic tuple. Over an algebraically closed base field some
coordinate of that tuple is transcendental. This elementary construction avoids
geometric dimension and does not establish any graph-theoretic upper bound.
-/

noncomputable section

namespace Erdos571.GenericFiber

open Filter

universe u v w

variable {A : Type u} {I : Type v} {K : Type w}

/-- The constant embedding of a ring in a ring of germs. -/
def constantHom [Semiring K] (l : Filter A) : K →+* Germ l K :=
  (Germ.coeRingHom l).comp (Pi.constRingHom A K)

@[simp]
theorem constantHom_apply [Semiring K] (l : Filter A) (x : K) :
    constantHom l x = Germ.const x := rfl

/-- The generic tuple associated to a tuple-valued family. -/
def tuple (l : Filter A) (f : A → I → K) (i : I) : Germ l K :=
  Germ.ofFun (fun a => f a i)

/-- Polynomial evaluation commutes with passing a tuple family to germs. -/
theorem eval₂_tuple [CommSemiring K] (l : Filter A) (f : A → I → K)
    (p : MvPolynomial I K) :
    MvPolynomial.eval₂ (constantHom l) (tuple l f) p =
      Germ.ofFun (fun a => MvPolynomial.eval (f a) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval₂_C, MvPolynomial.eval_C, constantHom_apply]
      rfl
  | add p q hp hq =>
      simp only [MvPolynomial.eval₂_add, hp, hq, map_add]
      rfl
  | mul_X p i hp =>
      simp only [MvPolynomial.eval₂_mul, hp, MvPolynomial.eval₂_X, map_mul,
        MvPolynomial.eval_X]
      rfl

/-- Evaluation commutes with germs even when the polynomial coefficients vary
with the index. A polynomial over the function ring encodes the varying family. -/
theorem eval₂_varying_coefficients [CommSemiring K] (l : Filter A) (f : A → I → K)
    (p : MvPolynomial I (A → K)) :
    MvPolynomial.eval₂ (Germ.coeRingHom l) (tuple l f) p =
      Germ.ofFun (fun a => MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : A => K) a) (f a) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval₂_C]
      rfl
  | add p q hp hq =>
      simp only [MvPolynomial.eval₂_add, hp, hq]
      rfl
  | mul_X p i hp =>
      simp only [MvPolynomial.eval₂_mul, hp, MvPolynomial.eval₂_X]
      rfl

/-- Eventual polynomial identities remain identities in the germ ring. -/
theorem eval₂_tuple_eq_zero_of_eventually [CommSemiring K]
    (l : Filter A) (f : A → I → K) (p : MvPolynomial I K)
    (hp : ∀ᶠ a in l, MvPolynomial.eval (f a) p = 0) :
    MvPolynomial.eval₂ (constantHom l) (tuple l f) p = 0 := by
  rw [eval₂_tuple]
  exact Germ.coe_eq.2 hp

/-- Eventual polynomial inequalities remain inequalities in a nontrivial germ ring. -/
theorem eval₂_tuple_ne_zero_of_eventually [CommSemiring K]
    (l : Filter A) [NeBot l] (f : A → I → K) (p : MvPolynomial I K)
    (hp : ∀ᶠ a in l, MvPolynomial.eval (f a) p ≠ 0) :
    MvPolynomial.eval₂ (constantHom l) (tuple l f) p ≠ 0 := by
  rw [eval₂_tuple]
  intro h
  have hzero := Germ.coe_eq.1 h
  obtain ⟨a, ha, ha'⟩ := (hp.and hzero).exists
  exact ha ha'

/-- Any polynomial identity shared by the family holds at its generic tuple. -/
theorem eval₂_tuple_eq_zero [CommSemiring K] (l : Filter A) (f : A → I → K)
    (p : MvPolynomial I K) (hp : ∀ a, MvPolynomial.eval (f a) p = 0) :
    MvPolynomial.eval₂ (constantHom l) (tuple l f) p = 0 := by
  rw [eval₂_tuple]
  exact Germ.coe_eq.2 (Eventually.of_forall hp)

/-- Any polynomial inequality shared by the family holds at its generic tuple. -/
theorem eval₂_tuple_ne_zero [CommSemiring K] (l : Filter A) [NeBot l] (f : A → I → K)
    (p : MvPolynomial I K) (hp : ∀ a, MvPolynomial.eval (f a) p ≠ 0) :
    MvPolynomial.eval₂ (constantHom l) (tuple l f) p ≠ 0 := by
  rw [eval₂_tuple]
  intro h
  have hh := Germ.coe_eq.1 h
  obtain ⟨a, ha⟩ := hh.exists
  exact hp a ha

/-- An infinite injective family of finite tuples cannot have every generic
coordinate in the constant subfield. -/
theorem exists_nonconstant_coordinate [Infinite A] [Finite I]
    (f : A → I → K) (hf : Function.Injective f) :
    ∃ i : I, ∀ c : K, tuple (hyperfilter A) f i ≠ Germ.const c := by
  classical
  by_contra hn
  push Not at hn
  choose c hc using hn
  have hcoord : ∀ i, ∀ᶠ a in (hyperfilter A : Filter A), f a i = c i := by
    intro i
    exact Germ.coe_eq.1 (hc i)
  have hall : ∀ᶠ a in (hyperfilter A : Filter A), f a = c := by
    filter_upwards [Filter.eventually_all.2 hcoord] with a ha
    exact funext ha
  obtain ⟨a₀, ha₀⟩ := hall.exists
  have hne : ∀ᶠ a in (hyperfilter A : Filter A), a ≠ a₀ :=
    (Filter.eventually_cofinite_ne a₀).filter_mono hyperfilter_le_cofinite
  obtain ⟨a, ha, hna⟩ := (hall.and hne).exists
  exact hna (hf (ha.trans ha₀.symm))

/-- Algebraic elements over an algebraically closed field already belong to it. -/
theorem isAlgebraic_iff_mem_range
    {L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] (x : L) :
    IsAlgebraic K x ↔ x ∈ Set.range (algebraMap K L) := by
  rw [← mem_algebraicClosure_iff,
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K L),
    IntermediateField.mem_bot]

/-- The ultraproduct field attached to an infinite tuple family has a generic
solution with a transcendental coordinate over an algebraically closed base. -/
theorem exists_transcendental_coordinate [Infinite A] [Finite I]
    [Field K] [IsAlgClosed K] (f : A → I → K) (hf : Function.Injective f) :
    letI : Algebra K (Germ (hyperfilter A : Filter A) K) :=
      (constantHom (K := K) (A := A) (hyperfilter A : Filter A)).toAlgebra
    ∃ i : I, ¬ IsAlgebraic K (tuple (hyperfilter A) f i) := by
  letI : Algebra K (Germ (hyperfilter A : Filter A) K) :=
    (constantHom (K := K) (A := A) (hyperfilter A : Filter A)).toAlgebra
  obtain ⟨i, hi⟩ := exists_nonconstant_coordinate f hf
  refine ⟨i, ?_⟩
  intro h
  obtain ⟨c, hc⟩ := (isAlgebraic_iff_mem_range _).1 h
  exact hi c hc.symm

/-- Pointwise injectivity of vector-valued maps survives taking coordinatewise
germs, provided the vector coordinate set is finite. -/
theorem vector_tuple_injective [Finite I] (l : Filter A) [NeBot l]
    {V : Type*} (f : A → V → I → K) (hf : ∀ a, Function.Injective (f a)) :
    Function.Injective (fun v : V => fun i : I => tuple l (fun a => f a v) i) := by
  intro v w hvw
  have hcoord : ∀ i : I, ∀ᶠ a in l, f a v i = f a w i := by
    intro i
    exact Germ.coe_eq.1 (congrFun hvw i)
  have hevent : ∀ᶠ a in l, f a v = f a w := by
    filter_upwards [Filter.eventually_all.2 hcoord] with a ha
    exact funext ha
  obtain ⟨a, ha⟩ := hevent.exists
  exact hf a ha

/-- Eventual injectivity also survives taking vector-coordinate germs. -/
theorem vector_tuple_injective_of_eventually [Finite I] (l : Filter A) [NeBot l]
    {V : Type*} (f : A → V → I → K)
    (hf : ∀ᶠ a in l, Function.Injective (f a)) :
    Function.Injective (fun v : V => fun i : I => tuple l (fun a => f a v) i) := by
  intro v w hvw
  have hcoord : ∀ i : I, ∀ᶠ a in l, f a v i = f a w i := by
    intro i
    exact Germ.coe_eq.1 (congrFun hvw i)
  have hevent : ∀ᶠ a in l, f a v = f a w := by
    filter_upwards [Filter.eventually_all.2 hcoord] with a ha
    exact funext ha
  obtain ⟨a, ha, ha'⟩ := (hf.and hevent).exists
  exact ha ha'

/-- Fixed vertex tags, such as bipartition colors, can be retained while taking
germs of vector coordinates. Only eventual within-tag injectivity is required. -/
theorem tagged_vector_tuple_injective_of_eventually [Finite I]
    (l : Filter A) [NeBot l] {V C : Type*} (color : V → C)
    (f : A → V → I → K)
    (hf : ∀ᶠ a in l, Function.Injective (fun v => (color v, f a v))) :
    Function.Injective (fun v : V => (color v, fun i : I => tuple l (fun a => f a v) i)) := by
  intro v w hvw
  have hcolor : color v = color w := congrArg Prod.fst hvw
  have hcoord : ∀ i : I, ∀ᶠ a in l, f a v i = f a w i := by
    intro i
    exact Germ.coe_eq.1 (congrFun (congrArg Prod.snd hvw) i)
  have hevent : ∀ᶠ a in l, f a v = f a w := by
    filter_upwards [Filter.eventually_all.2 hcoord] with a ha
    exact funext ha
  obtain ⟨a, ha, ha'⟩ := (hf.and hevent).exists
  exact ha (Prod.ext hcolor ha')

/-- Fixed coordinates are transported by the constant field embedding. -/
theorem tuple_eq_constant_of_forall [Semiring K] (l : Filter A)
    (f : A → I → K) (i : I) (c : K) (h : ∀ a, f a i = c) :
    tuple l f i = constantHom l c :=
  Germ.coe_eq.2 (Eventually.of_forall h)

/-- At least one coordinate of an infinite injective finite-tuple family has
infinite image. -/
theorem exists_infinite_coordinate_range [Infinite A] [Finite I]
    (f : A → I → K) (hf : Function.Injective f) :
    ∃ i : I, (Set.range (fun a => f a i)).Infinite := by
  classical
  by_contra hn
  push Not at hn
  have hpi : {x : I → K | ∀ i, x i ∈ Set.range (fun a => f a i)}.Finite :=
    Set.Finite.pi' hn
  have hr : (Set.range f).Finite := hpi.subset (by
    rintro x ⟨a, rfl⟩ i
    exact ⟨a, rfl⟩)
  exact (Set.infinite_range_of_injective hf) hr

/-- On arbitrarily many copies of an infinite scalar family there is an
ultrafilter that avoids the zero set of every nonzero polynomial. -/
theorem exists_polynomial_avoiding_ultrafilter [Field K]
    (g : A → K) (hg : (Set.range g).Infinite) (J : Type*) :
    ∃ u : Ultrafilter (J → A), ∀ p : MvPolynomial J K, p ≠ 0 →
      ∀ᶠ a in (u : Filter (J → A)), MvPolynomial.eval (fun j => g (a j)) p ≠ 0 := by
  classical
  let B : Filter.IsBasis (fun p : MvPolynomial J K => p ≠ 0)
      (fun p => {a : J → A | MvPolynomial.eval (fun j => g (a j)) p ≠ 0}) := {
    nonempty := ⟨1, one_ne_zero⟩
    inter := by
      intro p q hp hq
      refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
      intro a ha
      simpa only [Set.mem_ofPred_eq, Set.mem_inter_iff, map_mul, mul_ne_zero_iff] using ha }
  have hnonempty : ∀ p : MvPolynomial J K, p ≠ 0 →
      ∃ a : J → A, MvPolynomial.eval (fun j => g (a j)) p ≠ 0 := by
    intro p hp
    have hx : ∃ x : J → K, (∀ j, x j ∈ Set.range g) ∧ MvPolynomial.eval x p ≠ 0 := by
      by_contra h
      push Not at h
      apply hp
      apply MvPolynomial.funext_set (fun _ : J => Set.range g) (fun _ => hg)
      intro x hx
      simpa using h x (fun j => hx j (Set.mem_univ j))
    obtain ⟨x, hx, hpx⟩ := hx
    choose a ha using hx
    refine ⟨a, ?_⟩
    convert hpx using 1
    exact congrArg (fun y => MvPolynomial.eval y p) (funext ha)
  haveI : NeBot B.filter := B.hasBasis.neBot_iff.2 (by
    intro p hp
    exact hnonempty p hp)
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le B.filter
  refine ⟨u, ?_⟩
  intro p hp
  exact hu (B.hasBasis.mem_of_mem hp)

/-- An infinite tuple fiber has arbitrarily many copies in one ultrapower whose
same selected coordinates are algebraically independent over the entire base
field. No algebraic-closedness hypothesis or iterated field tower is needed. -/
theorem exists_algebraicallyIndependent_copies [Infinite A] [Finite I] [Field K]
    (f : A → I → K) (hf : Function.Injective f) (J : Type*) :
    ∃ (u : Ultrafilter (J → A)) (i : I),
      letI : Algebra K (Germ (u : Filter (J → A)) K) :=
        (constantHom (K := K) (A := J → A) (u : Filter (J → A))).toAlgebra
      AlgebraicIndependent K (fun j : J => tuple (u : Filter (J → A)) (fun a => f (a j)) i) := by
  obtain ⟨i, hi⟩ := exists_infinite_coordinate_range f hf
  obtain ⟨u, hu⟩ := exists_polynomial_avoiding_ultrafilter (fun a => f a i) hi J
  refine ⟨u, i, ?_⟩
  letI : Algebra K (Germ (u : Filter (J → A)) K) :=
    (constantHom (K := K) (A := J → A) (u : Filter (J → A))).toAlgebra
  apply algebraicIndependent_iff.2
  intro p hp
  by_contra hne
  have hpos := hu p hne
  have heq : MvPolynomial.eval₂ (constantHom (u : Filter (J → A)))
      (tuple (u : Filter (J → A)) (fun a j => f (a j) i)) p = 0 := hp
  rw [eval₂_tuple] at heq
  have hzero := Germ.coe_eq.1 heq
  obtain ⟨a, ha, ha'⟩ := (hpos.and hzero).exists
  exact ha ha'

end Erdos571.GenericFiber
