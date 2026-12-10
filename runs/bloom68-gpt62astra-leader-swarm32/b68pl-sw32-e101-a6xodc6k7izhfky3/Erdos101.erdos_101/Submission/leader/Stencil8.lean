import Submission.BorelField8
/-! Extracting bounded-congestion nonalgebraic holonomy witnesses from a
stationary law on countable annotated finite-stencil types. -/
namespace Erdos101.Stencil8
open MeasureTheory Filter PrimaryType8
open scoped Classical ENNReal
noncomputable section

variable {Ω ι W Γ : Type*} [MeasurableSpace Ω] [Countable ι] [Countable W] [Countable Γ] [AddCommGroup Γ]

/-- A stencil specifies fixed relative event positions/roles, with a validity
bit (e.g. whether it forms a loop) and a rational field-valued measurement
(e.g. the product of its tagged gains). Values of invalid stencils do not
contribute to the generated field. -/
structure Patterns (A : FieldFamily Ω ι) (W Γ : Type*) where
  valid : W → Γ → Ω → Prop
  mvalid : ∀ k z, MeasurableSet {w | valid k z w}
  gain : W → Γ → A.V
  typed : ∀ k z, A.Section (gain k z)
  offsets : W → Finset Γ

namespace Patterns
variable {A : FieldFamily Ω ι} (P : Patterns A W Γ)

def gen (w : Ω) : Set (A.D w).CoordField := {a | ∃ k z, P.valid k z w ∧ P.gain k z w = a}
def K (w : Ω) := IntermediateField.adjoin ℚ (P.gen w)
abbrev alg (w : Ω) : Prop := @Algebra.IsAlgebraic ℚ ↥(P.K w) _ _ (show Algebra ℚ (P.K w) from (P.K w).algebra')
def bad (k : W) (z : Γ) : Set Ω := {w | P.valid k z w ∧ Transcendental ℚ (P.gain k z w)}
omit [Countable W] [Countable Γ] [AddCommGroup Γ] in
theorem mbad (k : W) (z : Γ) : MeasurableSet (P.bad k z) :=
  (P.mvalid k z).inter (A.algebraic (P.typed k z)).compl

private theorem algebraic_adjoin_iff {k F : Type*} [Field k] [Field F] [Algebra k F] (S : Set F) :
    Algebra.IsAlgebraic k ↥(IntermediateField.adjoin k S) ↔ ∀ x ∈ S, IsAlgebraic k x := by
  constructor
  · intro h x hx
    exact IntermediateField.isAlgebraic_iff.mp (h.isAlgebraic (⟨x, IntermediateField.subset_adjoin k S hx⟩ : IntermediateField.adjoin k S))
  · intro h; exact IntermediateField.isAlgebraic_adjoin (fun x hx => isAlgebraic_iff_isIntegral.mp (h x hx))

omit [Countable ι] [Countable W] [Countable Γ] [AddCommGroup Γ] in
theorem alg_iff (w : Ω) : P.alg w ↔ ∀ k z, w ∉ P.bad k z := by
  rw [show P.alg w ↔ _ from algebraic_adjoin_iff (k := ℚ) (P.gen w)]; constructor
  · intro h k z ⟨hv,ht⟩; exact ht (h _ ⟨k,z,hv,rfl⟩)
  · rintro h x ⟨k,z,hv,rfl⟩; exact by_contra (fun ht => h k z ⟨hv,ht⟩)

omit [Countable ι] [Countable W] [Countable Γ] [AddCommGroup Γ] in
theorem nonalg_event : {w | ¬ P.alg w} = ⋃ k, ⋃ z, P.bad k z := by
  ext; simp only [Set.mem_ofPred_eq,alg_iff,Set.mem_iUnion]; push Not; rfl

/-- Already at the origin, one fixed finite stencil has positive occurrence
probability. No invariant identification of the arbitrary varying coefficient
fields is required, just covariance of this intrinsic predicate. -/
theorem positive_stencil (μ : Measure Ω) (τ : Γ → Ω → Ω) (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (cov : ∀ k z, P.bad k z = τ z ⁻¹' (P.bad k 0))
    (H : 0 < μ {w | ¬ P.alg w}) : ∃ k, 0 < μ (P.bad k 0) := by
  by_contra! hh
  rw [P.nonalg_event] at H
  apply H.ne' (measure_iUnion_null fun k => measure_iUnion_null fun z => ?_)
  rw [cov, (hτ z).measure_preimage (P.mbad k 0).nullMeasurableSet]; exact le_zero_iff.mp (hh k)

end Patterns

section Windows
variable {Z : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Z → Set Ω)

def hits (U : Finset Z) (w : Ω) := U.filter (fun z => w ∈ S z)
private def N (U : Finset Z) (w : Ω) := ∑ z ∈ U, (S z).indicator (1 : Ω → ℝ) w

omit [MeasurableSpace Ω] in
private theorem card_hits (U : Finset Z) (w : Ω) : ((hits S U w).card : ℝ) = N S U w := by
  classical
  simp only [hits,N,Finset.card_filter,Set.indicator_apply,Pi.one_apply,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

private theorem integrableN (ms : ∀ z, MeasurableSet (S z)) (U : Finset Z) : Integrable (N S U) μ :=
  integrable_finsetSum _ (fun i _ => (integrable_const _).indicator (ms i))

private theorem lower_mem (ms : ∀ z, MeasurableSet (S z)) (p : ℝ) (hp : 0 < p) (same : ∀ z, μ.real (S z) = p)
    (U : Finset Z) (hu : U.Nonempty) :
    ENNReal.ofReal (p/2) ≤ μ {w | p/2*(U.card:ℝ) < N S U w} := by
  let B := {w | p/2*(U.card:ℝ) < N S U w}
  have m : Measurable (N S U) := Finset.measurable_fun_sum _ (fun z _ => measurable_one.indicator (ms z))
  have mb : MeasurableSet B := measurableSet_lt measurable_const m
  have hN : ∫ w, N S U w ∂μ = (U.card:ℝ)*p := by
    unfold N; rw [integral_finsetSum]; simp only [integral_indicator_one (ms _), same,Finset.sum_const,nsmul_eq_mul]
    exact fun z _ => (integrable_const (1:ℝ)).indicator (ms z)
  have hh : N S U ≤ fun w => p/2*(U.card:ℝ) + (U.card:ℝ)*B.indicator (1:Ω→ℝ) w := by
    intro w
    by_cases hw : w ∈ B
    · simp only [Set.indicator_of_mem hw,Pi.one_apply,mul_one]
      have he := Finset.card_le_card (Finset.filter_subset (fun z => w ∈ S z) U)
      have h' : N S U w ≤ U.card := by rw [← card_hits]; exact_mod_cast he
      exact h'.trans (le_add_of_nonneg_left (by positivity))
    · simpa only [Set.indicator_of_notMem hw,mul_zero,add_zero] using (le_of_not_gt hw)
  have hle := integral_mono (integrableN μ S ms U)
    ((integrable_const _).add (((integrable_const (1:ℝ)).indicator mb).const_mul (U.card:ℝ))) hh
  change (∫ x, N S U x ∂μ) ≤ ∫ x, p/2*(U.card:ℝ) + (U.card:ℝ)*B.indicator (1:Ω→ℝ) x ∂μ at hle
  rw [hN, integral_add (f := fun _ : Ω => p/2*(U.card:ℝ)) (g := fun x => (U.card:ℝ)*B.indicator (1:Ω→ℝ) x) (integrable_const _) (((integrable_const (1:ℝ)).indicator mb).const_mul _), integral_const, integral_const_mul,integral_indicator_one mb] at hle
  simp only [probReal_univ,one_smul] at hle
  have hu' : (0:ℝ) < U.card := by exact_mod_cast hu.card_pos
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ B)).mpr
  change p/2 ≤ μ.real B
  by_contra! h
  nlinarith only [hle, mul_pos hu' (sub_pos.mpr h)]

/-- Positive stencil probability is enough to find one single good sample
exhibiting positive-density witness copies in arbitrarily large windows,
even in a nonergodic law. -/
theorem windows (ms : ∀ z, MeasurableSet (S z)) (p : ℝ) (hp : 0 < p) (same : ∀ z, μ.real (S z) = p)
    (U : ℕ → Finset Z) (hu : ∀ n, (U n).Nonempty) {G : Ω → Prop} (hg : ∀ᵐ w ∂μ, G w) :
    ∃ w, G w ∧ ∃ᶠ n in atTop, p/2*((U n).card:ℝ) < ((hits S (U n) w).card:ℝ) := by
  let B n : Set Ω := {w | p/2*((U n).card:ℝ) < N S (U n) w}
  let V (R : ℕ) : Set Ω := ⋃ n : {n : ℕ // R ≤ n}, B n.val
  have H (R n : ℕ) (hn : R ≤ n) : B n ⊆ V R := Set.subset_iUnion (fun i : {t : ℕ // R ≤ t} => B i.val) ⟨n,hn⟩
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ (fun z _ => measurable_one.indicator (ms z)))
  have ant : Antitone V := by
    intro m n hmn w hw
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hw
    exact H _ _ (hmn.trans t.property) ht
  have mV (R : ℕ) : MeasurableSet (V R) := MeasurableSet.iUnion (fun i : {n : ℕ // R ≤ n} => hB i.val)
  have pos : 0 < μ (⋂ R, V R) := by
    rw [ant.measure_iInter (μ := μ) (fun R => (mV R).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (half_pos hp)) (le_iInf ?_)
    intro R; exact (lower_mem μ S ms p hp same _ (hu R)).trans (measure_mono (H _ _ le_rfl))
  have hf : ∃ᶠ w in ae μ, w ∈ ⋂ R, V R := frequently_ae_iff.mpr pos.ne'
  obtain ⟨w,hw,hG⟩ := (hf.and_eventually hg).exists
  refine ⟨w,hG,frequently_atTop.mpr ?_⟩; intro R
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hw R)
  refine ⟨n.val,n.property,?_⟩; rw [card_hits]; exact hn

end Windows

theorem stencil_load {T : Type*} [AddCommGroup T] (U O : Finset T) (e : T) :
    (U.filter (fun z => ∃ a ∈ O, z+a=e)).card ≤ O.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun z => e-z)
  · intro z hz
    obtain ⟨a,ha,h⟩ := (Finset.mem_filter.mp hz).2
    change e-z ∈ O
    simpa only [← h,add_sub_cancel_left] using ha
  · intro z hz z' hz' h; exact sub_right_inj.mp h

/-- Single-sample alternative to an ergodic-decomposition argument in the
nonalgebraic branch. Every occurrence uses only translates of one fixed
finite stencil; deleting a mark costs at most that many witness copies. -/
theorem Patterns.extract {A : FieldFamily Ω ι} (P : Patterns A W Γ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Γ → Ω → Ω) (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (cov : ∀ k z, P.bad k z = τ z ⁻¹' (P.bad k 0)) (H : 0 < μ {w | ¬ P.alg w})
    (U : ℕ → Finset Γ) (hu : ∀ n, (U n).Nonempty) {G : Ω → Prop} (hg : ∀ᵐ w ∂μ, G w) :
    ∃ (k : W) (w : Ω) (β : ℝ), 0 < β ∧ G w ∧ (∃ᶠ n in atTop, β*((U n).card:ℝ) < ((hits (P.bad k) (U n) w).card:ℝ)) ∧
      ∀ n e, ((hits (P.bad k) (U n) w).filter (fun z => ∃ a ∈ P.offsets k, z+a=e)).card ≤ (P.offsets k).card := by
  obtain ⟨k,hk⟩ := P.positive_stencil μ τ hτ cov H
  let p := μ.real (P.bad k 0)
  have hp : 0 < p := ENNReal.toReal_pos hk.ne' (measure_ne_top _ _)
  obtain ⟨w,hG,hw⟩ := windows μ (P.bad k) (P.mbad k) p hp
    (fun z => by rw [cov]; exact (hτ z).measureReal_preimage (P.mbad k 0).nullMeasurableSet) U hu hg
  exact ⟨k,w,p/2,half_pos hp,hG,hw,fun _ e => stencil_load _ _ e⟩


structure Arrow (Z : Type*) where
  off : Z
  src : Fin 4
  dst : Fin 4
  tag : Fin 4
deriving Countable

abbrev Word (Z : Type*) := Σ m : ℕ, Fin (m+1) → Arrow Z
structure Coordinates (A : FieldFamily Ω ι) (Γ : Type*) where
  name : Γ → Fin 4 → Fin 2 → ι
  marked : Γ → Set Ω
  mm : ∀ z, MeasurableSet (marked z)

namespace Coordinates
variable {A : FieldFamily Ω ι} (C : Coordinates A Γ)
private def x (z : Γ) (i : Fin 4) (c : Fin 2) (w : Ω) := (A.D w).x (C.name z i c)
omit [Countable ι] [Countable Γ] [AddCommGroup Γ] in
private theorem sx (z : Γ) (i : Fin 4) (c : Fin 2) : A.Section (C.x z i c) := by
  let p : PrimaryType8.Poly ι := MvPolynomial.X (C.name z i c)
  have h := A.eval_poly p
  change A.Section (fun w => MvPolynomial.aeval (A.D w).x p) at h
  change A.Section (fun w => (A.D w).x (C.name z i c))
  simpa only [p,MvPolynomial.aeval_X] using h
omit [Countable ι] [Countable Γ] [AddCommGroup Γ] in
private theorem sd (z : Γ) (i j : Fin 4) : A.Section (fun w => C.x z i 0 w - C.x z j 0 w) := by
  let p : PrimaryType8.Poly ι := MvPolynomial.X (C.name z i 0)-MvPolynomial.X (C.name z j 0)
  have h := A.eval_poly p
  change A.Section (fun w => MvPolynomial.aeval (A.D w).x p) at h
  simpa only [p,map_sub,MvPolynomial.aeval_X,x] using h

def trueWord (k : Word Γ) (z : Γ) (w : Ω) := ∀ i,
  let a := k.2 i; let b := k.2 (i+1); let t := z+a.off; let t' := z+b.off
  w ∈ C.marked t ∧ a.src ≠ a.dst ∧ C.x t a.src 0 w ≠ C.x t a.tag 0 w ∧ C.x t a.dst 0 w ≠ C.x t a.tag 0 w ∧
    ∀ c : Fin 2, C.x t a.dst c w = C.x t' b.src c w

def holonomy (k : Word Γ) (z : Γ) (w : Ω) : (A.D w).CoordField := ∏ i,
  let a := k.2 i; let t := z+a.off
  (C.x t a.src 0 w-C.x t a.tag 0 w)/(C.x t a.dst 0 w-C.x t a.tag 0 w)

private theorem mw (k : Word Γ) (z : Γ) : MeasurableSet {w | C.trueWord k z w} := by
  unfold trueWord; dsimp only; rw [Set.ofPred_forall]; apply MeasurableSet.iInter; intro i
  apply (C.mm _).inter; apply (MeasurableSet.const _).inter
  apply (A.eq (C.sx ..) (C.sx ..)).compl.inter
  apply (A.eq (C.sx ..) (C.sx ..)).compl.inter
  change MeasurableSet {w | ∀ c : Fin 2, C.x (z+(k.2 i).off) (k.2 i).dst c w = C.x (z+(k.2 (i+1)).off) (k.2 (i+1)).src c w}
  rw [Set.ofPred_forall]; exact .iInter fun c => A.eq (C.sx ..) (C.sx ..)

private theorem sprod {I : Type*} (T : Finset I) (f : I → A.V) (hf : ∀ i ∈ T, A.Section (f i)) :
    A.Section (fun w => ∏ i ∈ T, f i w) := by
  induction T using Finset.induction with
  | empty => simpa only [Finset.prod_empty,map_one] using A.qconst 1
  | insert i T hi ih => simpa only [Finset.prod_insert hi] using A.mul (hf i (Finset.mem_insert_self ..)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

def system : Patterns A (Word Γ) Γ where
  valid := C.trueWord
  mvalid := C.mw
  gain := C.holonomy
  typed := fun _k _z => sprod _ _ fun _i _ => A.div (C.sd ..) (C.sd ..)
  offsets := fun k => Finset.univ.image (fun i => (k.2 i).off)

/-- Reindexing the primary field coordinates (not concretely embedding them in
ℝ) preserves both the cyclic incidence word and the transcendence test. -/
theorem covariance (τ : Γ → Ω → Ω) (e : Γ → ι ≃ ι)
    (he : ∀ z w, (A.D (τ z w)).Preserves (A.D w) (e z))
    (hn : ∀ z z' i c, e z (C.name z' i c) = C.name (z+z') i c)
    (hm : ∀ z z', C.marked (z+z') = τ z ⁻¹' C.marked z') :
    ∀ k z, C.system.bad k z = τ z ⁻¹' C.system.bad k 0 := by
  intro k z; ext w
  let φ := (A.D (τ z w)).relabel (A.D w) (e z) (he z w)
  have hh (z' i c) : φ (C.x z' i c (τ z w)) = C.x (z+z') i c w := by
    simp only [φ,x,Diagram.relabel_x,hn]
  have hw : C.trueWord k z w ↔ C.trueWord k 0 (τ z w) := by
    simp only [trueWord, zero_add, ← hh, hm z,Set.mem_preimage, ne_eq, φ.injective.eq_iff]
  have hφ : φ (C.holonomy k 0 (τ z w)) = C.holonomy k z w := by
    simp only [holonomy,zero_add,map_prod,map_div₀,map_sub,hh]
  change (C.trueWord k z w ∧ Transcendental ℚ (C.holonomy k z w)) ↔ C.trueWord k 0 (τ z w) ∧ Transcendental ℚ (C.holonomy k 0 (τ z w))
  rw [hw, ← hφ]; exact and_congr_right (fun _ => not_congr (isAlgebraic_algHom_iff φ.toAlgHom φ.injective))

/-- A nonalgebraic closed-walk field forces positive-density translated
copies of a single valid cyclic word in arbitrarily large windows of one
sample satisfying any a.e. good conditions. No arbitrary choices of
unary basis/field embedding occur among the inputs. -/
theorem extract (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Γ → Ω → Ω)
    (ht : ∀ z, MeasurePreserving (τ z) μ μ) (e : Γ → ι ≃ ι)
    (he : ∀ z w, (A.D (τ z w)).Preserves (A.D w) (e z))
    (hn : ∀ z z' i c, e z (C.name z' i c) = C.name (z+z') i c)
    (hm : ∀ z z', C.marked (z+z') = τ z ⁻¹' C.marked z')
    (H : 0 < μ {w | ¬ C.system.alg w}) (U : ℕ → Finset Γ) (hu : ∀ n, (U n).Nonempty)
    {G : Ω → Prop} (hg : ∀ᵐ w ∂μ, G w) :
    ∃ (k : Word Γ) (w : Ω) (β : ℝ), 0 < β ∧ G w ∧
      (∃ᶠ n in atTop, β*((U n).card:ℝ) < ((hits (C.system.bad k) (U n) w).card:ℝ)) ∧
      ∀ n y, ((hits (C.system.bad k) (U n) w).filter (fun z => ∃ a ∈ C.system.offsets k, z+a=y)).card ≤ (C.system.offsets k).card :=
  C.system.extract μ τ ht (C.covariance τ e he hn hm) H U hu hg

end Coordinates

end
end Erdos101.Stencil8
