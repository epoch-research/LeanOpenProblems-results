import Submission.SignedType8
/-! Measurability of moving polynomial/rational queries on the primary fields.
No fixed measurable basis or global real embedding of the fields is needed. -/
namespace Erdos101.PrimaryType8
open MeasureTheory MvPolynomial
open scoped Classical
noncomputable section

private abbrev M {Ω : Type*} [MeasurableSpace Ω] (P : Ω → Prop) := MeasurableSet {w | P w}
private def disc {Ω I : Type*} [MeasurableSpace Ω] (c : Ω → I) := ∀ j, M fun w => c w = j
private theorem mex {Ω I : Type*} [MeasurableSpace Ω] [Countable I] (P : I → Ω → Prop)
    (h : ∀ i, M (P i)) : M fun w => ∃ i, P i w := by
  change MeasurableSet {w | ∃ i, P i w}; rw [Set.ofPred_exists]; exact .iUnion h
private theorem msel {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {c : Ω → I} (hc : disc c)
    (P : I → Ω → Prop) (hP : ∀ i, M (P i)) : M fun w => P (c w) w := by
  apply (mex (fun i w => c w = i ∧ P i w) (fun i => (hc i).inter (hP i))).congr
  ext; simp
private theorem mapDisc {Ω I J : Type*} [MeasurableSpace Ω] [Countable I] {c : Ω → I}
    (hc : disc c) (f : I → J) : disc (f ∘ c) := fun j => msel hc (fun i _ => f i = j) fun _ => .const _
private theorem pairDisc {Ω I J K : Type*} [MeasurableSpace Ω] [Countable I] [Countable J]
    {c : Ω → I} {d : Ω → J} (hc : disc c) (hd : disc d) (f : I → J → K) : disc (fun w => f (c w) (d w)) := by
  intro k; exact msel hc (fun i w => f i (d w) = k) (fun i => msel hd (fun j _ => f i j = k) fun _ => .const _)
private theorem condDisc {Ω I : Type*} [MeasurableSpace Ω] {P : Ω → Prop} [DecidablePred P] {c d : Ω → I}
    (h : M P) (hc : disc c) (hd : disc d) : disc (fun w => if P w then c w else d w) := by
  intro i
  apply (h.ite (hc i) (hd i)).congr; ext w; by_cases hw : P w <;> simp [Set.ite,hw]

/-- Only these unary polynomial bits are assumed measurable. The dependent field
of fractions and its indexed values are as constructed in `PrimaryType8`. -/
structure FieldFamily (Ω ι : Type*) [MeasurableSpace Ω] where
  D : Ω → Diagram ι
  S : ∀ w, Signs (D w)
  mz : ∀ p, M fun w => p ∈ (D w).zeroSet
  ms : ∀ p, M fun w => p ∈ (S w).nonnegative

namespace FieldFamily
variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (A : FieldFamily Ω ι)
private instance countMA {I R : Type*} [Countable I] [Semiring R] [Countable R] : Countable (AddMonoidAlgebra R I) :=
  (show Function.Injective (@AddMonoidAlgebra.coeff R I _) from fun a b h => by cases a; cases b; congr).countable
abbrev V := ∀ w, (A.D w).CoordField
private abbrev Code (ι : Type*) := Poly ι × Poly ι
private abbrev ev (w : Ω) := aeval (R := ℚ) (A.D w).x
private abbrev valid (c : Code ι) (w : Ω) := A.ev w c.2 ≠ 0
private abbrev read (c : Code ι) (w : Ω) := A.ev w c.1 / A.ev w c.2
omit [Countable ι] in
private theorem mzero (p : Poly ι) : M fun w => A.ev w p = 0 := by simpa only [ev,Diagram.eval_x_zero] using A.mz p

/-- A Borel section has a countable code giving measurable, nonvanishing
denominator expressions pointwise. -/
def Section (u : A.V) : Prop := ∃ c : Ω → Code ι, disc c ∧ ∀ w, A.valid (c w) w ∧ A.read (c w) w = u w

omit [Countable ι] in
theorem eval_poly (p : Poly ι) : A.Section (fun w => A.ev w p) := by
  use fun _ => (p,1); exact ⟨fun _ => .const _,fun w => by simp only [valid,read,map_one,div_one,ne_eq,one_ne_zero,not_false_eq_true,and_self]⟩

/-- Two Borel sections can be tested for equality by just one polynomial after
their codes have been fixed. -/
theorem eq {u v : A.V} (hu : A.Section u) (hv : A.Section v) : M fun w => u w = v w := by
  obtain ⟨c,hc,ec⟩ := hu; obtain ⟨d,hd,ed⟩ := hv
  apply (msel hc (fun x w => A.ev w (x.1*(d w).2-(d w).1*x.2) = 0) (fun x =>
    msel hd (fun y w => A.ev w (x.1*y.2-y.1*x.2) = 0) (fun y => A.mzero (x.1*y.2-y.1*x.2)))).congr
  ext w; change A.ev w _ = 0 ↔ u w = v w
  rw [map_sub,map_mul,map_mul,sub_eq_zero,← (ec w).2,← (ed w).2]; exact (div_eq_div_iff (ec w).1 (ed w).1).symm

theorem le {u v : A.V} (hu : A.Section u) (hv : A.Section v) : M fun w => (A.S w).order.le (u w) (v w) := by
  obtain ⟨c,hc,ec⟩ := hu; obtain ⟨d,hd,ed⟩ := hv
  let P (r s : Code ι) : Poly ι := (s.1*r.2-r.1*s.2)*(s.2*r.2)
  apply (msel hc (fun x w => P x (d w) ∈ (A.S w).nonnegative) (fun x => msel hd (fun y w => P x y ∈ (A.S w).nonnegative) (fun y => A.ms (P x y)))).congr
  ext w; change P (c w) (d w) ∈ (A.S w).nonnegative ↔ (A.S w).order.le (u w) (v w)
  rw [(A.S w).order_le_iff,←(ec w).2,←(ed w).2]
  have h := (A.S w).frac_mem ((d w).1*(c w).2-(c w).1*(d w).2) ((d w).2*(c w).2) (by
    rw [map_mul]; exact mul_ne_zero (ed w).1 (ec w).1)
  rw [← h, map_sub,map_mul,map_mul,map_mul]
  simp only [read]; rw [div_sub_div _ _ (ed w).1 (ec w).1, mul_comm ((A.ev w) (d w).2) ((A.ev w) (c w).1)]

private theorem binop (g : ∀ w, (A.D w).CoordField → (A.D w).CoordField → (A.D w).CoordField)
    (f : Code ι → Code ι → Code ι)
    (h : ∀ w a b, A.valid a w → A.valid b w → A.valid (f a b) w ∧ A.read (f a b) w = g w (A.read a w) (A.read b w))
    {u v : A.V} (hu : A.Section u) (hv : A.Section v) : A.Section (fun w => g w (u w) (v w)) := by
  obtain ⟨c,hc,ec⟩ := hu; obtain ⟨d,hd,ed⟩ := hv
  refine ⟨_,pairDisc hc hd f,fun w => ?_⟩
  simpa only [(ec w).2, (ed w).2] using h w (c w) (d w) (ec w).1 (ed w).1

theorem add {u v : A.V} (hu : A.Section u) (hv : A.Section v) : A.Section (fun w => u w + v w) := by
  apply A.binop _ (fun r s => (r.1*s.2+r.2*s.1,r.2*s.2)) _ hu hv
  intro w r s hr hs
  simp only [read, valid, map_add,map_mul]; exact ⟨mul_ne_zero hr hs,(div_add_div _ _ hr hs).symm⟩

theorem mul {u v : A.V} (hu : A.Section u) (hv : A.Section v) : A.Section (fun w => u w * v w) := by
  apply A.binop _ (fun r s => (r.1*s.1,r.2*s.2)) _ hu hv
  intro w r s hr hs; simp only [read, valid, map_mul]; exact ⟨mul_ne_zero hr hs,(div_mul_div_comm ..).symm⟩

theorem inv {u : A.V} (hu : A.Section u) : A.Section (fun w => (u w)⁻¹) := by
  obtain ⟨c,hc,ec⟩ := hu
  let z (w : Ω) := A.ev w (c w).1 = 0
  have hz : M z := msel hc (fun r w => A.ev w r.1 = 0) fun r => A.mzero r.1
  let d (w : Ω) : Code ι := if z w then (0,1) else ((c w).2,(c w).1)
  refine ⟨d, condDisc hz (fun _ => .const _) (mapDisc hc Prod.swap), fun w => ?_⟩
  change A.valid (d w) w ∧ A.read (d w) w = (u w)⁻¹
  rw [← (ec w).2]
  by_cases hx : z w
  · simp only [d, if_pos hx, read, valid,map_zero,map_one, ne_eq,one_ne_zero,not_false_eq_true,true_and]
    rw [show A.ev w (c w).1 = 0 from hx, zero_div,zero_div,inv_zero]
  · simp only [d,if_neg hx,read,valid,inv_div]; exact ⟨hx,trivial⟩

omit [Countable ι] in
theorem qconst (a : ℚ) : A.Section (fun w => algebraMap ℚ (A.D w).CoordField a) := by
  simpa only [ev,aeval_C] using A.eval_poly (C a)

omit [Countable ι] in
theorem zconst (a : ℤ) : A.Section (fun w => algebraMap ℤ (A.D w).CoordField a) := by
  simpa only [← IsScalarTower.algebraMap_apply ℤ ℚ] using A.qconst ((algebraMap ℤ ℚ) a)

theorem div {u v : A.V} (hu : A.Section u) (hv : A.Section v) : A.Section (fun w => u w / v w) := by
  simpa only [div_eq_mul_inv] using A.mul hu (A.inv hv)

theorem pow {u : A.V} (hu : A.Section u) (n : ℕ) : A.Section (fun w => (u w)^n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using A.qconst 1
  | succ n hn => simpa only [pow_succ] using A.mul hn hu

theorem sum {j : Type*} (T : Finset j) {u : j → A.V} (h : ∀ i ∈ T, A.Section (u i)) :
    A.Section (fun w => ∑ i ∈ T, u i w) := by
  induction T using Finset.induction with
  | empty => simpa only [Finset.sum_empty,map_zero] using A.qconst 0
  | insert i T hi ih =>
    simpa only [Finset.sum_insert hi] using A.add (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Countable quantification over the field is measurable even though its type
varies with the environment. No measurable family of embeddings is assumed. -/
theorem exists_scalar (P : ∀ w, (A.D w).CoordField → Prop) (h : ∀ f, A.Section f → M fun w => P w (f w)) :
    M fun w => ∃ r, P w r := by
  have H := mex (fun c : Code ι => fun w => P w (A.read c w)) (fun c => h _ (A.div (A.eval_poly _) (A.eval_poly _)))
  apply H.congr
  ext w; change (∃ c, P w (A.read c w)) ↔ ∃ r, P w r
  constructor
  · rintro ⟨c,hc⟩; exact ⟨_,hc⟩
  · rintro ⟨r,hr⟩; obtain ⟨p,q,_,hpq⟩ := (A.D w).rational r; refine ⟨(p,q), ?_⟩; change P w (aeval (A.D w).x p / aeval (A.D w).x q); rwa [hpq]


/-- Replace a vector of quantifiers by a countable union at once. -/
theorem exists_tuple {J : Type*} [Finite J] (P : ∀ w, (J → (A.D w).CoordField) → Prop)
    (h : ∀ f : J → A.V, (∀ j, A.Section (f j)) → M fun w => P w (fun j => f j w)) :
    M fun w => ∃ r, P w r := by
  let read' (c : J → Code ι) (w : Ω) (j : J) := A.read (c j) w
  have H := mex (fun c : J → Code ι => fun w => P w (read' c w)) (fun c => h _ (fun j => A.div (A.eval_poly _) (A.eval_poly _)))
  apply H.congr; ext w; change (∃ c, P w (read' c w)) ↔ ∃ r, P w r
  constructor
  · rintro ⟨c,hc⟩; exact ⟨_,hc⟩
  · rintro ⟨r,hr⟩; choose p q hq hpq using fun j => (A.D w).rational (r j)
    refine ⟨fun j => (p j,q j),?_⟩
    exact show P w (fun j => aeval (A.D w).x (p j) / aeval (A.D w).x (q j)) from (funext hpq).symm ▸ hr

private instance countPoly (R : Type*) [Semiring R] [Countable R] : Countable (Polynomial R) :=
  Polynomial.toFinsupp_injective.countable

theorem poly_at {R : Type*} [CommRing R] [∀ w, Algebra R (A.D w).CoordField]
    (hc : ∀ a : R, A.Section (fun w => algebraMap R (A.D w).CoordField a))
    {f : A.V} (hf : A.Section f) (p : Polynomial R) : A.Section (fun w => Polynomial.aeval (f w) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using A.add hp hq
  | monomial n a => simpa only [Polynomial.aeval_monomial] using A.mul (hc a) (A.pow hf n)

/-- A genuine algebraic-vs-transcendental holonomy predicate is measurable. -/
theorem algebraic {f : A.V} (hf : A.Section f) : M fun w => IsAlgebraic ℚ (f w) := by
  have h0 : A.Section (fun _ => 0) := by simpa only [map_zero] using A.qconst 0
  exact mex (fun p : Polynomial ℚ => fun w => p ≠ 0 ∧ Polynomial.aeval (f w) p = 0) (fun p =>
    (MeasurableSet.const _).inter (A.eq (A.poly_at A.qconst hf p) h0))

/-- The algebraic-integer subfamily in each fiber, without choosing generators of F. -/
theorem integral {f : A.V} (hf : A.Section f) : M fun w => IsIntegral ℤ (f w) := by
  have h0 : A.Section (fun _ => 0) := by simpa only [map_zero] using A.qconst 0
  exact mex (fun p : Polynomial ℤ => fun w => p.Monic ∧ Polynomial.aeval (f w) p = 0) (fun p =>
    (MeasurableSet.const _).inter (A.eq (A.poly_at A.zconst hf p) h0))

theorem mvPoly_at {J : Type*} {g : J → A.V} (hg : ∀ j, A.Section (g j)) (p : Poly J) :
    A.Section (fun w => aeval (fun j => g j w) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [aeval_C] using A.qconst c
  | add p q hp hq => simpa only [map_add] using A.add hp hq
  | mul_X p j hp => simpa only [map_mul,aeval_X] using A.mul hp (hg j)

/-- Membership in the (e.g. holonomy) subfield generated by countably many
Borel-valued sections is Borel. -/
theorem adjoin_mem {J : Type*} [Countable J] {g : J → A.V} (hg : ∀ j, A.Section (g j))
    {u : A.V} (hu : A.Section u) : M fun w => u w ∈ IntermediateField.adjoin ℚ (Set.range fun j => g j w) := by
  have H := mex (fun p : Poly J => fun w => ∃ q : Poly J, u w = aeval (fun j => g j w) p / aeval (fun j => g j w) q)
    (fun p => mex _ (fun q => A.eq hu (A.div (A.mvPoly_at hg p) (A.mvPoly_at hg q))))
  exact H.congr (Set.ext (fun w => (IntermediateField.mem_adjoin_range_iff ℚ _ (u w)).symm))

/-- Countably generated subfields have a simultaneous measurable enumeration.
It is deliberately NOT assumed that these arbitrary index numbers are
preserved by reroots; invariant algebraic codes can then count ordered roots. -/
theorem enumerate_subfield {L : Type*} [Countable L] (u : L → A.V) (hu : ∀ l, A.Section (u l)) :
    ∃ a : ℕ → ∀ w, IntermediateField.adjoin ℚ (Set.range fun l => u l w),
      (∀ n, A.Section (fun w => (a n w : (A.D w).CoordField))) ∧ ∀ w, Function.Surjective (fun n => a n w) := by
  let r (c : Code L) (w : Ω) : (A.D w).CoordField := aeval (fun l => u l w) c.1 / aeval (fun l => u l w) c.2
  have hr (c : Code L) (w : Ω) : r c w ∈ IntermediateField.adjoin ℚ (Set.range fun l => u l w) :=
    (IntermediateField.mem_adjoin_range_iff ℚ _ _).mpr ⟨c.1,c.2,rfl⟩
  obtain ⟨b,hb⟩ := exists_surjective_nat (Code L)
  refine ⟨fun n w => ⟨r (b n) w,hr _ _⟩,fun n => A.div (A.mvPoly_at hu _) (A.mvPoly_at hu _),?_⟩
  intro w z
  obtain ⟨p,q,hpq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ _ _).mp z.property
  obtain ⟨i,hi⟩ := hb (p,q)
  refine ⟨i,Subtype.ext ?_⟩; change r (b i) w = (z : (A.D w).CoordField)
  rw [hi]; exact hpq.symm

private theorem algInt {K : Type*} [Field K] (a b : Algebra ℤ K) (x : K) :
    @IsIntegral ℤ K _ _ a x ↔ x ∈ @integralClosure ℤ K _ _ b := by
  have h : a = b := Subsingleton.elim _ _
  subst a; rfl

private theorem intSub {K L : Type*} [Field K] [Field L] (f : K →+* L) (y : K) :
    f y ∈ integralClosure ℤ L ↔ y ∈ integralClosure ℤ K :=
  isIntegral_algHom_iff f.toIntAlgHom f.injective

open scoped NumberField
/-- Actual membership in the ideal generated by a vector of integral field
sections. In particular this test can be used to canonically number primes. -/
theorem integerIdeal {J : Type*} [Fintype J] (b : ∀ w, 𝓞 (A.D w).CoordField)
    (g : J → ∀ w, 𝓞 (A.D w).CoordField)
    (hb : A.Section (fun w => (b w : (A.D w).CoordField)))
    (hg : ∀ j, A.Section (fun w => (g j w : (A.D w).CoordField))) :
    M fun w => b w ∈ Ideal.span (Set.range fun j => g j w) := by
  let P (w : Ω) (a : J → (A.D w).CoordField) :=
    (∀ j, IsIntegral ℤ (a j)) ∧ ∑ j, a j*(g j w : (A.D w).CoordField) = (b w : (A.D w).CoordField)
  have hP (f : J → A.V) (hf : ∀ j, A.Section (f j)) : M fun w => P w (fun j => f j w) := by
    apply MeasurableSet.inter
    · change MeasurableSet {w | ∀ j, IsIntegral ℤ (f j w)}
      rw [Set.ofPred_forall]; exact .iInter (fun j => A.integral (hf j))
    · exact A.eq (A.sum Finset.univ fun i _ => A.mul (hf i) (hg i)) hb
  apply (A.exists_tuple P hP).congr
  ext w; change (∃ a, P w a) ↔ b w ∈ Ideal.span _
  let φ : 𝓞 (A.D w).CoordField →+* (A.D w).CoordField := algebraMap _ _
  have I (x : (A.D w).CoordField) : IsIntegral ℤ x ↔ x ∈ @integralClosure ℤ _ _ _ (Ring.toIntAlgebra _) :=
    algInt (K := (A.D w).CoordField) _ _ x
  rw [Ideal.mem_span_range_iff_exists_fun]; constructor
  · rintro ⟨a,ha,hs⟩
    let c (j : J) : 𝓞 (A.D w).CoordField := ⟨a j,(I _).mp (ha j)⟩
    refine ⟨c,NumberField.RingOfIntegers.ext ?_⟩
    change φ (∑ j, c j * g j w) = φ (b w)
    rw [map_sum]; calc
      _ = ∑j, φ (c j)*φ (g j w) := Finset.sum_congr rfl (fun j _ => φ.map_mul ..)
      _ = _ := hs
  · rintro ⟨c,hc⟩
    refine ⟨fun j => φ (c j),?_,?_⟩
    · intro j; exact (I _).mpr (c j).property
    · change (∑ j, φ (c j)*φ (g j w)) = φ (b w)
      calc
        _ = ∑ j, φ (c j * g j w) := Finset.sum_congr rfl (fun j _ => (φ.map_mul ..).symm)
        _ = φ (∑ j, c j * g j w) := (map_sum ..).symm
        _ = _ := congrArg φ hc

/-- Version inside any Borel-enumerably generated subfield, in particular the
arithmetic field need NOT equal the whole primary coordinate field. -/
theorem subfieldIdeal {J L : Type*} [Fintype J] [Countable L] (u : L → A.V) (hu : ∀ l, A.Section (u l))
    (b : ∀ w, 𝓞 (IntermediateField.adjoin ℚ (Set.range fun l => u l w)))
    (g : J → ∀ w, 𝓞 (IntermediateField.adjoin ℚ (Set.range fun l => u l w)))
    (hb : A.Section (fun w => ((b w : IntermediateField.adjoin ℚ (Set.range fun l => u l w)) : (A.D w).CoordField)))
    (hg : ∀ j, A.Section (fun w => ((g j w : IntermediateField.adjoin ℚ (Set.range fun l => u l w)) : (A.D w).CoordField))) :
    M fun w => b w ∈ Ideal.span (Set.range fun j => g j w) := by
  let K (w : Ω) := IntermediateField.adjoin ℚ (Set.range fun l => u l w)
  let φ (w : Ω) : 𝓞 (K w) →+* (A.D w).CoordField := (algebraMap (K w) (A.D w).CoordField).comp (algebraMap (𝓞 (K w)) (K w))
  let P (w : Ω) (a : J → (A.D w).CoordField) :=
    (∀ j, a j ∈ K w ∧ IsIntegral ℤ (a j)) ∧ ∑ j, a j*φ w (g j w) = φ w (b w)
  have hP (f : J → A.V) (hf : ∀ j, A.Section (f j)) : M fun w => P w (fun j => f j w) := by
    apply MeasurableSet.inter
    · change MeasurableSet {w | ∀ j, f j w ∈ K w ∧ IsIntegral ℤ (f j w)}
      rw [Set.ofPred_forall]; exact .iInter (fun j => (A.adjoin_mem hu (hf j)).inter (A.integral (hf j)))
    · exact A.eq (A.sum Finset.univ fun i _ => A.mul (hf i) (hg i)) hb
  apply (A.exists_tuple P hP).congr; ext w
  change (∃ a, P w a) ↔ b w ∈ Ideal.span _
  have I (y : K w) : IsIntegral ℤ (y : (A.D w).CoordField) ↔ y ∈ @integralClosure ℤ (K w) _ _ (Ring.toIntAlgebra _) := by
    refine (algInt (K := (A.D w).CoordField) _ (Ring.toIntAlgebra _) (y : (A.D w).CoordField)).trans ?_
    exact intSub (algebraMap (K w) (A.D w).CoordField) y
  rw [Ideal.mem_span_range_iff_exists_fun]; constructor
  · rintro ⟨v,hv,hs⟩
    let c (j : J) : 𝓞 (K w) := ⟨⟨v j,(hv j).1⟩,(I ⟨v j,(hv j).1⟩).mp (hv j).2⟩
    refine ⟨c, ((algebraMap (K w) (A.D w).CoordField).injective.comp NumberField.RingOfIntegers.coe_injective) ?_⟩
    change φ w (∑ j, c j * g j w) = φ w (b w)
    rw [map_sum]; calc
      _ = ∑ j, φ w (c j) * φ w (g j w) := Finset.sum_congr rfl fun j _ => (φ w).map_mul ..
      _ = _ := hs
  · rintro ⟨c,hc⟩
    refine ⟨fun j => φ w (c j),fun j => ⟨(c j).val.property,(I _).mpr (c j).property⟩,?_⟩
    calc
      (∑ j, φ w (c j) * φ w (g j w)) = ∑ j, φ w (c j*g j w) := Finset.sum_congr rfl fun j _ => ((φ w).map_mul ..).symm
      _ = φ w (∑ j, c j*g j w) := (map_sum ..).symm
      _ = _ := congrArg (φ w) hc

end FieldFamily
end
end Erdos101.PrimaryType8
