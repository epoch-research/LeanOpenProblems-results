import Submission.RealCurve2
import Submission.SmallChart13
import Submission.TauCeti.FieldTheory.FunctionField.Place.Existence


namespace Erdos101.CurveChange13
open TauCeti


theorem fixed_test {E:Type*} [Field E] [CharZero E] [Algebra.EssFiniteType ℚ E] (ι:E→+*ℝ) :
    ∃ (k:IntermediateField ℚ ℝ) (F:IntermediateField k ℝ) (φ:E→+*F),
      (∀ x:E, (φ x:ℝ)=ι x) ∧ Countable k ∧ IsRealClosed k ∧ IsIntegrallyClosedIn k F ∧
      IsFunctionField k F ∧ Nonempty (Place k F) ∧ ∀ x:E, Transcendental ℚ x → Transcendental k (φ x) := by
  let a := ι.toRatAlgHom
  let _ : Algebra.EssFiniteType ℚ a.fieldRange :=
    Algebra.EssFiniteType.of_surjective a.equivFieldRange.toAlgHom a.equivFieldRange.surjective
  obtain ⟨k,F,hc,hr,hex,hm,hF,excl⟩ := RealCurve.real_function_field a.fieldRange
  have hmem (x:E) : ι x ∈ a.fieldRange := ⟨x,rfl⟩
  let φ := ι.codRestrict F (fun x => hm _ (hmem x))
  refine ⟨k,F,φ,fun _ => rfl,hc,hr,hex,hF,Place.nonempty hF,?_⟩
  intro x hx hbad
  obtain ⟨c,hc⟩ := (isIntegrallyClosedIn_iff.mp hex).2 hbad.isIntegral
  have heq : (c:ℝ) = ι x := congrArg ((↑):F→ℝ) hc
  have hk : ι x∈k := heq ▸ c.2
  obtain ⟨f,hfn,hf⟩ := excl _ (hmem x) hk
  apply hx
  refine ⟨f,hfn, a.injective ?_⟩
  change a (Polynomial.aeval x f)=a 0
  rw [map_zero,← Polynomial.aeval_algHom_apply a x f]
  exact hf

end Erdos101.CurveChange13

namespace Erdos101.CurveChange13
open FourLift
variable {E F I ι κ ρ : Type*} [Field E] [Field F]


private theorem retract_coeff (φ:E→+*F) :
    ∃ g:F→E, (∀ x:E, g (φ x)=x) ∧ (∀ x y:F, g (x+y)=g x+g y) ∧
      ∀ (x:E) (c:F), g (c*φ x)=g c*x := by
  let _ := φ.toAlgebra
  let a := Algebra.linearMap E F
  obtain ⟨g,hg⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr φ.injective)
  refine ⟨g,LinearMap.congr_fun hg, g.map_add,?_⟩
  intro x c
  change g (c * algebraMap E F x) = g c * x
  rw [mul_comm c, ← Algebra.smul_def, map_smul,smul_eq_mul,mul_comm]

abbrev push (φ:E→+*F) (x:I→E) := φ ∘ x


theorem scalar_secant (φ:E→+*F) (p s t:I→E) :
    push φ p ∈ Submodule.span F {push φ s,push φ t} ↔ p∈Submodule.span E {s,t} := by
  simp only [Submodule.mem_span_pair]; constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨g,inv,add,mul⟩ := retract_coeff φ
    refine ⟨g a,g b,funext (fun i => ?_)⟩
    have hh := congrArg g (congrFun h i)
    change g (a*φ (s i)+b*φ (t i)) = g (φ (p i)) at hh
    rwa [add,mul,mul,inv] at hh
  · rintro ⟨a,b,rfl⟩
    exact ⟨φ a,φ b,funext (fun i => by change φ a * φ (s i) + φ b * φ (t i) = φ (a*s i+b*t i); simp)⟩


def mapWeb (φ:E→+*F) (W:Web E κ ρ) : Web F κ ρ :=
  ⟨W.x,W.distinct,W.linear,fun e σ => φ (W.a e σ),fun e σ => φ (W.b e σ)⟩

variable [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]

omit [Fintype κ] [Fintype ρ] [DecidableEq ρ] in

theorem map_actual {W:Web E κ ρ} {p:κ→I→E} (φ:E→+*F) (geom:Web.Actual (W:=W) p) :
    Web.Actual (W:=mapWeb φ W) (fun i => push φ (p i)) := by
  obtain ⟨g,hg,_,hgm⟩ := retract_coeff φ
  constructor
  · intro e σ
    ext i
    have hh := congrArg φ (congrFun (geom.models e σ) i)
    simpa only [mapWeb,push,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_add] using hh
  · intro x h; apply geom.nonzero x
    ext i
    exact φ.injective ((congrFun h i).trans φ.map_zero.symm)
  · intro x y hxy a h
    apply geom.apart x y hxy (g a)
    ext i
    have eq := congrArg g (congrFun h i)
    change g (φ (p x i))=g (a * φ (p y i)) at eq
    rwa [hg,hgm] at eq
  · intro e i j hij x a b h
    have hh : push φ (p x) ∈ Submodule.span F {push φ (p (W.x e i)),push φ (p (W.x e j))} :=
      Submodule.mem_span_pair.mpr ⟨a,b,h.symm⟩
    obtain ⟨a',b',h'⟩ := Submodule.mem_span_pair.mp ((scalar_secant ..).mp hh)
    exact geom.secant e i j hij x a' b' h'.symm

omit [DecidableEq κ] [DecidableEq ρ] [Fintype ρ] in
open scoped Classical in

theorem map_cap (φ:E→+*F) (p:κ→I→E) (x y:κ) :
    (Finset.univ.filter (fun z => push φ (p z)∈Submodule.span F {push φ (p x),push φ (p y)})).card =
    (Finset.univ.filter (fun z => p z ∈ Submodule.span E {p x,p y})).card := by
  classical
  simp_rw [scalar_secant]

omit [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] in

theorem mapped_word (φ:E→+*F) (W:Web E κ ρ) (steps:Finset ι) (idx:ι→ρ) (σ:ι→Perm) (β:ι→Bool) :
    (∏ j∈steps, if β j then (mapWeb φ W).b (idx j) (σ j) else (mapWeb φ W).a (idx j) (σ j)) =
    φ (∏ j∈steps, if β j then W.b (idx j) (σ j) else W.a (idx j) (σ j)) := by
  rw [map_prod]; apply Finset.prod_congr rfl
  intro j _; cases β j <;> rfl

end Erdos101.CurveChange13

namespace Erdos101.CurveChange13
open TauCeti FourLift
variable {E:Type*} [Field E] [CharZero E]


structure Test (ι:E→+*ℝ) where
  k : IntermediateField ℚ ℝ
  F : IntermediateField k ℝ
  φ : E→+*F
  real_eq : ∀ x, (φ x:ℝ)=ι x
  small : Countable k
  realClosed : IsRealClosed k
  exactConstants : IsIntegrallyClosedIn k F
  hF : IsFunctionField k F
  O : Place k F
  t : F
  param : Transcendental k t
  nonconstant : ∀ x:E, Transcendental ℚ x → Transcendental k (φ x)

theorem test_exists [Algebra.EssFiniteType ℚ E] (ι:E→+*ℝ) : Nonempty (Test ι) := by
  obtain ⟨k,F,φ,he,hc,hr,hx,hF,⟨O⟩,ht⟩ := fixed_test ι
  obtain ⟨t,hp⟩ := hF.exists_transcendental
  exact ⟨⟨k,F,φ,he,hc,hr,hx,hF,O,t,hp,ht⟩⟩

namespace Test
variable {ι:E→+*ℝ} (T:Test ι) {κ ρ J:Type*}


@[instance_reducible] noncomputable def complexConstants : Algebra T.k ℂ :=
  (Complex.ofRealHom.comp T.k.val.toRingHom).toAlgebra

theorem word_nonconstant (W:Web E κ ρ) (steps:Finset J) (idx:J→ρ) (σ:J→Perm) (β:J→Bool)
    (h:Transcendental ℚ (∏ j∈steps, if β j then W.b (idx j) (σ j) else W.a (idx j) (σ j))) :
    Transcendental T.k (∏ j∈steps, if β j then (mapWeb T.φ W).b (idx j) (σ j) else (mapWeb T.φ W).a (idx j) (σ j)) := by
  rw [mapped_word]; exact T.nonconstant _ h

end Test
end Erdos101.CurveChange13





