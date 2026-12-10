import Submission.ComplexFrames
import Submission.RealLifts

/-! A finite set of actual tests for two ordinary frames of a marked cube of unit-circle
flips with static midpoint. The tests carry the coordinate equality pattern, not only its
number of distinct sites. -/

noncomputable section
namespace Erdos104.CubeTests
open Filter Germ TwoFrames QuarticCarrier Complex ComplexConjugate Matrix MvPolynomial
open scoped Matrix

abbrev AVar (J : Type*) (m : ℕ) := J ⊕ Fin 3 × Fin m × Fin m
abbrev BVar (J : Type*) := Fin 3 × J
abbrev Vars (J : Type*) (m : ℕ) := AVar J m ⊕ BVar J

/-- Slot 0 is the static site; slots 1,2 are moving sites and slot 3 is the actual center. -/
def slot {J : Type*} {m : ℕ} (i : Fin 4) (e : J) : Vars J m :=
  ![.inl (.inl e),.inr (0,e),.inr (1,e),.inr (2,e)] i

def cf {J : Type*} {m : ℕ} (r : Fin 3) (a b : Fin m) : Vars J m := .inl (.inr (r,a,b))

def site {J : Type*} {m : ℕ} (i : Fin 3) (e : J) : Vars J m := slot i.castSucc e

structure Values (J : Type*) (m : ℕ) (R : Type*) where
  static : AVar J m → R
  moving : BVar J → R

def Values.get {J R : Type*} {m : ℕ} (v : Values J m R) : Vars J m → R := Sum.elim v.static v.moving

def Values.z {J R : Type*} {m : ℕ} (v : Values J m R) (i : Fin 3) (e : J) := v.get (site i e)
def Values.center {J R : Type*} {m : ℕ} (v : Values J m R) (e : J) := v.get (slot 3 e)
def Values.d {J R : Type*} {m : ℕ} (v : Values J m R) (r : Fin 3) (a b : Fin m) := v.get (cf r a b)

variable {J : Type*} {m : ℕ} {R : Type*} [Field R]

/-- Four norm identities, proper lifted triples and bounded nonzero unary carrier
polynomials. The slots refer to positions translated by the common midpoint. -/
structure Admissible (bar : R→R) (v : Values J m R) : Prop where
  unit : ∀ e r, (v.z r e-v.center e)*(bar (v.z r e)-bar (v.center e))=1
  fourth : ∀ e, (v.z 0 e+v.z 1 e+v.z 2 e-v.center e)*
    (bar (v.z 0 e)+bar (v.z 1 e)+bar (v.z 2 e)-bar (v.center e))=1
  proper : ∀ e, Function.Injective (fun i ↦ v.z i e^2)
  nonzero : ∀ r, ∃ a b, v.d r a b≠0
  zero : ∀ r e, evalTable (v.d r) (v.z r e) (bar (v.z r e))=0

inductive Query (J : Type*) (m : ℕ)
  | unit (e : J) (r : Fin 3)
  | fourth (e : J)
  | proper (e : J) (r s : Fin 3)
  | coeff (r : Fin 3) (a b : Fin m)
  | curve (e : J) (r : Fin 3)
  | eqSlot (e f : J) (r s : Fin 4)
  deriving Fintype

local notation "P" => MvPolynomial (Vars J m ⊕ Vars J m) ℂ
private def direct (a : Vars J m) : P := X (.inl a)
private def opposite (a : Vars J m) : P := X (.inr a)

private def scalar (bar : R→R) (v : Values J m R) : Query J m → R
  | .unit e r => (v.z r e-v.center e)*(bar (v.z r e)-bar (v.center e))-1
  | .fourth e => (v.z 0 e+v.z 1 e+v.z 2 e-v.center e)*(bar (v.z 0 e)+bar (v.z 1 e)+bar (v.z 2 e)-bar (v.center e))-1
  | .proper e r s => v.z r e^2-v.z s e^2
  | .coeff r a b => v.d r a b
  | .curve e r => evalTable (v.d r) (v.z r e) (bar (v.z r e))
  | .eqSlot e f r s => v.get (slot r e)-v.get (slot s f)

private def test : Query J m → P
  | .unit e r => (direct (site r e)-direct (slot 3 e))*(opposite (site r e)-opposite (slot 3 e))-1
  | .fourth e =>
    (direct (site 0 e)+direct (site 1 e)+direct (site 2 e)-direct (slot 3 e))*
    (opposite (site 0 e)+opposite (site 1 e)+opposite (site 2 e)-opposite (slot 3 e))-1
  | .proper e r s => (direct (site r e))^2-(direct (site s e))^2
  | .coeff r a b => direct (cf r a b)
  | .curve e r => evalTable (fun a b ↦ direct (cf r a b)) (direct (site r e)) (opposite (site r e))
  | .eqSlot e f r s => direct (slot r e)-direct (slot s f)

private theorem test_ev (bar : R→R) (φ : ℂ→+*R) (v : Values J m R) (q : Query J m) :
    eval₂Hom φ (starCoords bar v.get) (test q) = scalar bar v q := by
  cases q <;> simp only [test,scalar,evalTable, map_sum,map_sub,map_add,map_mul,map_pow,map_one,direct,opposite,eval₂Hom_X',
    starCoords,Sum.elim_inl,Sum.elim_inr,Function.comp_apply, Values.z,Values.center,Values.d]

/-- Transfer both admissibility and all label equalities from truth values of this finite
list. Works over any two fields, with no given map between them. -/
private theorem of_signature {K : Type*} [Field K] (bar : R→R) (bb : K→K)
    {v : Values J m R} {w : Values J m K} (H : Admissible bar v)
    (h : ∀ q, scalar bb w q=0 ↔ scalar bar v q=0) : Admissible bb w ∧
    ∀ r s e f, w.get (slot r e)=w.get (slot s f) ↔ v.get (slot r e)=v.get (slot s f) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩, ?_⟩
  · exact fun e r ↦ sub_eq_zero.mp ((h (.unit e r)).mpr (sub_eq_zero.mpr (H.unit e r)))
  · exact fun e ↦ sub_eq_zero.mp ((h (.fourth e)).mpr (sub_eq_zero.mpr (H.fourth e)))
  · exact fun e i j he ↦ H.proper e (sub_eq_zero.mp ((h (.proper e i j)).mp (sub_eq_zero.mpr he)))
  · intro r; obtain ⟨a,b,hab⟩ := H.nonzero r
    exact ⟨a,b,fun hz ↦ hab ((h (.coeff r a b)).mp hz)⟩
  · exact fun r e ↦ (h (.curve e r)).mpr (H.zero r e)
  · exact fun r s e f ↦ sub_eq_zero.symm.trans ((h (.eqSlot e f r s)).trans sub_eq_zero)

variable {I H : Type*} (U : Ultrafilter I) (V : Ultrafilter H)

abbrev kC := F U ℂ
abbrev LC := F V (kC U)
def bar : LC U V → LC U V := Germ.map (Germ.map (l:=(U:Filter I)) conj)

structure Model (J : Type*) (m : ℕ) where
  fixed : AVar J m → kC U
  dynamic : BVar J → LC U V

def Model.v (M : Model U V J m) : Values J m (LC U V) := ⟨Germ.const ∘ M.fixed,M.dynamic⟩

/-- Package parameters in the geometric ordering of rows. -/
def Model.ofRecords (a : J→kC U) (b c q : J→LC U V) (d : Fin 3→Fin m→Fin m→kC U) : Model U V J m where
  fixed := Sum.elim a (fun x ↦ d x.1 x.2.1 x.2.2)
  dynamic := fun x ↦ ![b x.2,c x.2,q x.2] x.1

@[simp] theorem records_zero (a : J→kC U) (b c q : J→LC U V) (d : Fin 3→Fin m→Fin m→kC U) (e : J) :
    ((Model.ofRecords U V a b c q d).v U V).z 0 e=Germ.const (a e) := rfl
@[simp] theorem records_one (a : J→kC U) (b c q : J→LC U V) (d : Fin 3→Fin m→Fin m→kC U) (e : J) :
    ((Model.ofRecords U V a b c q d).v U V).z 1 e=b e := rfl
@[simp] theorem records_two (a : J→kC U) (b c q : J→LC U V) (d : Fin 3→Fin m→Fin m→kC U) (e : J) :
    ((Model.ofRecords U V a b c q d).v U V).z 2 e=c e := rfl
@[simp] theorem records_center (a : J→kC U) (b c q : J→LC U V) (d : Fin 3→Fin m→Fin m→kC U) (e : J) :
    ((Model.ofRecords U V a b c q d).v U V).center e=q e := rfl
@[simp] theorem records_coeff (a : J→kC U) (b c q : J→LC U V) (d : Fin 3→Fin m→Fin m→kC U) (r i j) :
    ((Model.ofRecords U V a b c q d).v U V).d r i j=Germ.const (d r i j) := rfl

set_option maxHeartbeats 500000 in
/-- Two genuine ordinary complex rows, with the retained labels, center identities and
carrier coefficients common as appropriate. A chosen list of lifted records (for example
all B sites) can be required to move between the frames. -/
theorem two_rows [Fintype J] {ν : Type*} [Finite ν] (g : ν→Vars J m)
    (M : Model U V J m) (hM : Admissible (bar U V) (M.v U V))
    (moving : ∀ i (r : kC U), (M.v U V).get (g i)^2 ≠ Germ.const r) :
    ∃ (a b : Values J m ℂ), a.static=b.static ∧ Admissible conj a ∧ Admissible conj b ∧
      (∀ w ∈ [a,b], ∀ i j e f, w.get (slot i e)=w.get (slot j f) ↔ (M.v U V).get (slot i e)=(M.v U V).get (slot j f)) ∧
      ∀ i, a.get (g i)^2 ≠ b.get (g i)^2 := by
  let zero (q : Query J m) := scalar (bar U V) (M.v U V) q=0
  have test₀ (q : Query J m) : complexEval U V M.fixed M.dynamic (test q)=0 ↔ zero q := by
    change eval₂Hom _ (starCoords _ (M.v U V).get) (test q)=0 ↔ _
    rw [test_ev]; exact Iff.rfl
  let tag (i : ν) := (direct (g i))^2
  have move₀ (i) (r : kC U) : complexEval U V M.fixed M.dynamic (tag i) ≠ Germ.const r := by
    simp only [complexEval,tag,direct,map_pow,eval₂Hom_X',starCoords,Sum.elim_inl]; exact moving i r
  obtain ⟨c,x,y,hx,hy,sep⟩ := complex_frames U V test zero tag M.fixed M.dynamic test₀ move₀
  have prop (u : BVar J→ℂ) (h : ∀ q, eval (starCoords conj (Sum.elim c u)) (test q)=0 ↔ zero q) :=
    of_signature (bar U V) conj (w:=⟨c,u⟩) hM (fun q ↦ by
      rw [← test_ev conj (RingHom.id ℂ) (⟨c,u⟩ : Values J m ℂ) q]; exact h q)
  obtain ⟨ax,eax⟩ := prop x hx; obtain ⟨ay,eay⟩ := prop y hy
  refine ⟨⟨c,x⟩,⟨c,y⟩,rfl,ax,ay,?_,?_⟩
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact eax
    · exact eay
  · simp only [tag, direct,map_pow,eval_X,starCoords,Sum.elim_inl] at sep; exact sep

end Erdos104.CubeTests
