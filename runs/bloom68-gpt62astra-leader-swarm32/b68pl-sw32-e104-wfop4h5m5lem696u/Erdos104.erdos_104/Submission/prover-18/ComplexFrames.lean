import Submission.GermWitness

/-! Plain polynomial diagrams in a tuple and its conjugates, interpreted over one and
two ultrapowers of `ℂ`. The two final affine complex frames are genuine ordinary complex
values, with unchanged static tuple and simultaneous separation for every moving test. -/

noncomputable section
namespace Erdos104.TwoFrames
open Filter Germ MvPolynomial ComplexConjugate
variable {I J σ κ R : Type*} [CommSemiring R]

theorem Recipe.polynomial (U : Ultrafilter I) (V : Ultrafilter J)
    (t : κ→Recipe σ R) (p : MvPolynomial κ R) :
    ∃ e : Recipe σ R,
      (∀ x, e.val x = eval (fun j ↦ (t j).val x) p) ∧
      (∀ y, (e.up U).val y = eval₂Hom (const U R) (fun j ↦ ((t j).up U).val y) p) ∧
      (∀ z, ((e.up U).up V).val z = eval₂Hom ((const V _).comp (const U R)) (fun j ↦ (((t j).up U).up V).val z) p) := by
  induction p using induction_on with
  | C a =>
    refine ⟨.literal a,?_,?_,?_⟩ <;> intro x <;> simp only [eval_C,eval₂Hom_C] <;> rfl
  | add p q ip iq =>
    obtain ⟨e,ea,eb,ec⟩ := ip; obtain ⟨f,fa,fb,fc⟩ := iq
    refine ⟨.binary (·+·) e f,?_,?_,?_⟩ <;> intro x <;> rw [map_add]
    · exact congrArg₂ (·+·) (ea x) (fa x)
    · exact congrArg₂ (·+·) (eb x) (fb x)
    · exact congrArg₂ (·+·) (ec x) (fc x)
  | mul_X p j ip =>
    obtain ⟨e,ea,eb,ec⟩ := ip
    refine ⟨.binary (·*·) e (t j),?_,?_,?_⟩ <;> intro x <;> simp only [map_mul,eval_X,eval₂Hom_X']
    · exact congrArg₂ (·*·) (ea x) rfl
    · exact congrArg₂ (·*·) (eb x) rfl
    · exact congrArg₂ (·*·) (ec x) rfl

/-- First half of the polynomial variables are ordinary coordinates, second half are their
actual conjugates, evaluated pointwise at each of the two germ levels. -/
def starCoords {A : Type*} (bar : A→A) (x : σ→A) : σ⊕σ→A := Sum.elim x (bar ∘ x)

def starRecipe (σ : Type*) : σ⊕σ → Recipe σ ℂ :=
  Sum.elim Recipe.var (fun i ↦ .unary conj (.var i))

private theorem eval_star (x : σ→ℂ) :
    (fun j ↦ (starRecipe σ j).val x) = starCoords conj x := by funext j; cases j <;> rfl

private theorem eval_star₂ (U : Ultrafilter I) (V : Ultrafilter J) (x : σ→F V (F U ℂ)) :
    (fun j ↦ (((starRecipe σ j).up U).up V).val x) = starCoords (Germ.map (Germ.map conj (l:=(U:Filter I)))) x := by
  funext j; cases j <;> rfl

local notation "polys" A:arg => MvPolynomial (A⊕A) ℂ

/-- Evaluate a complex polynomial in a static+moving tuple and its conjugates in the
actual doubly-iterated germ field. -/
def complexEval {α β : Type*} (U : Ultrafilter I) (V : Ultrafilter J) (c : α→F U ℂ) (x : β→F V (F U ℂ)) :
    polys (α⊕β) →+* F V (F U ℂ) :=
  eval₂Hom ((const V _).comp (const U ℂ)) (starCoords (Germ.map (Germ.map (l:=(U:Filter I)) conj))
    (Sum.elim (fun a ↦ Germ.const (l:=(V:Filter J)) (c a)) x))

/-- Simultaneously preserve actual conjugation and all zero/nonzero constraints on a finite
array. In addition every tagged polynomial computed on the row changes its value when its
generic value was not diagonal. This permits separation of squares of moving positions. -/
theorem complex_frames {α β Q γ : Type*} [Finite Q] [Finite γ] (U : Ultrafilter I) (V : Ultrafilter J)
    (p : Q→polys (α⊕β)) (zero : Q→Prop) (tag : γ→polys (α⊕β)) (c : α→F U ℂ) (x : β→F V (F U ℂ))
    (h : ∀ q, complexEval U V c x (p q)=0 ↔ zero q)
    (moves : ∀ q r, complexEval U V c x (tag q) ≠ Germ.const (l:=(V:Filter J)) r) :
    ∃ (c₀ : α→ℂ) (a b : β→ℂ),
      (∀ q, eval (starCoords conj (Sum.elim c₀ a)) (p q)=0 ↔ zero q) ∧
      (∀ q, eval (starCoords conj (Sum.elim c₀ b)) (p q)=0 ↔ zero q) ∧
      ∀ q, eval (starCoords conj (Sum.elim c₀ a)) (tag q) ≠ eval (starCoords conj (Sum.elim c₀ b)) (tag q) := by
  choose eqn h0 h1 h2 using fun q ↦ Recipe.polynomial U V (starRecipe (α⊕β)) (p q)
  choose g g0 g1 g2 using fun q ↦ Recipe.polynomial U V (starRecipe (α⊕β)) (tag q)
  let D : Tests (α⊕β) ℂ Q := ⟨eqn,fun _ ↦ .literal 0,zero⟩
  have hs : ((D.up U).up V).sat (Sum.elim (fun a ↦ Germ.const (c a)) x) := by
    intro q
    change (((eqn q).up U).up V).val _ = (0 : F V (F U ℂ)) ↔ zero q
    rw [h2,eval_star₂]; exact h q
  have hn (q : γ) (r : F U ℂ) : (((g q).up U).up V).val (Sum.elim (fun a ↦ Germ.const (c a)) x) ≠ Germ.const r := by
    rw [g2,eval_star₂]; exact moves q r
  obtain ⟨c₀,a,b,ha,hb,ht⟩ := D.frames_separating U V c x hs g hn
  have conv {s : (α⊕β)→ℂ} (hs : D.sat s) (q : Q) : eval (starCoords conj s) (p q)=0 ↔ zero q := by
    rw [←eval_star,←h0 q]; exact hs q
  refine ⟨c₀,a,b,conv ha,conv hb,?_⟩
  simpa only [g0,eval_star] using ht

end Erdos104.TwoFrames
