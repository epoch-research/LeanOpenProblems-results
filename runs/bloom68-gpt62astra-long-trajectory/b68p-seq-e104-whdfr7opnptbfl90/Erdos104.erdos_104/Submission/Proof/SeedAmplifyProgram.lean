import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Rational trees on real Cartesian coordinates. The chart menu is fixed before
any table is supplied. Reciprocals have an explicit domain test. -/
namespace SeedAmplify
noncomputable section
open Finset MvPolynomial
open scoped Classical

inductive Expr (ι : Type*) where
  | var : ι → Expr ι
  | lit : ℚ → Expr ι
  | add : Expr ι → Expr ι → Expr ι
  | mul : Expr ι → Expr ι → Expr ι
  | inv : Expr ι → Expr ι

namespace Expr
variable {ι κ : Type*}

def size : Expr ι → ℕ
  | var _ | lit _ => 1
  | add a b | mul a b => size a + size b + 1
  | inv a => size a + 1

def value (v : ι → ℝ) : Expr ι → ℝ
  | var i => v i
  | lit q => q
  | add a b => value v a + value v b
  | mul a b => value v a * value v b
  | inv a => (value v a)⁻¹

def Defined (v : ι → ℝ) : Expr ι → Prop
  | var _ | lit _ => True
  | add a b | mul a b => Defined v a ∧ Defined v b
  | inv a => Defined v a ∧ value v a ≠ 0

def subst (f : ι → Expr κ) : Expr ι → Expr κ
  | var i => f i
  | lit q => lit q
  | add a b => add (subst f a) (subst f b)
  | mul a b => mul (subst f a) (subst f b)
  | inv a => inv (subst f a)

@[simp] theorem value_subst (e : Expr ι) (f : ι → Expr κ) (v : κ → ℝ) :
    (e.subst f).value v = e.value (fun i => (f i).value v) := by
  induction e <;> simp [subst,value, *]

theorem defined_subst (e : Expr ι) (f : ι → Expr κ) (v : κ → ℝ)
    (hf : ∀ i, (f i).Defined v) (he : e.Defined (fun i => (f i).value v)) :
    (e.subst f).Defined v := by
  induction e <;> simp_all [Defined,subst]

theorem size_subst (e : Expr ι) (f : ι → Expr κ) {B : ℕ} (hB : 1 ≤ B)
    (h : ∀ i, (f i).size ≤ B) : (e.subst f).size ≤ e.size * B := by
  induction e <;> simp_all [size,subst,add_mul] <;> omega

/-- Unreduced fraction: no specialization or cancellation in an input field is
being used to measure the degree. -/
def fraction : Expr ι → MvPolynomial ι ℚ × MvPolynomial ι ℚ
  | var i => (X i,1)
  | lit q => (C q,1)
  | add a b => (a.fraction.1*b.fraction.2+b.fraction.1*a.fraction.2,a.fraction.2*b.fraction.2)
  | mul a b => (a.fraction.1*b.fraction.1,a.fraction.2*b.fraction.2)
  | inv a => (a.fraction.2,a.fraction.1)

theorem degree_bound (e : Expr ι) : e.fraction.1.totalDegree ≤ e.size ∧
    e.fraction.2.totalDegree ≤ e.size := by
  induction e with
  | var i => simp [fraction,size]
  | lit q => simp [fraction,size]
  | inv a ih => simp only [fraction,size]; omega
  | mul a b ha hb =>
    exact ⟨(totalDegree_mul ..).trans (by dsimp [size]; omega),
      (totalDegree_mul ..).trans (by dsimp [size]; omega)⟩
  | add a b ha hb =>
    exact ⟨(totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by dsimp [size]; omega))
      ((totalDegree_mul ..).trans (by dsimp [size]; omega))),
      (totalDegree_mul ..).trans (by dsimp [size]; omega)⟩

def readPoly (v : ι → ℝ) := eval₂Hom (Rat.castHom ℝ) v

theorem fraction_spec (v : ι → ℝ) (e : Expr ι) (he : e.Defined v) :
    readPoly v e.fraction.2 ≠ 0 ∧
    readPoly v e.fraction.1 = e.value v * readPoly v e.fraction.2 := by
  induction e with
  | var i => simp [fraction,readPoly,value]
  | lit q => simp [fraction,readPoly,value]
  | inv a ih =>
    obtain ⟨hn,ha⟩ := ih he.1
    exact ⟨ha ▸ mul_ne_zero he.2 hn, by simp [fraction,value,ha,he.2]⟩
  | add a b ia ib =>
    obtain ⟨na,ea⟩ := ia he.1; obtain ⟨nb,eb⟩ := ib he.2
    simp only [fraction,value,map_mul,map_add,ea,eb,ne_eq,mul_eq_zero,na,nb,or_self,not_false_eq_true,true_and]; ring
  | mul a b ia ib =>
    obtain ⟨na,ea⟩ := ia he.1; obtain ⟨nb,eb⟩ := ib he.2
    simp only [fraction,value,map_mul,ea,eb,ne_eq,mul_eq_zero,na,nb,or_self,not_false_eq_true,true_and]; ring

end Expr

abbrev Chart := Bool → Expr (Fin 6 × Bool)
abbrev Menu := Finset Chart

def xy (z : ℂ) : Bool → ℝ | false => z.re | true => z.im

def Maps (g : Chart) (v : Fin 6 → ℂ) (z : ℂ) : Prop :=
  ∀ c, (g c).Defined (fun i => xy (v i.1) i.2) ∧ (g c).value (fun i => xy (v i.1) i.2) = xy z c

def format (G : Menu) : ℕ := 1 + G.sup (fun g => max (g true).size (g false).size)

theorem size_chart {G : Menu} {g : Chart} (hg : g ∈ G) (c : Bool) : (g c).size ≤ format G := by
  have h := le_sup (f := fun g : Chart => max (g true).size (g false).size) hg
  cases c <;> dsimp [format] <;> omega

end
end SeedAmplify
