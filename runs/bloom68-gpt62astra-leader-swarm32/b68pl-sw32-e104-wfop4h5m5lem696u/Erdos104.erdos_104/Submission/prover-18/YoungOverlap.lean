import FormalConjecturesUtil

/-! # Near-saturation of a three-way geometric-mean overlap

A dimension-free deficit-to-total-variation bound for three subprobabilities.
The overlap weight need only satisfy the cubed inequality, allowing discounted true
mark masses in place of fractional powers. The ambient and actually occurring role
pairs can differ: `extract_actual` gives a large true child from a large ambient atom.
-/
namespace Erdos104.YoungOverlap
open Finset
private lemma amgm {a b c w : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hw : w^3≤a*b*c) :
    3*w≤a+b+c := by
  have ord (x y z : ℝ) (hx : 0≤x) (h₁ : x≤y) (h₂ : y≤z) : 27*(x*y*z)≤(x+y+z)^3 := by
    have e : (x+y+z)^3-27*(x*y*z) = 9*x*((y-x)^2+(y-x)*(z-y)+(z-y)^2)+(2*(y-x)+(z-y))^3 := by ring
    have _ := sub_nonneg.mpr h₁; have _ := sub_nonneg.mpr h₂
    exact sub_nonneg.mp (e.ge.trans' (by positivity))
  apply (show Odd 3 by decide).pow_le_pow.mp
  rcases le_total a b with h|h <;> rcases le_total b c with k|k <;> rcases le_total a c with l|l
    <;> first
      | nlinarith only [hw,ord a b c ha h k]
      | nlinarith only [hw,ord b a c hb h l]
      | nlinarith only [hw,ord a c b ha l k]
      | nlinarith only [hw,ord b c a hb k l]
      | nlinarith only [hw,ord c a b hc l h]
      | nlinarith only [hw,ord c b a hc k h]


structure Pattern {I : Type*} (S : Finset I) where
  a : I → ℝ
  b : I → ℝ
  c : I → ℝ
  w : I → ℝ
  a0 : ∀i∈S,0≤a i
  b0 : ∀i∈S,0≤b i
  c0 : ∀i∈S,0≤c i
  sub_a : ∑i∈S,a i≤1
  sub_b : ∑i∈S,b i≤1
  sub_c : ∑i∈S,c i≤1
  cube : ∀i∈S,(w i)^3≤a i*b i*c i

namespace Pattern
variable {I : Type*} {S : Finset I} (P : Pattern S)

def rot : Pattern S := {
  a:=P.b,b:=P.c,c:=P.a,w:=P.w,
  a0:=P.b0,b0:=P.c0,c0:=P.a0,sub_a:=P.sub_b,sub_b:=P.sub_c,sub_c:=P.sub_a,
  cube:=fun i hi => (P.cube i hi).trans_eq (by ring) }

def gap (i : I) := P.a i+P.b i+P.c i-3*P.w i

lemma gap0 (i : I) (hi : i∈S) : 0≤P.gap i :=
  sub_nonneg.mpr (amgm (P.a0 i hi) (P.b0 i hi) (P.c0 i hi) (P.cube i hi))

lemma total_gap {κ : ℝ} (tight : 1-κ≤∑i∈S,P.w i) : ∑i∈S,P.gap i ≤ 3*κ := by
  simp only [gap,sum_sub_distrib,sum_add_distrib,←mul_sum]; linarith [P.sub_a,P.sub_b,P.sub_c]

theorem marginals {κ : ℝ} (tight : 1-κ≤∑i∈S,P.w i) :
    1-3*κ≤∑i∈S,P.a i ∧ 1-3*κ≤∑i∈S,P.b i ∧ 1-3*κ≤∑i∈S,P.c i := by
  have G := sum_nonneg P.gap0
  simp only [gap,sum_sub_distrib,sum_add_distrib,←mul_sum] at G
  exact ⟨by linarith [P.sub_b,P.sub_c],by linarith [P.sub_a,P.sub_c],by linarith [P.sub_a,P.sub_b]⟩

lemma pointwise (i : I) (hi : i∈S) : |P.a i-P.b i|^2 ≤ (2*(P.a i+P.b i))*P.gap i := by
  let a := P.a i; let b := P.b i; let c := P.c i; let w := P.w i
  have ha : 0≤a := P.a0 i hi; have hb : 0≤b := P.b0 i hi; have hc : 0≤c := P.c0 i hi
  let t := Real.sqrt (a*b)
  have hq : t^2=a*b := Real.sq_sqrt (by positivity)
  have ht : 0≤t := Real.sqrt_nonneg _
  have G : 3*w≤t+t+c := amgm ht ht hc ((P.cube i hi).trans_eq (by change (a*b)*c=t*t*c; rw [←sq,hq]))
  change |a-b|^2 ≤ 2*(a+b)*(a+b+c-3*w)
  calc
    _ = (a-b)^2 := sq_abs _
    _ ≤ 2*(a+b)*(a+b-2*t) := by nlinarith only [sq_nonneg (a+b-2*t),hq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [G]) (by positivity)

/-- Total variation has squared size at most twelve times the normalized deficit. -/
theorem tv_sq {κ : ℝ} (tight : 1-κ≤∑i∈S,P.w i) : (∑i∈S,|P.a i-P.b i|)^2 ≤ 12*κ := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S (f:=fun i=>2*(P.a i+P.b i))
    (fun i hi => mul_nonneg (by norm_num) (add_nonneg (P.a0 i hi) (P.b0 i hi))) P.gap0 P.pointwise
  have t : ∑i∈S,2*(P.a i+P.b i) ≤ 4 := by rw [←mul_sum,sum_add_distrib]; linarith [P.sub_a,P.sub_b]
  calc
    _ ≤ _ := h
    _ ≤ 4*(3*κ) := mul_le_mul t (P.total_gap tight) (sum_nonneg P.gap0) (by norm_num)
    _ = _ := by ring

/-- Passing from actual fractions to larger ambient pair weights does not spend more
than the ambient marginal's deficit at *any individual position* or subset. -/
lemma missing {r e : I→ℝ} {κ : ℝ} (h : ∀i∈S, r i≤e i) (b : ∑i∈S,e i ≤ 1)
    (a : 1-3*κ≤∑i∈S,r i) (p : I) (hp : p∈S) : e p-r p≤3*κ := by
  have h₀ := single_le_sum (f:=fun i => e i-r i) (fun i hi => sub_nonneg.mpr (h i hi)) hp
  rw [sum_sub_distrib] at h₀; linarith

/-- It suffices to locate ONE large *ambient* pair-product atom `e p`, even if the
geometric-mean bound used smaller *actual* role fractions at every position. -/
theorem extract_actual {κ ρ β : ℝ} (tight : 1-κ≤∑i∈S,P.w i) (hr : 0≤ρ) (budget : 12*κ≤ρ^2)
    {e : I→ℝ} (super : ∀i∈S,P.a i≤e i) (mass : ∑i∈S,e i≤1) (p : I) (hp : p∈S) (j : 1-β≤e p) :
    1-(β+3*κ)≤P.a p ∧ 1-(β+3*κ+ρ)≤P.b p ∧ 1-(β+3*κ+ρ)≤P.c p := by
  have A := missing super mass (P.marginals tight).1 p hp
  have norm (Q : Pattern S) (hQ : 1-κ≤∑i∈S,Q.w i) : |Q.a p-Q.b p|≤ρ := by
    apply (single_le_sum (fun i _ => abs_nonneg (Q.a i-Q.b i)) hp).trans
    exact (sq_le_sq₀ (sum_nonneg (fun i _ => abs_nonneg _)) hr).mp ((Q.tv_sq hQ).trans budget)
  have B := (abs_le.mp (norm P tight)).2
  have C := (abs_le.mp (norm P.rot.rot tight)).1
  change -ρ ≤ P.c p-P.a p at C
  exact ⟨by linarith,by linarith,by linarith⟩
end Pattern
end Erdos104.YoungOverlap
