import Submission.Proof.CarrierLiftDegree
import Submission.Proof.MesoPackFactors
import Submission.Proof.MesoPackTable
import Mathlib.Data.Set.Card

/-! # A finite-to-one linear reading of genuine triples
The direction is chosen against both the top part of the wall and the finite
pin list. Exceptional circles are removed by **center**, not by pin. -/
namespace Audit104.ThreeCarriers
noncomputable section
open Finset MesoPack
open scoped Classical

abbrev Walls := Fin 3 → PlanePoly
def scalar (m : ℝ) (p : ℂ) := p.im - m*p.re

theorem choose_direction (W : PlanePoly) (nw : W ≠ 0) (P : Finset ℂ) :
    ∃ m : ℝ, (CarrierLift.directionPoly W W.totalDegree).eval m ≠ 0 ∧ Set.InjOn (scalar m) P := by
  let F := CarrierLift.directionPoly W W.totalDegree
  let slopes := (P ×ˢ P).image fun t ↦ (t.1.im-t.2.im)/(t.1.re-t.2.re)
  obtain ⟨m,hm⟩ := (slopes ∪ F.roots.toFinset).exists_notMem
  have ne : F.eval m ≠ 0 := fun e ↦ hm (mem_union_right _ (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (CarrierLift.directionPoly_ne_zero nw)).mpr e)))
  refine ⟨m,ne,fun p hp q hq e ↦ ?_⟩
  change p.im - m*p.re = q.im - m*q.re at e
  by_cases h : p.re = q.re
  · exact Complex.ext h (by linarith [show m*p.re=m*q.re by rw [h]])
  · exfalso; apply hm; apply mem_union_left; apply mem_image.mpr
    exact ⟨(p,q),mem_product.mpr ⟨hp,hq⟩, (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)⟩

def On (W : PlanePoly) (p : ℂ) := MvPolynomial.eval (coord p) W = 0

theorem finite_scalar (W : PlanePoly) (m : ℝ) (hm : (CarrierLift.directionPoly W W.totalDegree).eval m ≠ 0) (v : ℝ) :
    {p | On W p ∧ scalar m p = v}.Finite := by
  let f := CarrierLift.cut W m v
  have hf : f ≠ 0 := by
    intro e; have h := CarrierLift.cut_top W m v; change f.coeff _ = _ at h
    rw [e,Polynomial.coeff_zero] at h; exact hm h.symm
  apply ((f.roots.toFinset.finite_toSet).image (fun u : ℝ ↦ (⟨u,m*u+v⟩ : ℂ))).subset
  rintro p ⟨h,s⟩
  have he : m*p.re+v=p.im := by dsimp [scalar] at s; linarith
  refine ⟨p.re,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr ?_),Complex.ext rfl he⟩
  rw [Polynomial.IsRoot.def,CarrierLift.eval_cut,he]; exact h

theorem finite_of_cap {α : Type*} (S : Set α) (n : ℕ) (h : ∀ T : Finset α, ↑T ⊆ S → T.card ≤ n) : S.Finite := by
  by_contra inf
  obtain ⟨t,s,e⟩ := Set.Infinite.exists_subset_card_eq inf (n+1)
  have := h t s; omega

def badSet (W : PlanePoly) := {h | numerator h W = 0}

theorem bad_finite (W : PlanePoly) (nw : W ≠ 0) : (badSet W).Finite := by
  apply finite_of_cap _ (W.degreeOf 0); intro T ht
  have := contained_twice_card T W nw (fun p hp ↦ ht hp); omega

def bad (W : PlanePoly) (nw : W ≠ 0) : Finset ℂ := (bad_finite W nw).toFinset
@[simp] theorem mem_bad (W : PlanePoly) (nw : W ≠ 0) (p : ℂ) : p ∈ bad W nw ↔ numerator p W = 0 := Set.Finite.mem_toFinset _

theorem bad_card (W : PlanePoly) (nw : W ≠ 0) : (bad W nw).card ≤ W.totalDegree := by
  have h := contained_twice_card (bad W nw) W nw (fun p hp ↦ (mem_bad ..).mp hp)
  have := MvPolynomial.degreeOf_le_totalDegree (i := 0) (f := W); omega

def excluded (W : Walls) (nw : ∀ i, W i ≠ 0) := univ.biUnion fun i ↦ bad (W i) (nw i)

theorem excluded_card (W : Walls) (nw : ∀ i, W i ≠ 0) {d : ℕ} (deg : ∀ i, (W i).totalDegree ≤ d) :
    (excluded W nw).card ≤ 3*d := by
  apply card_biUnion_le.trans; exact (sum_le_sum (fun i _ ↦ (bad_card _ _).trans (deg i))).trans (by simp)

structure Genuine (W : Walls) (p : Fin 3 → ℂ) (h : ℂ) : Prop where
  onWall : ∀ i, On (W i) (p i)
  unit : ∀ i, dist (p i) h = 1
  distinct : Function.Injective p
  clean : ∀ i, numerator h (W i) ≠ 0

def Success (W : Walls) (m : Fin 3 → ℝ) (x y z : ℝ) :=
  ∃ p h, Genuine W p h ∧ ∀ i, scalar (m i) (p i) = ![x,y,z] i

def Hits (W : PlanePoly) (h : ℂ) := {p | On W p ∧ dist p h = 1 ∧ numerator h W ≠ 0}

theorem hits_finite (W : PlanePoly) (h : ℂ) : (Hits W h).Finite := by
  by_cases e : numerator h W = 0
  · apply Set.finite_empty.subset; intro _ hp; exact (hp.2.2 e).elim
  · apply finite_of_cap _ (2*W.totalDegree+1); intro T ht
    exact circle_hits e T fun t h ↦ ⟨(ht h).2.1,(ht h).1⟩

theorem centers_finite (a b : ℂ) : {h | a ≠ b ∧ dist a h = 1 ∧ dist b h = 1}.Finite := by
  by_cases e : a=b
  · apply Set.finite_empty.subset; intro _ hp; exact (hp.1 e).elim
  · apply finite_of_cap _ 2; intro T ht
    exact CrossPower.two_circle_card_le_two e fun _ h ↦ ⟨(dist_comm ..).trans (ht h).2.1,(dist_comm ..).trans (ht h).2.2⟩

/-- All centers of the continuum relation above two specified scalar slots. -/
theorem pair_centers (W : Walls) (m : Fin 3 → ℝ) (hm : ∀ i, (CarrierLift.directionPoly (W i) (W i).totalDegree).eval (m i) ≠ 0)
    {i j : Fin 3} (ne : i ≠ j) (x y : ℝ) : {h | ∃ p, Genuine W p h ∧ scalar (m i) (p i)=x ∧ scalar (m j) (p j)=y}.Finite := by
  apply ((finite_scalar _ _ (hm i) x).biUnion fun a _ ↦ (finite_scalar _ _ (hm j) y).biUnion fun b _ ↦ centers_finite a b).subset
  rintro h ⟨p,g,ex,ey⟩; exact Set.mem_iUnion₂.mpr ⟨p i,⟨g.onWall i,ex⟩,Set.mem_iUnion₂.mpr ⟨p j,⟨g.onWall j,ey⟩,g.distinct.ne ne,g.unit i,g.unit j⟩⟩

theorem pair_readings (W : Walls) (m : Fin 3 → ℝ) (hm : ∀ i, (CarrierLift.directionPoly (W i) (W i).totalDegree).eval (m i) ≠ 0)
    {i j : Fin 3} (ne : i ≠ j) (x y : ℝ) (l : Fin 3) :
    {z | ∃ p h, Genuine W p h ∧ scalar (m i) (p i)=x ∧ scalar (m j) (p j)=y ∧ scalar (m l) (p l)=z}.Finite := by
  apply ((pair_centers W m hm ne x y).biUnion fun h _ ↦ (hits_finite (W l) h).image (scalar (m l))).subset
  rintro z ⟨p,h,g,ex,ey,ez⟩; exact Set.mem_iUnion₂.mpr ⟨h,⟨p,g,ex,ey⟩,p l,⟨g.onWall l,g.unit l,g.clean l⟩,ez⟩

end
end Audit104.ThreeCarriers
