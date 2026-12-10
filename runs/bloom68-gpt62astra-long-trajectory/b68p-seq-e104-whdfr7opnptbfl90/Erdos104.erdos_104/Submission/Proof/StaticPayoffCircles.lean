import Submission.Proof.MesoPackFactors
import Submission.Proof.MateGateRow

/-! # Two ordinary walls at a free physical pivot

`wallRow` quantifies a real center on three unit circles. Its exceptional set
is a set of *centers*, independent even of the pivot and the numerical table.
A repeated/contained circle is not treated as a finite intersection.
-/
namespace StaticPayoff
noncomputable section
open Finset MesoPack Audit104.PairRoots Audit104.VelocityReflect Audit104.VelocityReflect.Format
open PacketBlock.Velocity (slot)
open scoped Classical

private theorem cover_of_bound {α : Type*} {p : α → Prop} {N : ℕ}
    (bound : ∀ t : Finset α, (∀ x ∈ t, p x) → t.card ≤ N) : Cover N p := by
  have hf : {x | p x}.Finite := by
    by_contra hi; obtain ⟨t,sub,eq⟩ := Set.Infinite.exists_subset_card_eq hi (N+1)
    have := bound t sub; omega
  exact ⟨hf.toFinset,bound _ (fun _ hx ↦ hf.mem_toFinset.mp hx),fun _ hx ↦ hf.mem_toFinset.mpr hx⟩

/-- A continuum exclusion list (not merely the contained circles in the input
pool). Each different contained circle consumes two coordinate degrees. -/
theorem contained_cover (W : PlanePoly) (hw : W ≠ 0) : Cover (W.totalDegree/2) (fun h ↦ numerator h W = 0) := by
  apply cover_of_bound; intro t h
  have := (contained_twice_card t W hw h).trans (MvPolynomial.degreeOf_le_totalDegree W 0); omega

theorem excluded_centers {d : ℕ} (P Q : PlanePoly) (hp : P ≠ 0) (dp : P.totalDegree ≤ d)
    (hq : Q ≠ 0) (dq : Q.totalDegree ≤ d) : ∃ E : Finset ℂ, E.card ≤ d ∧
    ∀ h ∉ E, numerator h P ≠ 0 ∧ numerator h Q ≠ 0 := by
  obtain ⟨A,ha,a⟩ := contained_cover P hp; obtain ⟨B,hb,b⟩ := contained_cover Q hq
  exact ⟨A ∪ B,(card_union_le ..).trans (by omega),fun h hn ↦
    ⟨fun e ↦ hn (mem_union_left _ (a h e)),fun e ↦ hn (mem_union_right _ (b h e))⟩⟩

/-- The only coordinates are endpoint, endpoint, physical pivot, and center.
There is no test of the free pivot against a third wall. -/
def wallRow (P Q : PlanePoly) (E : Finset ℂ) (c a b : ℂ) :=
  a ≠ c ∧ b ≠ c ∧ MvPolynomial.eval (coord a) P = 0 ∧ MvPolynomial.eval (coord b) Q = 0 ∧
    ∃ h ∉ E, ‖c-h‖=1 ∧ ‖a-h‖=1 ∧ ‖b-h‖=1

private theorem wall_cover {d : ℕ} (P Q : PlanePoly) (E : Finset ℂ) (dq : Q.totalDegree ≤ d)
    (safe : ∀ h ∉ E, numerator h Q ≠ 0) (c a : ℂ) : Cover (2*(2*d+1)) (wallRow P Q E c a) := by
  let A := (choices a c) \ E
  have cent := Cover.finset A ((card_le_card (sdiff_subset (t := E))).trans (card_choices_le a c))
  have meet (h : ℂ) (hh : h ∈ A) : Cover (2*d+1) (fun b ↦ ‖b-h‖=1 ∧ MvPolynomial.eval (coord b) Q=0) := by
    apply cover_of_bound; intro t ht
    apply (circle_hits (safe _ (mem_sdiff.mp hh).2) t ?_).trans (by omega)
    intro b hb; simpa only [dist_eq_norm] using ht b hb
  apply (cent.bind meet).mono; rintro b ⟨ne,_,_,on,h,hn,hc,ha,hb⟩
  exact ⟨h,mem_sdiff.mpr ⟨mem_choices_of_unit ne ha hc,hn⟩,hb,on⟩

theorem wall_both {d : ℕ} (P Q : PlanePoly) (E : Finset ℂ) (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (safe : ∀ h ∉ E, numerator h P ≠ 0 ∧ numerator h Q ≠ 0) (c : ℂ) : Both (2*(2*d+1)) (wallRow P Q E c) := by
  refine ⟨fun a ↦ (wall_cover P Q E dq (fun h he ↦ (safe h he).2) c a).finite_card,fun b ↦ ?_⟩
  apply ((wall_cover Q P E dp (fun h he ↦ (safe h he).1) c b).mono ?_).finite_card
  rintro a ⟨ha,hb,pa,qb,h,he,hc,ah,bh⟩; exact ⟨hb,ha,qb,pa,h,he,hc,bh,ah⟩

private theorem unit_test {x s : Row → ℂ} (hx : CDeg 1 x) (hs : CDeg 1 s) :
    Presents 1 2 (fun r ↦ ‖x r - s r‖ = 1) := by
  let u := hx.sub hs
  apply (Presents.real_eq (u.mul u.conj').re (.const 1 2)).congr
  intro r; simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  constructor
  · intro he; nlinarith only [he,norm_nonneg (x r-s r)]
  · intro he; rw [he]; norm_num

private theorem wall_test (W : PlanePoly) (i : Fin 6) :
    Presents 1 W.totalDegree (fun r ↦ MvPolynomial.eval (coord (r i)) W = 0) := by
  apply Presents.eq_zero
  refine ⟨MvPolynomial.rename (slot i) W,MvPolynomial.totalDegree_rename_le ..,fun r ↦ ?_⟩
  rw [MvPolynomial.eval_rename,show coords r ∘ slot i = coord (r i) by funext j; fin_cases j <;> rfl]

/-- Two endpoint disequalities, two wall evaluations, three unit equations,
and one complex disequality per excluded center. Unused lift slots are dummy. -/
theorem wall_format {d : ℕ} (P Q : PlanePoly) (E : Finset ℂ) (de : E.card ≤ d) (dp : P.totalDegree ≤ d)
    (dq : Q.totalDegree ≤ d) (c : ℂ) : ∃ f : Formula, f.atoms ≤ 9+2*d ∧ f.deg ≤ max 2 d ∧ ∀ a b,
      wallRow P Q E c a b ↔ ∃ h x y z : ℂ, f.Holds ![a,b,h,x,y,z] := by
  let ne (i : Fin 6) (v : ℂ) := (Presents.complex_eq (CDeg.var i) (.const v 1)).neg
  have out := (Presents.all E _ (fun v _ ↦ ne 2 v)).congr (q := fun r ↦ r 2 ∉ E) (by simp [eq_comm])
  have u := (unit_test (.const c 1) (.var 2)).both ((unit_test (.var 0) (.var 2)).both (unit_test (.var 1) (.var 2)))
  let D := max 2 d
  have one : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_max_left ..)
  have z := ((ne 0 c).widen le_rfl one).both (((ne 1 c).widen le_rfl one).both
    (((wall_test P 0).widen le_rfl (dp.trans (le_max_right ..))).both (((wall_test Q 1).widen le_rfl
      (dq.trans (le_max_right ..))).both ((out.widen le_rfl one).both (u.widen le_rfl (le_max_left ..))))))
  obtain ⟨f,ha,hd,he⟩ := z; refine ⟨f,by omega,hd,?_⟩
  intro a b; constructor
  · rintro ⟨na,nb,pa,qb,h,hn,hc,ha,hb⟩; exact ⟨h,0,0,0,(he _).mpr ⟨na,nb,pa,qb,hn,hc,ha,hb⟩⟩
  · rintro ⟨h,x,y,z,ok⟩; obtain ⟨na,nb,pa,qb,hn,hc,ha,hb⟩ := (he _).mp ok
    exact ⟨na,nb,pa,qb,h,hn,hc,ha,hb⟩

end
end StaticPayoff
