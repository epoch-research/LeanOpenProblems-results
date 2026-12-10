import Submission.RealMarkQuota
import Submission.GaugeDiagram

/-! # Original-label physical realization and additive quota for sorted diagrams

A tricoloring of a true mark mask separates ordinary site rosters, even after
any fixed permutation of the three slots. The valuation field has no role in
the Cartesian realization or in the sparsity bound.
-/
noncomputable section
open Finset
namespace Erdos104.RealGauge
open GaugeLayer RealMark StaticGerms AdditiveStatic MarkedTiles
universe u g i e
variable {F : Type u} {I : Type i} {E : Type e} [Field F] (D : Diagram F I E)

abbrev flags (σ : Fin 3 → Fin 3) (e : E) (r : Fin 3) : I := D.site e (σ r)

/-- Keep the original types, including inactive labels. This is a literal
`MarkedTiles.Frame` for the score-table and fixed-slope procedures. -/
def physical (p:I→ℂ) (q:E→ℂ) (hp:Function.Injective p) (hq:Function.Injective q)
    (σ : Fin 3→ Fin 3) : Frame ℝ E (fun _ => I) :=
  frame (fun _ => p) q (fun _ => hp) hq (flags D σ)

lemma role_separate (p:I→ℂ) (hp:Function.Injective p) (σ : Fin 3→ Fin 3) (hi:Function.Injective σ)
    (col:I→Fin 3) {M:Finset E} (hc:∀e∈M,D.ProperColor col e) :
    ∀r s,∀a∈active M (flags D σ) r,∀b∈active M (flags D σ) s,p a=p b → r=s := by
  classical
  intro r s a ha b hb eq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha; obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact hi (((hc x hx (σ r)).symm.trans (congrArg col (hp eq))).trans (hc y hy (σ s)))

/-- Source prerequisites on a selected mask, with arbitrary reordered slots. -/
lemma proper (p:I→ℂ) (q:E→ℂ) (hp:Function.Injective p) (hq:Function.Injective q)
    (σ:Fin 3→Fin 3) (hi:Function.Injective σ) (col:I→Fin 3) {M:Finset E}
    (hc:∀e∈M,D.ProperColor col e) (hd:∀e∈M,∀r,dist (p (D.site e r)) (q e)=1) :
    Proper M (flags D σ) (fun _ => p) q :=
  ⟨hq.injOn,fun _ => hp.injOn,role_separate D p hp σ hi col hc, fun e he r => hd e he (σ r)⟩

/-- All physical hit and separation assumptions of an original-label
`MarkedTiles.Frame` on any submask; no specialization of any tag. -/
lemma physical_laws (p:I→ℂ) (q:E→ℂ) (hp:Function.Injective p) (hq:Function.Injective q)
    (σ:Fin 3→Fin 3) (hi:Function.Injective σ) (col:I→Fin 3) {M:Finset E}
    (hc:∀e∈M,D.ProperColor col e) (hd:∀e∈M,∀r,dist (p (D.site e r)) (q e)=1) :
    let P := physical D p q hp hq σ
    (∀r s, ∀i∈active M P.mark r, ∀j∈active M P.mark s, P.site r i = P.site s j → r=s) ∧
      (∀e∈M,∀r, UnitPair (P.center e) (P.site r (P.mark e r))) := by
  exact ⟨fun r s _ hi' _ hj' h => role_separate D p hp σ hi col hc r s _ hi' _ hj' (pt_inj h),
    fun e he r => unitPair_of_dist _ _ (hd e he (σ r))⟩

open scoped Classical in
/-- The uncurried submask predicate is definitionally the additive quota used
by `SortedCore.addQuota` (including all three tag injections). -/
def Quota (G:Type g) [AddCommGroup G] (d n:ℕ) : Prop := ∀M:Finset E,
  (∃x y z:I→G, Set.InjOn x (M.image (fun e => D.site e 0)) ∧ Set.InjOn y (M.image (fun e => D.site e 1)) ∧
    Set.InjOn z (M.image (fun e => D.site e 2)) ∧ ∀e∈M,x (D.site e 0)+y (D.site e 1)+z (D.site e 2)=0) →
    d*M.card ≤ n^2

/-- The threshold is chosen before the valued field, value group, finite
rosters, coordinates, and the three additive tags. -/
theorem sorted_quota (H:StaticQuota ℝ) (d:ℕ) : ∃N:ℕ,
    ∀ {F:Type u} [Field F] {I:Type i} [Fintype I] {E:Type e}, ∀(D:Diagram F I E)
    (p:I→ℂ) (q:E→ℂ), Function.Injective p → Function.Injective q → (∀e r,dist (p (D.site e r)) (q e)=1) →
    ∀(col:I→Fin 3), (∀e,D.ProperColor col e) → ∀(G:Type g) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G],
    N ≤ Fintype.card I → Quota D G d (Fintype.card I) := by
  obtain ⟨N,hN⟩ := ordered.{g,e,i} H d
  refine ⟨N,?_⟩; intro F _ I _ E D p q hp hq hd col hcol G _ _ _ hn M tags
  obtain ⟨x,y,z,hx,_,hz,h⟩ := tags
  have hP := proper D p q hp hq id Function.injective_id col (M:=M) (fun e _ => hcol e) (fun e _ => hd e)
  exact (hN G _ hn M (flags D id) _ _ hP (fun _ => card_le_univ _ ) x y (fun i => -z i) hx
    (fun a ha b hb hab => hz ha hb (neg_injective hab))
    (fun e he => eq_neg_of_add_eq_zero_left (h e he))).le

end Erdos104.RealGauge
