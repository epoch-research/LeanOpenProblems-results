import Submission.GaugeDiagram
import Submission.TaggedPhysical

/-! # A common ordinary geometry interface on hereditary star masks

The ordinary coordinates may be kept in the Cartesian form used by scalar and
transverse charts. No value group coordinates go through these transformations.
-/
noncomputable section
open Finset
namespace Erdos104.RealMark
open StaticGerms AdditiveStatic
universe g e a b c
variable {E : Type e} {A : Type a} {B : Type b} {C : Type c}

open scoped Classical in
/-- The precise guard in the heterogeneous rational-score law. The six
projections are, in order, its four injections, role separation and unit hits. -/
structure Cartesian (S:Finset E) (a:E→A) (b:E→B) (c:E→C)
    (q:E→Pt ℝ) (pA:A→Pt ℝ) (pB:B→Pt ℝ) (pC:C→Pt ℝ) : Prop where
  qinj : Set.InjOn q S
  ainj : Set.InjOn pA (S.image a)
  binj : Set.InjOn pB (S.image b)
  cinj : Set.InjOn pC (S.image c)
  colors : ∀ e∈S, ∀ f∈S, pA (a e) ≠ pB (b f) ∧ pA (a e) ≠ pC (c f) ∧ pB (b e) ≠ pC (c f)
  units : ∀ e∈S, UnitPair (q e) (pA (a e)) ∧ UnitPair (q e) (pB (b e)) ∧ UnitPair (q e) (pC (c e))

variable {S T:Finset E} {a:E→A} {b:E→B} {c:E→C}
variable {q:E→Pt ℝ} {pA:A→Pt ℝ} {pB:B→Pt ℝ} {pC:C→Pt ℝ}

open scoped Classical in
lemma Cartesian.mono (P:Cartesian S a b c q pA pB pC) (h:T⊆S) : Cartesian T a b c q pA pB pC where
  qinj := P.qinj.mono h
  ainj := P.ainj.mono (image_subset_image h)
  binj := P.binj.mono (image_subset_image h)
  cinj := P.cinj.mono (image_subset_image h)
  colors e he f hf := P.colors e (h he) f (h hf)
  units e he := P.units e (h he)

lemma Cartesian.rot (P:Cartesian S a b c q pA pB pC) : Cartesian S b c a q pB pC pA where
  qinj := P.qinj
  ainj := P.binj
  binj := P.cinj
  cinj := P.ainj
  colors e he f hf := ⟨(P.colors e he f hf).2.2,(P.colors f hf e he).1.symm,(P.colors f hf e he).2.1.symm⟩
  units e he := ⟨(P.units e he).2.1,(P.units e he).2.2,(P.units e he).1⟩

lemma Cartesian.swap (P:Cartesian S a b c q pA pB pC) : Cartesian S b a c q pB pA pC where
  qinj := P.qinj
  ainj := P.binj
  binj := P.ainj
  cinj := P.cinj
  colors e he f hf := ⟨(P.colors f hf e he).1.symm,(P.colors e he f hf).2.2,(P.colors e he f hf).2.1⟩
  units e he := ⟨(P.units e he).2.1,(P.units e he).1,(P.units e he).2.2⟩

def ofPoint (p:Pt ℝ) : ℂ := ⟨p.1,p.2⟩

lemma ofPoint_inj : Function.Injective ofPoint := fun _ _ h => congrArg RealMark.pt h

lemma dist_of_unit {p q:Pt ℝ} (h:UnitPair q p) : dist (ofPoint p) (ofPoint q)=1 := by
  have hs := Complex.normSq_eq_norm_sq (ofPoint p-ofPoint q)
  rw [Complex.normSq_apply] at hs
  simp only [Complex.sub_re,Complex.sub_im,ofPoint] at hs
  unfold UnitPair at h
  change _ = ‖ofPoint p-ofPoint q‖^2 at hs
  have hn : ‖ofPoint p-ofPoint q‖^2 = (1:ℝ)^2 := by nlinarith only [hs, h]
  rw [Complex.dist_eq]; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hn

lemma Cartesian.placed (P:Cartesian S a b c q pA pB pC) : Placed S a b c
    (ofPoint ∘ q) (ofPoint ∘ pA) (ofPoint ∘ pB) (ofPoint ∘ pC) where
  qinj := ofPoint_inj.comp_injOn P.qinj
  ainj := ofPoint_inj.comp_injOn P.ainj
  binj := ofPoint_inj.comp_injOn P.binj
  cinj := ofPoint_inj.comp_injOn P.cinj
  colors e he f hf := ⟨ofPoint_inj.ne (P.colors e he f hf).1,ofPoint_inj.ne (P.colors e he f hf).2.1,
    ofPoint_inj.ne (P.colors e he f hf).2.2⟩
  hits e he := ⟨dist_of_unit (P.units e he).1,dist_of_unit (P.units e he).2.1,dist_of_unit (P.units e he).2.2⟩

open Classical in
/-- Uniform true-row exclusion, at the width of a selected submask of an
ordinary tricolored placement, with the sum-zero tag convention. -/
def CartesianBound (G:Type g) [AddCommGroup G] (d N:ℕ) : Prop :=
  ∀ n≥N, ∀{E:Type e}{A:Type a}{B:Type b}{C:Type c},∀(S:Finset E)(a:E→A)(b:E→B)(c:E→C)
    (q:E→Pt ℝ)(pA:A→Pt ℝ)(pB:B→Pt ℝ)(pC:C→Pt ℝ), Cartesian S a b c q pA pB pC →
    ∀T⊆S,max (T.image a).card (max (T.image b).card (T.image c).card) ≤ n →
    ∀(x:A→G)(y:B→G)(z:C→G),Set.InjOn x (T.image a) → Set.InjOn z (T.image c) →
    (∀e∈T,x (a e)+y (b e)+z (c e)=0) → d*T.card<n^2

lemma cartesianBound_of_tri {G:Type g} [AddCommGroup G] {d N:ℕ} (H:TriBound.{g,e,a,b,c} G N d) :
    CartesianBound.{g,e,a,b,c} G d N := by
  classical
  intro n hn E A B C S a b c q pA pB pC P T hT hw x y z hx hz h
  obtain ⟨wA,hBC⟩ := max_le_iff.mp hw
  obtain ⟨wB,wC⟩ := max_le_iff.mp hBC
  refine H n hn T a b c _ _ _ _ (P.mono hT).placed wA wB wC x y (fun i => -z i) hx ?_ ?_
  · exact fun i hi j hj h => hz hi hj (neg_injective h)
  · exact fun i hi => eq_neg_of_add_eq_zero_left (h i hi)

theorem ordered_cartesian (H:StaticQuota ℝ) (d:ℕ) : ∃N,∀(G:Type g) [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G],CartesianBound.{g,e,a,b,c} G d N := by
  obtain ⟨N,h⟩ := ordered3.{g,e,a,b,c} H d
  exact ⟨N,fun G _ _ _ => cartesianBound_of_tri (h G)⟩

theorem rational_cartesian (H:StaticQuota ℝ) (d:ℕ) : ∃N,∀(G:Type g) [AddCommGroup G] [Module ℚ G],
    CartesianBound.{g,e,a,b,c} G d N := by
  obtain ⟨N,h⟩ := rational3.{g,e,a,b,c} H d
  exact ⟨N,fun G _ _ => cartesianBound_of_tri (h G)⟩

end Erdos104.RealMark

namespace Erdos104.RealGauge
open RealMark GaugeLayer
variable {F I E : Type*} [Field F] (D:Diagram F I E)

/-- Snapshot-on-original-label constructor for the common geometry predicate.
The three slots can be permuted, e.g. to put the polar site last for a scalar
score row. No distinctness is assumed off the selected mask. -/
theorem cartesian (p:I→ℂ)(q:E→ℂ)(hp:Function.Injective p)(hq:Function.Injective q)(σ:Fin 3→Fin 3)
    (hi:Function.Injective σ)(f:I→Fin 3){S:Finset E}(hc:∀e∈S,D.ProperColor f e)
    (hd:∀e∈S,∀r,dist (p (D.site e r)) (q e)=1) :
    Cartesian S (fun e => D.site e (σ 0)) (fun e => D.site e (σ 1)) (fun e => D.site e (σ 2))
      (RealMark.pt ∘ q) (RealMark.pt ∘ p) (RealMark.pt ∘ p) (RealMark.pt ∘ p) := by
  classical
  have sep (e) (he:e∈S) (g) (hg:g∈S) (r s:Fin 3) (h:r≠s) : RealMark.pt (p (D.site e (σ r)))≠
      RealMark.pt (p (D.site g (σ s))) := fun eq => h (hi (((hc e he _).symm.trans (congrArg f (hp (pt_inj eq)))).trans (hc g hg _)))
  exact ⟨(pt_inj.comp hq).injOn,(pt_inj.comp hp).injOn,(pt_inj.comp hp).injOn,(pt_inj.comp hp).injOn,
    fun e he g hg => ⟨sep e he g hg 0 1 (by decide),sep e he g hg 0 2 (by decide),sep e he g hg 1 2 (by decide)⟩,
    fun e he => ⟨unitPair_of_dist _ _ (hd e he (σ 0)),unitPair_of_dist _ _ (hd e he (σ 1)),
      unitPair_of_dist _ _ (hd e he (σ 2))⟩⟩

end Erdos104.RealGauge
