import Submission.RetainedLift12

/-! A native retained web and a chosen saturated piece can be assembled
ONCE, before choosing an evaluation of coordinates or testing existence
of a nonalgebraic cyclic stencil. -/
namespace Erdos101.WindowScene12
open Board12 PrimaryGeo12 RankRows12 SeedCoords12 Exhaust12 AffineSource12
open scoped Classical
variable {E L A D K Y J :Type*} [Nonempty Y]
variable {ax:Fin 4→Fin 2→K} {go back:Fin 4→D} {ω:World A D K} {t:Fin 4→Rank→ℤ}
variable {leg:Codes.Legal t (rowCode ax go back ω) Y J} {cov:Codes.Covered (rowCode ax go back ω)}
variable {atSite:E↪Occ ax go back ω} {Q:Set E}

/-- The retained ordinal geometry and its support estimates; no arithmetic
field hypotheses and no recurrence/height witnesses are fields of this
object. It is shared by both versions of the finite-window extractor. -/
structure Core (L:Type*) (leg:Codes.Legal t (rowCode ax go back ω) Y J) (cov:Codes.Covered (rowCode ax go back ω))
    (atSite:E↪Occ ax go back ω) (Q:Set E) where
  rows : E→Finset L
  label : E×Fin 4→L
  onto : Function.Surjective label
  same : ∀a b,label a=label b ↔ idOf (Codes.coherent_decode leg cov) atSite a=idOf (Codes.coherent_decode leg cov) atSite b
  listed : ∀l e,l∈rows e ↔ ∃i,label (e,i)=l
  telescope : Seed.Telescope (fun l e=>l∈rows e)
  closed : ∀a b,label a=label b→(a.1∈Q ↔ b.1∈Q)
  keep : L→Prop
  supp : ∀l,keep l ↔ ∃e∈Q,l∈rows e
  O : ℝ→Finset E
  V : ℝ→Finset (Subtype keep)
  a : ℝ
  b : ℝ
  C : ℝ
  raw : ∀R,∀e∈O R,e∈Q
  scl : Seed.Ordinal.ScaleInputs (fun e=>(rows e).subtype keep) O V a b C 4

namespace Core
variable (c:Core L leg cov atSite Q) {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

abbrev masked (atSite:E↪Occ ax go back ω) (Q:Set E) (v:Rank×K→F) :=
  IntermediateField.adjoin ℚ (v '' mask (fun e=>(atSite e).val) ax Q)

/-- The native pre-cut affine family in the finitely generated field of
exactly this component. Native finite lifting data are `scene.liftData`.
All coordinate identities are in the original ordered field. -/
structure Family (v:Rank×K→F) where
  fg : Algebra.EssFiniteType ℚ (masked atSite Q v)
  seed : ∃seed:Finset (Rank×K),(seed:Set _)⊆mask (fun e=>(atSite e).val) ax Q ∧ IntermediateField.adjoin ℚ (v '' (seed:Set _))=masked atSite Q v
  W : DenseWindows (fun e=>(c.rows e).subtype c.keep)
  S : Sample W
  scene : Scene S (masked atSite Q v)
  old : ∀R,W.sites R⊆c.V R ∧ W.marks R=induced (fun e=>(c.rows e).subtype c.keep) (c.O R) (W.sites R)
  coords : ∀e∈Q,∀i,∀l:Subtype c.keep,c.label (e,i)=l.val →
    map2 (algebraMap (masked atSite Q v) F) (scene.xy l)=point ax v (fun e=>(atSite e).val) (e,i)

theorem family (v:Rank×K→F) (sv:Agrees (sig ω) v) (ad:Admits {x | hot ω x=1} ax v) : Nonempty (c.Family v) := by
  obtain ⟨fg,seed,W,S,scene,old,xy⟩ := raw_family ax go back ω leg cov atSite v sv ad c.rows c.label c.onto c.same c.listed c.telescope Q c.closed c.keep c.supp c.O c.V c.raw c.scl
  exact ⟨⟨fg,seed,W,S,scene,old,xy⟩⟩

end Core
end Erdos101.WindowScene12
