import Submission.FamilyCore12
import Submission.StencilHits12
import Submission.RetainedMotifs12

/-! Actual f-358 stationary word sampling + f-477 retained geometry →
the f-516 Motifs on the same genuine f-478 LiftData used for stable-rank
subsequence selection. The unpruned family and its component field still
record all true retained labels with their actual xy coordinates. -/
namespace Erdos101.WindowScene12.Core
open Board12 PrimaryGeo12 RankRows12 SeedCoords12 Exhaust12 AffineSource12 GainWords13
open scoped Classical
variable {E L A D K Y J :Type*} [Nonempty Y]
variable {ax:Fin 4→Fin 2→K} {go back:Fin 4→D} {ω:World A D K} {t:Fin 4→Rank→ℤ}
variable {leg:Codes.Legal t (rowCode ax go back ω) Y J} {cov:Codes.Covered (rowCode ax go back ω)}
variable {atSite:E↪Occ ax go back ω} {Q:Set E}
variable {Ω κ:Type*} [MeasurableSpace Ω] [Countable κ] {A₀:PrimaryType8.FieldFamily Ω κ}
    {C₀:Stencil8.Coordinates A₀ Rank} {w:Ω} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `C` is the very same core as in `.family`. The additional inputs are
just one stationary witness, faithful field identification and incidence
mask/raw-disk inclusions. `rawDisk` uses the exact input radius *2R*.
The rate and load do not depend on sampled chart or later subsequence. -/
theorem witness (C:Core L leg cov atSite Q) (v:Rank×K→F) (sv:Agrees (sig ω) v) (ad:Admits {x | hot ω x=1} ax v)
    (U:StencilHits12.Witness C₀ w) (φ:(A₀.D w).CoordField→ₐ[ℚ]F)
    (read:∀t,w∈C₀.marked t → ∀i,map2 φ.toRingHom (StencilHits12.point C₀ w t i)=valuation ax v t i)
    (mark:∀t,w∈C₀.marked t → ∃e∈Q,(atSite e).val=t)
    (rawDisk:∀e∈Q,∀R:ℝ,‖Plot12.pos (atSite e).val‖≤2*R → e∈C.O R) :
    ∃ (P:C.Family v) (roots:ℕ→Finset Rank) (G:Motifs P.scene.liftData U.Idx (fun n=>↥(roots n))),
      (∀n (e:Scene.H P.S n) i,(P.scene.tag n e i).val=C.label (e.val,i)) ∧
      ∀n (z:roots n) i,(atSite ((G.path n z).host i).val).val=z.val+(U.k.2 i).off := by
  have H := U.toRich φ (valuation ax v) read (fun e=>(atSite e).val) Q C.O mark
    (fun e he R hR h=>rawDisk e he R (h.trans (by linarith)))
  obtain ⟨fg,seed,W,S,scene,B,G,old,xy,tags,hosts⟩ := raw_motifs ax go back ω leg cov atSite v sv ad C.rows C.label C.onto C.same C.listed C.telescope Q C.closed C.keep C.supp C.O C.V C.raw C.scl U.word U.next H
  exact ⟨⟨fg,seed,W,S,scene,old,xy⟩,B,G,tags,hosts⟩

end Erdos101.WindowScene12.Core
