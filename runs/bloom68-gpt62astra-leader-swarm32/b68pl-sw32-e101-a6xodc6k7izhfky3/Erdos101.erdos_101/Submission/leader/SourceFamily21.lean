import Submission.Source21
import Submission.WindowReady21
import Submission.FamilyCore12

/-! The masked field, finite windows and true row geometry of the selected
stationary component of the original counterexample sequence. -/
namespace Erdos101.Source21
open MeasureTheory WebSequence3 WebWorld3 WebCharts3 WebOrbit3 Seed.Ordinal
open scoped Classical
noncomputable section

abbrev block (w : Scene) : Set Rank := {g | w.2 g=true}

namespace Stage.Fiber
variable {s : Data} {A : Stage s} {w : Scene} (X : A.Fiber w)

abbrev frame := Pointer.orbitFrame (orbit s X.h)
abbrev KEvent := Subtype (X.frame.mask A.K)
abbrev labels := Subtype (X.frame.web.Retained (X.frame.mask A.K))
abbrev W := X.R.data.web
abbrev Q : Set X.KEvent := Pointer.Ready.piece (O:=orbit s X.h) (K:=A.K) (block w)
abbrev atSite : X.KEvent ↪ Event w.1 := Function.Embedding.subtype _

include X in
lemma share (g t : Rank) (hg : (pointer s).shift g w.1 ∈ A.K) (ht : (pointer s).shift t w.1 ∈ A.K)
    (i : Fin 4) (hp : RowReach27.point ax w.1 g i=RowReach27.point ax w.1 t i) : g∈block w ↔ t∈block w :=
  ⟨fun z => X.geo.keep_partner z ht hp, fun z => X.geo.keep_partner z hg hp.symm⟩

lemma saturated : X.W.Saturated X.Q := by
  let _ := RankField27.order w.1
  let _ := RankField27.field_strict w.1
  intro l e f he h1 h2
  exact X.R.saturate (leg:=X.h.legal) (cov:=X.h.covered) (hs:=fun _ => rfl) (hr:=fun _ _ => rfl)
    (RankField27.coords w.1) X.match_field _ X.share he h1 h2

/-- Production core for either the plain window descent or the witnessed
nonconstant-loop family (`Core.witness`).  All fields, including the disk,
have the same data as the original true row/mark model. -/
def core : WindowScene12.Core X.labels X.h.legal X.h.covered X.atSite X.Q where
  rows := X.W.rows
  label := X.frame.occurs
  onto := X.frame.occurs_onto _
  same := Pointer.Ready.true_names (O:=orbit s X.h) (leg:=X.h.legal) (cov:=X.h.covered) (fun _ _ => rfl)
  listed := X.frame.occurs_listed X.R.data
  telescope := Classical.choice X.R.telescope
  closed := X.R.incidence_closed X.saturated
  keep := X.W.Supported X.Q
  supp _ := Iff.rfl
  O := X.W.raw X.Q
  V := X.W.pieceOuter X.R.parameters X.Q
  a := X.R.parameters.σ
  b := X.R.parameters.σ/4
  C := 32*36/X.R.parameters.σ
  raw _ _ h := (Finset.mem_filter.mp h).2
  scl := X.W.scale_inputs X.R.parameters X.R.tails (by norm_num : (0:ℝ)<36) X.R.occupancy X.R.simple _ X.saturated

/-- Exact supplier of the `Core.witness` disk input (`Plot12.pos` is the
same pair of lattice coordinate casts as `lattice`). -/
lemma rawDisk (e : X.KEvent) (he : e∈X.Q) (R : ℝ) (h : ‖lattice (X.atSite e).val‖ ≤ 2*R) :
    e∈X.core.O R := Finset.mem_filter.mpr ⟨(X.W.mem_inside ..).mpr h,he⟩

lemma mark_onto (g : Rank) (hg : g∈block w) : ∃e∈X.Q,(X.atSite e).val=g := by
  have hk := X.geo.active hg
  have hh := A.hot hk
  obtain ⟨e,he⟩ := (orbit s X.h).covers g hh
  change e.val=g at he
  subst g; exact ⟨⟨e,hk⟩,hg,rfl⟩

lemma mask_eq : SeedCoords12.mask (fun e => (X.atSite e).val) ax X.Q = Prod.fst ⁻¹' block w :=
  Pointer.Ready.mask_eq_block (O:=orbit s X.h) (leg:=X.h.legal) (cov:=X.h.covered) (fun _=>rfl)
    (fun k=>⟨k.1,k.2,rfl⟩) (block w) (fun _ h=>X.geo.active h) (fun _ h=>A.hot (X.geo.active h))

lemma family : letI := RankField27.order w.1; letI := RankField27.field_strict w.1
    Nonempty (X.core.Family (RankField27.coords w.1)) :=
  letI := RankField27.order w.1; letI := RankField27.field_strict w.1
  X.core.family (RankField27.coords w.1) X.match_field X.admits

end Stage.Fiber

/-- This is exactly the raw masked subfield on the chosen stationary
extension (including the canonical empty component when no site is kept).
The conclusion holds almost surely, not merely on a positive subevent. -/
abbrev maskField (w : Scene) := IntermediateField.adjoin ℚ (RankField27.coords w.1 '' (Prod.fst ⁻¹' block w))

theorem Stage.ae_mask_fg {s : Data} (A : Stage s) : ∀ᵐ w ∂A.ν, Algebra.EssFiniteType ℚ (maskField w) := by
  filter_upwards [A.ae_fiber] with w h
  obtain ⟨X⟩ := h
  let _ := RankField27.order w.1
  let _ := RankField27.field_strict w.1
  obtain ⟨S⟩ := X.family
  have hm := S.fg
  unfold WindowScene12.Core.masked at hm
  rw [X.mask_eq] at hm
  rw [show (DivisionRing.toRatAlgebra : Algebra ℚ (RankField27.F w.1)) = OreLocalization.instAlgebra from Subsingleton.elim _ _] at hm
  exact hm

end
end Erdos101.Source21
