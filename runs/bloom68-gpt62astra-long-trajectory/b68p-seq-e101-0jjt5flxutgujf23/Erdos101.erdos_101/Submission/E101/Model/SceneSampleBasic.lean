import Submission.E101.Model.Probe
import Submission.E101.Stationary.JetSample
import Submission.E101.Stationary.Scenery

/-! # Reading a single frozen frame vector at actual crossings -/
namespace E101.Model
open Process Stationary MeasureTheory ProbabilityTheory E101.Bundle Radial Filter Set
open scoped ENNReal ProbabilityTheory Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω}
  {X : Ω → Code} {gap : ℝ} {r : ℕ}

/-- Physical (lab) crossing, not the cell at which either flag is designated. -/
def flagPoint (x : Code) (i j : Flag) : Plane := crossPoint (x.vel i) (x.vel j) (x.off i) (x.off j)

@[fun_prop] theorem measurable_flagPoint (i j : Flag) : Measurable (fun x => flagPoint x i j) := by
  unfold flagPoint crossPoint; fun_prop

theorem flagPoint_shift (x : Code) (g : Cell) (i j : Flag)
    (ne : x.vel (Code.moveFlag g i) ≠ x.vel (Code.moveFlag g j)) :
    flagPoint (Code.shift g x) i j = flagPoint x (Code.moveFlag g i) (Code.moveFlag g j) - ((g.1:ℝ),(g.2:ℝ)) := by
  obtain ⟨h,h'⟩ := crossPoint_solves ne (x.off (Code.moveFlag g i)) (x.off (Code.moveFlag g j))
  symm; apply crossPoint_unique (by simpa only [Code.shift_vel] using ne) <;>
    simp only [flagPoint,Code.shift_off,Code.shift_vel,Prod.fst_sub,Prod.snd_sub] <;> linarith

def actualSeed (F : ProfileFrame Ω r) (X : Ω → Code) (z : Ω) (c : Coeff r) : Probed r :=
  (finite c, fun ij => let t := (flagPoint (X z) ij.1 ij.2).1
                       (finite (F.atTime z c ij.1 t),finite (F.atTime z c ij.2 t)))

theorem transport_actualSeed_fst (F : ProfileFrame Ω r) (g : Cell) (z : Ω) (c : Coeff r) :
    ((probedCocycle F).transport g z (actualSeed F X z c)).1 = finite (F.T g z c) := transport_finite ..

/-- For any transverse flags, the reindexed entries are their two readings
in the rerooted lab at the rerooted *physical* time. Equal speeds are unused. -/
theorem transport_actualSeed_tag (F : ProfileFrame Ω r) (g : Cell) (z : Ω) (hx : X (g +ᵥ z) = Code.shift g (X z))
    (c : Coeff r) (i j : Flag) (ne : (X (g +ᵥ z)).vel i ≠ (X (g +ᵥ z)).vel j) :
    ((probedCocycle F).transport g z (actualSeed F X z c)).2 (i,j) = (actualSeed F X (g +ᵥ z) (F.T g z c)).2 (i,j) := by
  have e := flagPoint_shift (X z) g i j (by simpa only [hx,Code.shift_vel] using ne)
  simp only [actualSeed,probedCocycle,ContinuousMap.coe_mk,tagShift,hx,e,Prod.fst_sub,F.atTime_shift,add_sub_cancel]

def FlagReads (F : ProfileFrame Ω r) (X : Ω → Code) (z : Ω) (a : Probed r) (i j : Flag) : Prop :=
  let t := (flagPoint (X z) i j).1
  PairReads (atTimeRead F z i t) (atTimeRead F z j t) (a.1,a.2 (i,j))

theorem ae_frozen_reads (D : IsDrawing μ gap X) (F : ProfileFrame Ω r) : ∀ᵐ z ∂μ,
    ∀ g c i j, (X (g +ᵥ z)).vel i ≠ (X (g +ᵥ z)).vel j →
      FlagReads F X (g +ᵥ z) ((probedCocycle F).transport g z (actualSeed F X z c)) i j := by
  filter_upwards [ae_all_iff.mpr D.equivariant] with z hz g c i j ne
  unfold FlagReads; rw [transport_actualSeed_fst, transport_actualSeed_tag F g z (hz g) c i j ne]
  exact pairReads_finite ..

variable {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

/-- One entry per used wire name in the lab (no row sampling). -/
def labWire (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (i : Role)
    (p : RoleRep (X z) i) : JetSample.LabWire (A i) :=
  ⟨(X z).off (p,i),M.mark z p i,F.synth z c ((p,i),0),F.synth z c ((p,i),1)⟩

abbrev labList (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (R : ℝ) (i : Role) :=
  JetSample.wholeList R (labWire M F z c i)

theorem labList_fst (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (R : ℝ) (i : Role) :
    (labList M F z c R i).fst = empiricalOffset (M.kernel D i z) R := JetSample.wholeList_fst ..

end
end E101.Model
