import Submission.E101.Bridge.LocalClient
import Submission.E101.Weld.ArithmeticClient

/-! # From a fixed rational crop word to actual normalized lab columns

The inverse seed lift transports an equation to the old public chart. The
*given* camera then reads all three lab coordinates. No injective real
camera or section, and no agreement on unmarked crossings, is required. -/
namespace E101.Bridge.Run
open Local Camera Process Weld Weld.Arithmetic Finset Matrix
open scoped Classical
noncomputable section

/-- Distinct actual wire names, not a sum of list lengths. -/
def names (x : Code) (U : Finset Cell) := U.biUnion fun p => univ.image fun j : Role => repOf x (p,j)

/-- Normalize once per canonical *name*, including the intercept coordinate. -/
def physical (x : Code) (scale : Flag → ℝˣ) (p : Cell) (j : Role) : Periods.Col :=
  let i := repOf x (p,j)
  (scale i : ℝ) • Periods.labCol x.vel x.off i

abbrev Word (K : Type*) := Fin 2 → Fin 2 → K

def TwoLaws (x : Code) (U : Finset Cell) (word : Word ℝ) := ∃ scale : Flag → ℝˣ, ∀ p ∈ U, ∀ j,
  physical x scale p (outRole j) = word j 0 • physical x scale p 0 + word j 1 • physical x scale p 1

/-- The terminal input is on physical sites of the actual code, not on an
abstract table isomorphic only as a collection of four-pencil ratios. -/
structure Crop (x : Code) (δ B : ℝ) (n : ℕ) (word : Word ℝ) where
  sites : Finset Cell
  live : ∀ p ∈ sites, x.live p = true
  box : ∀ p ∈ sites, |(x.pos p).1| ≤ n ∧ |(x.pos p).2| ≤ n
  count : δ*(n:ℝ)^2 ≤ sites.card
  width : ((names x sites).card:ℝ) ≤ B*n
  laws : TwoLaws x sites word

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B ε β : ℝ} {s : ℕ} {z : Ω} {d : Data L A a B ε β s} {P : Patch Flag Cell} {H : Finset Weld.Tile}

/-- Read the rational `Fixed` equations on the lab, using its own original
positions, slopes and intercepts. One representative scale works for both
outputs even when wires recur in many retained rows. -/
theorem restore_lab [NeZero m] (F : Descent d.cat) (hz : d.At z) (C : Complete (X z) gap A s H P)
    {w : Weld.Tile} {U : Finset Cell} (live : ∀ p ∈ U, (X z).live p = true)
    (Q : CropTable (F.atlas (hz.atlas C)) w U) {core : Finset U} {menu : Finset F.K}
    (V : Fixed Q.table core menu) : TwoLaws (X z) (V.kept.image Subtype.val) (fun j l => ((F.K.val (V.word j l) : k):ℝ)) := by
  obtain ⟨scale,add⟩ := Q.restore V
  let T := glEquiv (L.lift (corner s w) z)
  let measure := (L.view z).synth.comp T.symm.toLinearMap
  have evaluates (i : Flag) : measure ((F.atlas (hz.atlas C)).read w i) = (L.view z).synth ((L.view z).q i) := by
    change (L.view z).synth (T.symm ((hz.atlas C).read w i)) = _
    rw [hz.atlas_read]; exact congrArg _ (T.symm_apply_apply _)
  let seen (i : Flag) (c : ℝˣ) := (L.view z).synth ((L.view z).q i) = (c:ℝ) • Periods.labCol (X z).vel (X z).off i
  let factor (i : Flag) := if h : ∃ c, seen i c then h.choose else 1
  have correct {i : Flag} (hi : (X z).live i.1 = true) : seen i (factor i) := by
    obtain ⟨t,ht,eqn⟩ := hz.geom.sees i hi
    have ex : ∃ c, seen i c := ⟨Units.mk0 t ht.ne',eqn⟩
    simpa only [factor,dif_pos ex] using ex.choose_spec
  let unit (i : Flag) := Units.map k.subtype.toMonoidHom (scale i) * factor i
  refine ⟨unit,?_⟩; intro p hp j; obtain ⟨p,kept,rfl⟩ := mem_image.mp hp
  have read (b : Role) : measure ((scale (P.slot p b) : k) • (F.atlas (hz.atlas C)).read w (P.slot p b)) =
      physical (X z) unit p b := by
    have hl := (hz.valid.same_data (hz.valid.nameLaw.same_repOf (i := (p,b)) (live p p.property))).2.1
    rw [map_smul,evaluates,C.slot]
    rw [show (L.view z).synth _ = _ from correct hl,Subfield.smul_def,smul_smul]; rfl
  have eqn := congrArg measure (add p kept j)
  rw [map_add,measure.map_smul (F.K.val.toRingHom (V.word j 0)),measure.map_smul (F.K.val.toRingHom (V.word j 1)),read,read,read] at eqn
  exact eqn

end
end E101.Bridge.Run
