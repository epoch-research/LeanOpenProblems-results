import Submission.WebWorld3
import Submission.RawOrbit27

/-! Concrete stationary reader and coherent orbit on the very same primary sample
as its real redraw from true finite caps. No new measure or auxiliary choice of labels. -/
namespace Erdos101.WebOrbit3
open WebSequence3 WebCharts3 RankFiniteWiring3 WebWorld3
open RankLaw27 StationaryLimit27 RankRows12 Seed.Ordinal MeasureTheory
open scoped ENNReal
noncomputable section

/-- The stationary reader uses `true` for forward, the finite chart uses it for incoming. -/
abbrev dir (i : Fin 4) (b : Bool) : D := (i,!b)
lemma flip_dir (i : Fin 4) (b : Bool) : flip (dir i b) = dir i (!b) := rfl

variable (s : Data)
theorem readerData : RawPointer27.Data (law s) flip :=
  RawPointer27.data_of_chart s.side s.c s.hs flip s.hr s.hmiss 4 s.htot

def pointer : Pointer Ω (Fin 4) (law s) := RawPointer27.reader (readerData s) dir flip_dir

abbrev Event (ω : Ω) := {a // Codes.hot (WebWorld3.code ω) a}

theorem accurate {ω : Ω} (h : Good s ω) : RawOrbit27.Accurate dir (readerData s) flip_dir ω := by
  intro z i b hz
  rw [RawPointer27.read_site]; exact h.bit z (dir i b) hz

theorem atlas {ω : Ω} (h : Good s ω) : Coherent (Codes.decode h.legal h.covered) := Codes.coherent_decode h.legal h.covered

/-- A fixed sample carries the actual row chart as an `OrbitBase` of the raw reader,
with no per-orbit matching hypothesis left. Quotients and permutations are definitionally
those of the rank decoder. -/
def orbit {ω : Ω} (h : Good s ω) : OrbitBase (pointer s) ω (Event ω) (atlas s h).Row :=
  RawOrbit27.orbit ax dir (readerData s) flip_dir (accurate s h) h.legal h.covered

@[simp] theorem site {ω : Ω} (h : Good s ω) (e : Event ω) : (orbit s h).site e = e.val := rfl
@[simp] theorem row {ω : Ω} (h : Good s ω) (i : Fin 4) (e : Event ω) : (orbit s h).row i e = (atlas s h).row i e := rfl
@[simp] theorem perm {ω : Ω} (h : Good s ω) (i : Fin 4) : (orbit s h).perm i = (atlas s h).perm i := rfl
@[simp] theorem action (z : Rank) (ω : Ω) : (pointer s).shift z ω = shift z ω := rfl
@[simp] theorem read (i : Fin 4) (b : Bool) (ω : Ω) : (pointer s).read i b ω = go ω 0 (dir i b) := rfl

/-- Simultaneous positive-intensity and full-measure availability on the single
unrestricted invariant probability law. For each good `ω`, use `orbit s h`, and
`WebWorld3.redraw s h.safe` after choosing a field model of its primary signs. -/
theorem stage : 0 < law s (pointer s).hot ∧ ∀ᵐ ω ∂law s, Good s ω :=
  ⟨s.intensity_pos,good_ae s⟩

end
end Erdos101.WebOrbit3
