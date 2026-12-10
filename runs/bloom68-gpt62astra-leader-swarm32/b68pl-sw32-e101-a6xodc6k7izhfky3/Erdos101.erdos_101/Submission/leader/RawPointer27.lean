import Submission.RankLaw27
import Submission.PointerBase21

/-! The actual rank-chart law, as the input reader used in `Pointer.chain`.
The concrete data are not changed: `shift`, `hot`, and `read` reduce directly to the
positive lattice action, occupancy bit, and decoded finite displacement in `RankLaw27`.
`true` is forward in the reader; `dir` can flip the finite link convention. -/
namespace Erdos101.RawPointer27
open Filter MeasureTheory Set Topology
open StationaryLimit27 JumpClock27 RankLaw27 PrimaryMarks27
open scoped ENNReal
noncomputable section

variable {A D K I : Type*}
variable [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [CompactSpace A] [BorelSpace A]
  [Countable D] [Countable K]

set_option linter.unusedSectionVars false

/-- Uniform hypotheses on the one *actual* limit. `E` is not an auxiliary probability
space: its states are the rank laws with raw polynomial sign bits and decoded jumps. -/
structure Data (P : Measure (World A D K)) (rev : D → D) : Prop where
  stat : ∀ g : Rank, MeasurePreserving (shift g) P P
  clock : ∀ d : D, (∫⁻ ω, (cost (go ω 0 d) : ℝ≥0∞) ∂P) < ⊤
  recip : ∀ᵐ ω ∂P, ∀ g i, tagHot ω g = 1 → tagHot ω (g + go ω g i) = 1 ∧
    go ω (g + go ω g i) (rev i) = -go ω g i
  full : ∀ᵐ ω ∂P, ∀ g i, tagHot ω g = 1 → ∃! a, (ptr ω g i).2.2 a = 1

variable (side : ℕ → ℕ) (c : (j : ℕ) → Chart A D K (side j))

/-- Construct the reader hypotheses directly on a sequence of finite charts. -/
theorem data_of_chart (hs : Tendsto side atTop atTop) (rev : D → D)
    (hr : ∀ j z i a, (c j).edge z i = some a → (c j).hot (z + quotient _ a) = 1 ∧
      (c j).edge (z + quotient _ a) (rev i) = some (-a))
    (hmiss : ∀ i : D, Tendsto (fun j =>
      (Nat.card {z // (c j).hot z = 1 ∧ (c j).edge z i = none} : ℝ≥0∞) / Fintype.card (Torus (side j))) atTop (𝓝 0))
    (C : ℕ) (htot : ∀ j (i : D), ∑ z, value ((c j).edge z i) ≤ C * Fintype.card (Torus (side j))) :
    Data (μ side c : Measure (World A D K)) rev := by
  obtain ⟨hC,hR⟩ := decoded_reciprocal side c hs rev hr hmiss C htot
  refine ⟨invariant side c, fun d => lt_of_le_of_lt (hC d) (ENNReal.natCast_lt_top C), hR, ?_⟩
  filter_upwards [(genuine_steps side c hmiss C htot).2] with ω hw g i hh
  exact (hw g i hh).1

variable {P : Measure (World A D K)} {rev : D → D}
variable (H : Data P rev) (dir : I → Bool → D) (flip : ∀ i b, rev (dir i b) = dir i (!b))

def reader : Seed.Ordinal.Pointer (World A D K) I P where
  shift := StationaryLimit27.shift
  zero ω := by funext z; simp [shift]
  add g h ω := by funext z; simp [shift, add_assoc]
  station := H.stat
  hot := {ω | tagHot ω 0 = 1}
  hot_meas := by
    have mh : Measurable (fun ω : World A D K => tagHot ω (0 : Rank)) :=
      measurable_fst.comp <| measurable_snd.comp <| measurable_fst.comp (measurable_pi_apply (0 : Rank))
    exact mh (measurableSet_singleton 1)
  read i b ω := go ω 0 (dir i b)
  measure_read i b := go_measurable _ _
  finite_sum i := H.clock (dir i true)
  reciprocal i b := by
    filter_upwards [H.recip] with ω hh ho
    have h := hh 0 (dir i b) ho
    simpa [tagHot,go_shift,shift,flip] using h

@[simp] theorem shift_eq (g : Rank) (ω : World A D K) :
    (reader H dir flip).shift g ω = shift g ω := rfl
@[simp] theorem hot_iff (ω : World A D K) :
    ω ∈ (reader H dir flip).hot ↔ tagHot ω 0 = 1 := Iff.rfl
@[simp] theorem read_eq (i : I) (b : Bool) (ω : World A D K) :
    (reader H dir flip).read i b ω = go ω 0 (dir i b) := rfl
@[simp] theorem shift_hot (g : Rank) (ω : World A D K) :
    (reader H dir flip).shift g ω ∈ (reader H dir flip).hot ↔ tagHot ω g = 1 := by
  simp [tagHot,shift]
@[simp] theorem read_site (i : I) (b : Bool) (g : Rank) (ω : World A D K) :
    (reader H dir flip).read i b ((reader H dir flip).shift g ω) = go ω g (dir i b) := by
  simp [go_shift]

theorem cold_site (i : I) (b : Bool) (g : Rank) (ω : World A D K) (h : tagHot ω g ≠ 1) :
    (reader H dir flip).read i b ((reader H dir flip).shift g ω) = 0 := by rw [read_site,go,if_neg h]

/-- On every occupied site of one chart, the displayed offset is the exact one-hot
pointer. This applies at all sites, roles and orientations simultaneously. -/
theorem exact_bit : ∀ᵐ ω ∂P, ∀ (g : Rank) (i : I) (b : Bool), tagHot ω g = 1 → ∀ a : Rank,
    (ptr ω g (dir i b)).2.2 a = 1 ↔ (reader H dir flip).read i b ((reader H dir flip).shift g ω) = a := by
  filter_upwards [H.full] with ω hw g i b h a
  have hu := hw g (dir i b) h
  rw [read_site, go, if_pos h]
  constructor
  · exact decode_correct hu
  · obtain ⟨v,hv⟩ := hu.exists
    intro he
    rwa [← (decode_correct hu hv).symm.trans he]

end
end Erdos101.RawPointer27
#print axioms Erdos101.RawPointer27.data_of_chart
#print axioms Erdos101.RawPointer27.reader
#print axioms Erdos101.RawPointer27.exact_bit
