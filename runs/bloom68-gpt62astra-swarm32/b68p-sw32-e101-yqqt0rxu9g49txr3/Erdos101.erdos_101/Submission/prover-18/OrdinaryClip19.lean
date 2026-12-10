import Submission.OrdinaryRosterAPI29

/-!
# Closed physical clips of an ordinary lattice model

`clip O n ω` uses the names at `ω`. `oldClip O n x ω` uses those **same** names
for the slab seen from `x +ᵥ ω`. In general it is not the origin slab at `ω`.
The forward reindexing is the given `O.lineMove.perm`; transposing an array to
a new name reads the old array at its inverse. No physical covariance or mask
covariance on inactive names is used.
-/

namespace Erdos101.Ordinary29.OrdinaryClip19

open MeasureTheory
open scoped Classical

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)

abbrev clip (n : ℕ) (ω : Ω) : Finset ℕ := O.layout.slab ω n

theorem mem_clip {n : ℕ} {ω : Ω} {i : ℕ} :
    i ∈ clip O n ω ↔ i ∈ O.layout.line ω ∧ |O.layout.b ω i| ≤ (n : ℝ) :=
  O.layout.mem_slab

theorem measurable_clip (n : ℕ) : Measurable (clip O n) := O.layout.measurable_slab n

theorem measurable_shift_clip (n : ℕ) :
    Measurable fun z : Site × Ω ↦ clip O n (z.1 +ᵥ z.2) :=
  (measurable_clip O n).comp O.joint

theorem active_iff (x : Site) (ω : Ω) (i : ℕ) :
    O.lineMove.perm x ω i ∈ O.layout.line (x +ᵥ ω) ↔ i ∈ O.layout.line ω :=
  O.lineMove.live x ω i

theorem offset_move (x : Site) {ω : Ω} {i : ℕ} (hi : i ∈ O.layout.line ω) :
    O.layout.b (x +ᵥ ω) (O.lineMove.perm x ω i) =
      O.layout.b ω i + O.layout.m ω i * (x.1 : ℝ) - (x.2 : ℝ) := O.b_cov x ω i hi

def oldClip (n : ℕ) (x : Site) (ω : Ω) : Finset ℕ :=
  (clip O n (x +ᵥ ω)).map (O.lineMove.perm x ω).symm.toEmbedding

theorem mem_oldClip_iff_move {n : ℕ} {x : Site} {ω : Ω} {i : ℕ} :
    i ∈ oldClip O n x ω ↔ O.lineMove.perm x ω i ∈ clip O n (x +ᵥ ω) :=
  Finset.mem_map_equiv

theorem mem_oldClip {n : ℕ} {x : Site} {ω : Ω} {i : ℕ} :
    i ∈ oldClip O n x ω ↔ i ∈ O.layout.line ω ∧
      |O.layout.b ω i + O.layout.m ω i * (x.1 : ℝ) - (x.2 : ℝ)| ≤ (n : ℝ) := by
  rw [mem_oldClip_iff_move O, mem_clip O, active_iff O]
  exact and_congr_right fun hi ↦ by rw [offset_move O x hi]

@[simp] theorem oldClip_zero (n : ℕ) (ω : Ω) : oldClip O n 0 ω = clip O n ω := by
  ext i
  simp only [mem_oldClip_iff_move O, O.lineMove.zero, zero_vadd]

theorem measurable_oldClip (n : ℕ) : Measurable fun z : Site × Ω ↦ oldClip O n z.1 z.2 := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_oldClip_iff_move O]
  exact (Measurable.of_discrete (f := fun p : Finset ℕ × ℕ ↦ p.2 ∈ p.1)).comp
    ((measurable_shift_clip O n).prodMk (O.lineMove.joint i))

section Submask

theorem measurable_filter_oldClip (n : ℕ) (S : Ω → Set ℕ)
    (hS : ∀ i, MeasurableSet {ω | i ∈ O.layout.line ω ∧ i ∈ S ω}) :
    Measurable fun z : Site × Ω ↦ (oldClip O n z.1 z.2).filter (· ∈ S z.2) := by
  apply measurable_finset_iff.mpr
  intro i
  have hs : Measurable fun z : Site × Ω ↦ i ∈ O.layout.line z.2 ∧ i ∈ S z.2 :=
    (measurableSet_setOfPred.mp (hS i)).comp measurable_snd
  have hc := measurable_finset_iff.mp (measurable_oldClip O n) i
  convert hc.and hs using 1
  funext z
  apply propext
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1, ((mem_oldClip O).mp h.1).1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

theorem measurable_filter_clip (n : ℕ) (S : Ω → Set ℕ)
    (hS : ∀ i, MeasurableSet {ω | i ∈ O.layout.line ω ∧ i ∈ S ω}) :
    Measurable fun ω ↦ (clip O n ω).filter (· ∈ S ω) := by
  simpa only [Function.comp_def, oldClip_zero, id_eq] using
    (measurable_filter_oldClip O n S hS).comp ((measurable_const (a := (0 : Site))).prodMk measurable_id)

theorem map_filter_oldClip (n : ℕ) (x : Site) (ω : Ω) (S S' : Set ℕ)
    (hS : ∀ i ∈ O.layout.line ω, O.lineMove.perm x ω i ∈ S' ↔ i ∈ S) :
    ((oldClip O n x ω).filter (· ∈ S)).map (O.lineMove.perm x ω).toEmbedding =
      (clip O n (x +ᵥ ω)).filter (· ∈ S') := by
  ext j
  obtain ⟨i, rfl⟩ := (O.lineMove.perm x ω).surjective j
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter, ← mem_oldClip_iff_move O]
  exact and_congr_right fun hi ↦ (hS i ((mem_oldClip O).mp hi).1).symm

end Submask
end
end Erdos101.Ordinary29.OrdinaryClip19
