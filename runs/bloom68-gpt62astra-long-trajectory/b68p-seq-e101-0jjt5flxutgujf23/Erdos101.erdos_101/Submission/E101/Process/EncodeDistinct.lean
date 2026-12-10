import Submission.E101.Process.EncodeWitness
import Submission.E101.Process.EncodeStrip

/-! # From code-only witnesses to the uniform distinct-wire estimate

`distinct_eq_card_seen` identifies a maximum computed **just from the
code** with a set of original wire labels. In particular two flags of the
same wire cannot be charged twice. `integral_rootLaw_distinct_le` is a
single uniform bound, independent of the finite flag window and sample size.
-/
namespace E101.Process
open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {gap c B : ℝ} (S : Restart.Sample gap c B)

/-- Subset of the global name strip actually read in `F`. -/
def seenStripWires (g : Cell) (M : ℝ) (F : Finset Flag) : Finset S.W :=
  (stripWires S g M).filter fun w => ∃ i ∈ F, rootWire S g i = some w

theorem witness_card_le_seen (g : Cell) (M : ℝ) {F A : Finset Flag} (sub : A ⊆ F)
    (h : FinsetWitness (rootCode S g) M A) : A.card ≤ (seenStripWires S g M F).card := by
  have existsName (i : A) := (root_live_iff_wire S g i).1 (h.1 _ i.property).1
  let w (i : A) := (existsName i).choose
  have name (i : A) : rootWire S g i = some (w i) := (existsName i).choose_spec
  have maps : Set.MapsTo w (univ : Finset A) (seenStripWires S g M F) := by
    intro i _
    refine mem_filter.2 ⟨(mem_stripWires S g M _).2 ?_,i,sub i.property,name i⟩
    rw [← root_off_of_wire S g i (name i)]; exact (h.1 _ i.property).2
  have inj : Function.Injective w := by
    intro i j ew
    apply Subtype.ext
    by_contra ne
    have bit := (root_same_iff_wire S g i j).2 ⟨w j, (name i).trans (congrArg some ew), name j⟩
    exact Bool.eq_false_iff.1 (h.2 i.property j.property ne) bit
  simpa only [card_univ, Fintype.card_coe] using card_le_card_of_injOn w maps inj.injOn

/-- Exact consistency of the observable with *distinct labels* in the
source. This is an equality even if `F` contains many occurrences of a
single wire, unused flags, and flags outside the strip. -/
theorem distinct_eq_card_seen (g : Cell) (M : ℝ) (F : Finset Flag) :
    distinct (rootCode S g) M F = (seenStripWires S g M F).card := by
  apply Nat.le_antisymm
  · obtain ⟨A,sub,h,e⟩ := (le_distinct_iff (rootCode S g) M F _).1 le_rfl
    exact e.trans (witness_card_le_seen S g M sub h)
  · let T := seenStripWires S g M F
    have rep (w : T) : ∃ i ∈ F, rootWire S g i = some w.val := (mem_filter.1 w.property).2
    let f (w : T) := (rep w).choose
    have mem (w : T) : f w ∈ F := (rep w).choose_spec.1
    have name (w : T) : rootWire S g (f w) = some w.val := (rep w).choose_spec.2
    have inj : Function.Injective f := by
      intro w v e; apply Subtype.ext; apply Option.some.inj
      rw [← name w, e, name v]
    let A := univ.image f
    have sub : A ⊆ F := by rintro i hi; obtain ⟨w,_,rfl⟩ := mem_image.1 hi; exact mem w
    refine (le_distinct_iff ..).2 ⟨A,sub,⟨?_,?_⟩,?_⟩
    · intro i hi
      obtain ⟨w,_,rfl⟩ := mem_image.1 hi
      refine ⟨(root_live_iff_wire S g _).2 ⟨_,name w⟩, ?_⟩
      rw [root_off_of_wire S g _ (name w)]
      exact (mem_stripWires S g M _).1 (mem_filter.1 w.property).1
    · intro i hi j hj ne
      obtain ⟨w,_,rfl⟩ := mem_image.1 hi
      obtain ⟨v,_,rfl⟩ := mem_image.1 hj
      apply Bool.eq_false_iff.2
      intro e
      obtain ⟨u,h1,h2⟩ := (root_same_iff_wire S g _ _).1 e
      rw [name w] at h1; rw [name v] at h2
      exact ne (congrArg f (Subtype.ext (Option.some.inj (h1.trans h2.symm))))
    · exact le_of_eq (by simp only [A, card_image_of_injective _ inj, card_univ, Fintype.card_coe, T])

theorem distinct_le_stripWires (g : Cell) (M : ℝ) (F : Finset Flag) :
    distinct (rootCode S g) M F ≤ (stripWires S g M).card := by
  rw [distinct_eq_card_seen]; exact card_le_card (filter_subset ..)

theorem ListWitness.length_le_stripWires {g : Cell} {M : ℝ} {l : List Flag}
    (h : ListWitness (rootCode S g) M l) : l.length ≤ (stripWires S g M).card :=
  h.length_le_distinct.trans (distinct_le_stripWires S g M _)

theorem rootMean_mono {L : ℕ} {f f' : Cell → ℝ} (h : ∀ g ∈ rootWindow L, f g ≤ f' g) :
    rootMean L f ≤ rootMean L f' := div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

/-- Even if the test window of flags is selected *after* seeing the origin,
the same mean bound holds. -/
theorem rootMean_distinct_le {M : ℝ} (hM : 0 ≤ M) (F : Cell → Finset Flag) :
    rootMean S.L (fun g => (distinct (rootCode S g) M (F g) : ℝ)) ≤ B*(M+1) :=
  (rootMean_mono (fun g _ => (Nat.cast_le.mpr (distinct_le_stripWires S g M (F g)) :
    (distinct (rootCode S g) M (F g) : ℝ) ≤ (stripWires S g M).card))).trans (rootMean_stripWires_le S hM)

/-- Average length of any list of distinct representatives at each origin. -/
theorem rootMean_listWitness_le {M : ℝ} (hM : 0 ≤ M) (l : Cell → List Flag)
    (hl : ∀ g ∈ rootWindow S.L, ListWitness (rootCode S g) M (l g)) :
    rootMean S.L (fun g => ((l g).length : ℝ)) ≤ B*(M+1) :=
  (rootMean_mono (fun g hg => (Nat.cast_le.mpr ((hl g hg).length_le_stripWires S) :
    ((l g).length : ℝ) ≤ (stripWires S g M).card))).trans (rootMean_stripWires_le S hM)

/-- Expectation of the code-only distinct count, on *any* prescribed local
flag window (e.g. `l.toFinset` for any list `l`). -/
theorem integral_rootLaw_distinct_le {M : ℝ} (hM : 0 ≤ M) (F : Finset Flag) :
    ∫ x, (distinct x M F : ℝ) ∂(rootLaw S : Measure Code) ≤ B*(M+1) := by
  rw [integral_rootLaw]
  exact rootMean_distinct_le S hM (fun _ => F)

end
end E101.Process
