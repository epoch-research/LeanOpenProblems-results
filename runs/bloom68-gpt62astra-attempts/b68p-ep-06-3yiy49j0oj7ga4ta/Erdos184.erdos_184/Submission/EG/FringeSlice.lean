import Submission.EG.FringeColors
import Submission.EG.FringeBounds
import Submission.EG.Long
import Submission.EG.Wedge

/-! Run both extraction phases in one primary color. The wedge phase sees
only the unpinned side; the frozen edges remain literal edges at pins. -/
namespace EG.Fringe
open Filter

/-- A disjoint batch/remainder split of one color, with bounds on the
remainder *away from pins* and on the combined two-phase batch family. -/
structure Slice (N : ℕ) (D : Edges ℕ) (X Z U : Finset ℕ) (col : ℕ → Fin 3)
    (B : Finset Batch) (Q : Finset ℕ) (M : Edges ℕ) : Prop where
  good : Batches B U col
  cover : batchEdges B ∪ M = D
  dj : Disjoint (batchEdges B) M
  pins : Q ⊆ X
  one : ∀ z ∈ Z, (adjIn M z (X \ Q)).card ≤ 1
  cap : ∀ x ∈ X \ Q, ((adjIn M x Z).card : ℝ) ≤ pw N 844
  npin : (Q.card : ℝ) ≤ pw N 720
  cost : (B.card : ℝ) ≤ 2 * pw N 997
  count : (batchCalls B : ℝ) ≤ 2 * pw N 1560
  width : ∀ b ∈ B, (b.paths.length : ℝ) ≤ pw N 700
  load : ∀ x, (batchLoad B x : ℝ) ≤ 2 * pw N 844

private lemma join_phases {N : ℕ} {D F A T : Edges ℕ} {X Z U Q : Finset ℕ}
    {col : ℕ → Fin 3} {L W : Finset Batch} (hn : 1 ≤ N) (hX : X ⊆ U) (hd : Disjoint U Z)
    (hl : LongOut N D X Z U col L Q F A) (hw : WedgeOut N A (X \ Q) Z U col W T) :
    Slice N D X Z U col (L ∪ W) Q (F ∪ T) := by
  have wa : batchEdges W ⊆ A := by rw [← hw.union_eq]; exact Finset.subset_union_left
  have ta : T ⊆ A := by rw [← hw.union_eq]; exact Finset.subset_union_right
  obtain ⟨la, fa⟩ := Finset.disjoint_union_left.mp hl.dj2
  have lw := la.mono_right wa
  have edges : batchEdges (L ∪ W) = batchEdges L ∪ batchEdges W := Finset.union_biUnion
  -- At an unpinned working endpoint, every remaining edge is a representative.
  have rep {x y : ℕ} (hx : x ∈ X \ Q) (he : s(x,y) ∈ F ∪ T) : s(x,y) ∈ T :=
    (Finset.mem_union.mp he).resolve_left fun hf => (Finset.mem_sdiff.mp hx).2
      (oriented hd hl.frozen (hX (Finset.mem_sdiff.mp hx).1) hf).1
  refine ⟨?_, ?_, ?_, hl.pins, ?_, ?_, hl.npin, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro b hb
      exact (Finset.mem_union.mp hb).elim (hl.good.valid b) (hw.good.valid b)
    · rw [Finset.coe_union]
      exact hl.good.dj.union hw.good.dj fun _ hb _ hc _ => lw.mono
        (Finset.subset_biUnion_of_mem Batch.edges hb) (Finset.subset_biUnion_of_mem Batch.edges hc)
  · rw [edges, ← hl.union_eq, ← hw.union_eq]; ac_rfl
  · rw [edges]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hl.dj1, la.mono_right ta⟩,
       Finset.disjoint_union_right.mpr ⟨(fa.mono_right wa).symm, hw.dj⟩⟩
  · intro z hz
    have sub : adjIn (F ∪ T) z (X \ Q) ⊆ adjIn T z (X \ Q) := by
      intro x hx
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      rw [Sym2.eq_swap] at he ⊢
      exact rep hx he
    exact (Finset.card_le_card sub).trans (hw.one z hz)
  · intro x hx
    have sub : adjIn (F ∪ T) x Z ⊆ adjIn A x Z := by
      intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz, ta (rep hx he)⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (hl.cap x (Finset.mem_sdiff.mp hx).1)
  · exact two_bound (Finset.card_union_le L W) hl.nbat hw.nbat
  · exact two_bound (sum_union_le L W fun b => b.paths.length) hl.calls
      (hw.calls.trans (pw_mono hn (by decide)))
  · intro b hb
    exact (Finset.mem_union.mp hb).elim
      (fun h => (hl.width b h).trans (pw_mono hn (by decide))) (hw.width b)
  · intro x
    exact two_bound (sum_union_le L W fun b => b.load x) (hl.load x) (hw.load x)

/-- Partition by the primary color. Within color `i` use `i+1` for routing
in both phases, and restrict the second degree bound to the active graph. -/
theorem eventually_slices : ∀ᶠ N : ℕ in atTop, ∀ (U Z : Finset ℕ) (G : Edges ℕ) (col : ℕ → Fin 3),
    Disjoint U Z → (U ∪ Z).card ≤ N → Between G U Z → MaxDeg G (U ∪ Z) (2 * pw N 995) →
    ∀ i : Fin 3, ∃ B Q M, Slice N (part G U Z col i) (side U col i) Z U col B Q M := by
  filter_upwards [long_phase, wedge_phase, eventually_ge_atTop (1 : ℕ)] with N long wedge hn
  intro U Z G col hd hcard hb hdeg i
  let X := side U col i
  let D := part G U Z col i
  have hX : X ⊆ U := side_sub
  have hXZ : X ∪ Z ⊆ U ∪ Z := Finset.union_subset_union_left hX
  have degD : MaxDeg D (X ∪ Z) (2 * pw N 995) := Long.degree_mono hdeg part_sub hXZ
  have different (j : Fin 3) : j ≠ j + 1 := by fin_cases j <;> decide
  have omitted (x : ℕ) (hx : x ∈ X) : col x ≠ i + 1 :=
    fun h => different i ((mem_side.mp hx).2.symm.trans h)
  obtain ⟨L, Q, F, A, hl⟩ := long X Z U D col (i+1) omitted hX hd
    ((Finset.card_le_card hXZ).trans hcard) (part_between hd hb i) degD
  have aD : A ⊆ D := by rw [← hl.union_eq]; exact Finset.subset_union_right
  have liveX : X \ Q ⊆ X := Finset.sdiff_subset
  obtain ⟨W, T, hw⟩ := wedge (X \ Q) Z U A col (i+1) (fun x hx => omitted x (liveX hx))
    (liveX.trans hX) hd hl.active (Long.degree_mono degD aD (Finset.union_subset_union_left liveX))
    hl.size (fun x hx => hl.cap x (liveX hx))
  exact ⟨L ∪ W, Q, F ∪ T, join_phases hn hX hd hl hw⟩

end EG.Fringe
