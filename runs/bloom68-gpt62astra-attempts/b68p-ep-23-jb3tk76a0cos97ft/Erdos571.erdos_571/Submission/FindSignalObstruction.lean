import Submission.FindSignalPositions
import Submission.ChainPin

/-! # Why the finite family obstructs every nonempty set of free roles

Call roles outside `U` known. Without a detecting position, every short path
with known ends has an extra known interior point: otherwise the whole path
would detect. `PathIn.one_pin` then closes the path by length induction.
Likewise an interval with known roots and an unknown point must have an
extra known nonroot. Apply `Word.one_pin` using shorter intervals and the
already closed paths. On the full interval this would make even `U` known.
-/
namespace E571.FindSignal
open Finset SimpleGraph Abundance Chain Chain.Piece

variable {W : Word} {U : Finset W.Vertex}

/-- State pinnedness on role names so that changing the ambient piece
(e.g. by restriction or saturation) does not change the predicate. -/
private def Known (U : Finset W.Vertex) (x : Role) : Prop :=
  ∀ hx : x ∈ W.shape.verts W.k, (⟨x,hx⟩ : W.Vertex) ∉ U

private lemma known_iff (v : W.Vertex) : Known U v.val ↔ v ∉ U :=
  ⟨fun h => h v.property, fun h _ => h⟩

private abbrev NoDetector (W : Word) (U : Finset W.Vertex) :=
  ¬ ∃ p ∈ positions W, p.Detects U

/-- If there is no extra pin, all (nonempty) internal coordinates are free. -/
private lemma path_detects {j : ℕ} (p : PathIn W.shape W.k j) (hj : 2 ≤ j)
    (left : Known U (p.atPos 0)) (right : Known U (p.atPos j))
    (free : ∀ i, 0 < i → i < j → ¬Known U (p.atPos i)) : (pathPos W p.copy).Detects U := by
  refine ⟨⟨(⟨1, by omega⟩ : Fin (j+1)), ?_⟩, ?_, ?_⟩
  · change (⟨1,_⟩ : Fin (j+1)) ∉ ends j
    rw [mem_ends]; dsimp; omega
  · intro v hv
    change Fin (j+1) at v
    change v ∉ ends j at hv
    rw [mem_ends] at hv
    have bound := v.isLt
    by_contra h
    exact free v.val (by omega) (by omega) ((known_iff (p.copy v)).mpr h)
  · intro v hv
    apply (known_iff (p.copy v)).mp
    change Known U (p.atPos v.val)
    rcases mem_ends.mp hv with h|h <;> rw [h] <;> assumption

private lemma close_paths (no : NoDetector W U) (j : ℕ) :
    ∀ p : PathIn W.shape W.k j, p.IsTest → Known U (p.atPos 0) → Known U (p.atPos j) →
      ∀ d ≤ j, Known U (p.atPos d) := by
  classical
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro p test left right
    obtain ⟨i,hi,hj,pin⟩ : ∃ i, 0 < i ∧ i < j ∧ Known U (p.atPos i) := by
      by_contra! free
      exact no ⟨_, path_mem p test, path_detects p test.1 left right free⟩
    apply p.one_pin left right ⟨hi,hj⟩ pin
    intro a t hat ht htj left' right'
    apply ih t htj (p.restrict a t hat) ⟨ht,htj.le.trans test.2⟩ _ right'
    simpa only [PathIn.restrict, Nat.add_zero] using left'

/-- All positions rooted at known roles close under the assumption of no
detector. The strict interval rule decreases the payload width `h-l` (no
comparison of the sizes of the saturated spines is needed). -/
private lemma close_intervals (no : NoDetector W U) (m : ℕ) : ∀ {l h}, h-l = m →
    W.Valid l h → W.RootsKnown l h (Known U) → ∀ x ∈ (W.tile l h).verts W.k, Known U x := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro l h size ok roots v hv
    by_contra unknown
    -- `v` witnesses a nonempty interior. If there were no extra known
    -- nonroot, this very interval (possibly the full word) would detect.
    obtain ⟨x,hx,hn,pin⟩ : ∃ x ∈ (W.tile l h).verts W.k, ¬W.TestRoot l h x ∧ Known U x := by
      by_contra! free
      apply no
      refine ⟨_, tile_mem ok, ⟨⟨⟨v,hv⟩, fun hr => unknown (roots v hv (mem_roots.mp hr))⟩, ?_, ?_⟩⟩
      · intro z hz
        by_contra hfixed
        exact free z.val z.property (fun hr => hz (mem_roots.mpr hr))
          ((known_iff ((tilePos W ok).place z)).mpr hfixed)
      · intro z hz
        exact (known_iff ((tilePos W ok).place z)).mp (roots z.val z.property (mem_roots.mp hz))
    apply unknown
    apply Word.one_pin ok _ roots hx hn pin v hv
    constructor
    · intro j p ht
      exact close_paths no j (p.mono (W.tile_subset_shape ok)) ht
    · intro a b hla hab hbh strict root'
      exact ih (b-a) (by rcases strict with hs|hs <;> omega) rfl
        ⟨ok.1.trans hla,hab,hbh.trans ok.2.2⟩ root'

open scoped Classical in
/-- The roots, the placements, and the unknown set are all on the original
word; no admissibility or extra pin is required. -/
theorem obstructs (W : Word) : Obstructs W.roots (positions W) := by
  classical
  intro U sub hu
  by_contra no
  have roots : W.RootsKnown W.start W.stop (Known U) := by
    intro x _ hr hx hU
    have perm : Permanent W.k x := by simpa [Word.TestRoot] using hr
    -- Match the complement in the (polymorphic) definition of `Obstructs`.
    let _ : DecidableEq W.Vertex := Classical.decEq _
    exact (mem_compl.mp (sub hU)) (mem_roots.mpr perm)
  obtain ⟨v,hv⟩ := hu
  exact (known_iff v).mp (close_intervals no _ rfl W.valid_full roots v.val
    (by simpa only [W.tile_full] using v.property)) hv

end E571.FindSignal
