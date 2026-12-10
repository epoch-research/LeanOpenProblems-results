import Submission.SnapshotRing
import Submission.LabeledCutoff

/-! # Keeping the original chart labels at an ordinary specialization

Only the ordinary split coordinates are conjugate. The generic coordinates below are
literally those of the supplied chart; no injectivity across the two rosters is needed.
-/

namespace Erdos104.SnapshotRing
open CoalescentFrame SeedSnapModel CurveDiagram
open scoped ComplexConjugate

variable {I J K : Type*} [Field K] {v : I ⊕ J → Split K}

/-- Use the chart's own subring, homomorphism and lifts on *both* ordinary rosters. -/
def Paired.toPairEval {s : I ⊕ J → Split ℂ} (p : Paired v s)
    (real : ∀ l, (s l).w = conj (s l).z)
    (sites : Function.Injective (fun i : I ↦ (s (.inl i)).z))
    (centers : Function.Injective (fun j : J ↦ (s (.inr j)).z)) :
    PairEval (fun l ↦ (v l).z) (fun l ↦ (v l).w) :=
  PairEval.of_arrays p.ring p.ev p.z p.w (fun l ↦ (s l).z)
    p.genZ p.genW p.realZ (fun l ↦ (p.realW l).trans (real l)) sites centers

/-- A paired snapshot at one actual time and the pin and chord conclusions of
`SeedSnapModel.exists_model` give a diagram on the original slots. The pinned spoke must
itself be marked; `inc i₁ j₁` alone would not say that for an arbitrary incidence relation. -/
noncomputable def Paired.toLabeled [Algebra ℂ K] {inc : I → J → Prop} {A : RealFamily inc}
    {i₀ i₁ : I} {j₁ : J} {t : ℕ} (p : Paired v (A.snap i₀ i₁ j₁ t))
    (slot : J → Fin 3 → I) (hit : ∀ j k, inc (slot j k) j) (mark : ∃ k, slot j₁ k = i₁)
    (pin : Pinned i₀ i₁ j₁ inc v)
    (moving : ∀ j j' : J, j ≠ j' → ∀ a : ℂ,
      chord (v (.inr j)) (v (.inr j')) ≠ algebraMap ℂ K a) : Labeled K slot := by
  have hsp : inc i₁ j₁ := by obtain ⟨k, rfl⟩ := mark; exact hit _ k
  have sep := snap_separate i₀ i₁ j₁ A hsp t
  exact {
    z := fun l ↦ (v l).z
    w := fun l ↦ (v l).w
    paired := p.toPairEval (A.snap_real i₀ i₁ j₁ hsp t) sep.zp sep.zq
    hit := fun j k ↦ pin.incidences _ _ (hit j k)
    origin := ⟨i₀, pin.zero_z, pin.zero_w⟩
    spoke := by obtain ⟨k, rfl⟩ := mark; exact ⟨j₁, k, pin.one_spoke⟩
    avoids := moving }

end Erdos104.SnapshotRing
