import Submission.CircleCommonThird104
import Submission.SampledMark8

/-! # Both forward wires on a supported true collision -/

noncomputable section
namespace Erdos104.ESCapture.CircleThird
open Filter CircleCollisions8 ScalarProjection8
open scoped Classical IntermediateField

/-- On the given sampler of retained collisions, the projected support equations at
all three roles make each record's scalar triple a circuit over the stage field.
The output of both triples is the scalar of the same actual third primary. -/
theorem commonThird_support {I : Type*} {W : I → Type*} {U : Ultrafilter I} {N : I → ℕ}
    (M : (i : I) → Marks (W i)) (s : (i : I) → Finset (W i × W i))
    (S : Sampler U N (fun i => ↥(s i))) (τ : I → ℝ)
    {L : I → Type*} (lab : (i : I) → ↥(s i) → L i)
    (hg : Tendsto N U atTop) (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions)
    (hn : ∀ᶠ i in U, ∀ j : Fin 3, ((M i).sites.image ((M i).p j)).card ≤ N i)
    (ht : ∀ᶠ i in U, Set.InjOn (ell (τ i)) (↑(M i).pool))
    {D : ℕ} {F : I → Fin 3 → MvPolynomial (Fin 2) ℝ}
    (H : ∀ᶠ i in U, ∀ j : Fin 3, PrimaryEquationsOn (τ i) (F i j) D
      ((M i).sites.image ((M i).p j) : Set Pt)) :
    letI := S.baseTop ℂ
    CommonThird (FieldAt U ℂ) ((array M s τ lab).z S) (commonScalar M s S τ) := by
  let := S.baseTop ℂ
  have hn0 := hn.mono fun _ hi => hi 0
  have hz := third_transcendental M s S hg hs hn0 (fun _ => z)
    (.of_forall fun _ => z_injective.injOn)
  let u := (array M s τ lab).z S
  have hBoth (t : Fin 2) : IsAlgebraic (FieldAt U ℂ)⟮u (0,t), u (1,t)⟯ (commonScalar M s S τ) := by
    have hx := rolePair_independent M s S τ hg hs hn ht t 0 1 (by decide)
    have hu := center_transcendental M s S hg hs hn0 (fun _ => z)
      (.of_forall fun _ => z_injective.injOn) t
    have hz₂ : Transcendental (FieldAt U ℂ)
        (S.wire (fun r => z ((M r.1).p 2 (markAt r.2.val t)))) := by
      rw [wire_third_eq M s S hs (fun _ => z) t]
      exact hz
    have he : roleScalar M s S τ t 2 = commonScalar M s S τ :=
      wire_third_eq M s S hs (fun i p => (ell (τ i) p : ℂ)) t
    rw [← he]
    exact SampledMark8.forward_sigma M s S hs H t 0 1 2 (by decide)
      (hx.transcendental 0) (hx.transcendental 1) hz₂ hu
  exact commonThird_of_geometry M s S τ lab hg hs hn ht hBoth

end Erdos104.ESCapture.CircleThird
