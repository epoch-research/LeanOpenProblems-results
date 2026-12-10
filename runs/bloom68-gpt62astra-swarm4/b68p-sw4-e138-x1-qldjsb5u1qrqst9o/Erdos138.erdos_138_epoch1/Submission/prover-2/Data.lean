import Submission.Shapes

/-! Finite sets of labels observed on a word. -/
namespace AP138
noncomputable def observed {Z : Type*} {k : ℕ} (w : Fin k → Z) (e : Fin k → ℕ) :
    Finset (Z × ℕ) := by classical exact Finset.univ.image fun t ↦ (w t, e t)

def residue {Z : Type*} {k : ℕ} (w : Fin k → Z) (e : Fin k → ℕ) (p : Z → ℕ) : Fin k → ℕ :=
  fun t ↦ e t % p (w t)

@[simp] lemma pair_mem_observed {Z : Type*} {k : ℕ} (w : Fin k → Z) (e : Fin k → ℕ) (t : Fin k) :
    (w t, e t) ∈ observed w e := by classical exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

lemma card_observed_le {Z : Type*} {k : ℕ} (w : Fin k → Z) (e : Fin k → ℕ) :
    (observed w e).card ≤ k := by classical exact (Finset.card_image_le).trans_eq (by simp)
end AP138
