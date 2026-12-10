import Submission.InverseTubeLaw
import Submission.FrameForm
import Submission.FlatLaw773
import Submission.FlatSymmetry773

/-! # One physical slot suffices on the flat frame law

The word indices below are physical, not the order of the formal arguments of
`FrameForm.form`. No transitivity of tubes or of a selected peak host is needed:
relabel the *input words* of the one-slot inverse, before it chooses a tube.
-/

namespace Erdos773.InverseTubeLaw
open Filter

/-- Exactly `TubeInverse` with the requested slot fixed in advance. -/
def TubeInverseAt (N : ℕ → ℕ) (T : (k : ℕ) → Words (N k) → ℝ) (i : Fin 4) : Prop :=
  ∀ (s : ℕ → ℕ), StrictMono s → ∀ (w : (k : ℕ) → Words (N (s k))),
    (∀ k, Bounded (w k)) → ∀ (D : ℕ → ℝ), Slow (N ∘ s) D →
    (∀ k, 1 / D k ≤ |T (s k) (w k)|) →
      ∃ K : ℕ → ℝ, Slow (N ∘ s) K ∧ ∀ᶠ k in atTop, Tube (w k i) (K k)

/-- The actual weighted, genuinely masked count, evaluated on physical words. -/
noncomputable def flatPhysical (n : ℕ) (P : Finset ℕ) (S V : ℕ) (w : Words n) : ℝ :=
  FrameForm.form n (FlatLaw.support P S V) (FlatLaw.weight P S V) FlatLaw.z
    (w 0) (w 1) (w 3) (w 2)

/-- In the physical order each word is extended at its own absolute root. -/
theorem flatPhysical_eq_sum (n : ℕ) (P : Finset ℕ) (S V : ℕ) (w : Words n) :
    flatPhysical n P S V w = ∑ u ∈ FlatLaw.support P S V,
      FlatSymmetry.value P S V (fun j => DenseRoots.evenExt (w j)) u :=
  FrameForm.form_apply n (FlatLaw.support P S V) (FlatLaw.weight P S V) FlatLaw.z
    (w 0) (w 1) (w 3) (w 2)

/-- Exact count invariance, with the original support, weights and mask. -/
theorem flatPhysical_relabel (n : ℕ) (P : Finset ℕ) (S V : ℕ) (w : Words n) (a b : Bool) :
    flatPhysical n P S V (w ∘ FlatSymmetry.perm a b) = flatPhysical n P S V w := by
  rw [flatPhysical_eq_sum, flatPhysical_eq_sum]
  exact FlatSymmetry.law_symm P S V (FlatLaw.support P S V) (fun _ => FlatLaw.mem_support)
    a b (fun j => DenseRoots.evenExt (w j))

/-- Turn a fixed-slot inverse into literal f236 on any presentation `T` of the
physical count. The two permutation bits depend on `i,j`, not on `k`. Thus the
same subsequence and hit budget work, and the returned `K` needs no adjustment. -/
theorem tubeInverse_of_oneSlot {N : ℕ → ℕ} {T : (k : ℕ) → Words (N k) → ℝ}
    (P : ℕ → Finset ℕ) (S V : ℕ → ℕ)
    (hT : ∀ k w, T k w = flatPhysical (N k) (P k) (S k) (V k) w)
    (i : Fin 4) (hi : TubeInverseAt N T i) : TubeInverse N T := by
  have hrel (k : ℕ) (w : Words (N k)) (a b : Bool) : T k (w ∘ FlatSymmetry.perm a b) = T k w :=
    (hT k _).trans ((flatPhysical_relabel _ _ _ _ w a b).trans (hT k w).symm)
  intro s hs w hw D hD hit j
  obtain ⟨a, b, hij⟩ := FlatSymmetry.transitive i j
  have hb (k : ℕ) : Bounded (w k ∘ FlatSymmetry.perm a b) := fun l => hw k (FlatSymmetry.perm a b l)
  have hit' (k : ℕ) : 1 / D k ≤ |T (s k) (w k ∘ FlatSymmetry.perm a b)| := by
    rw [hrel]; exact hit k
  simpa only [Function.comp_apply, hij] using
    hi s hs (fun k => w k ∘ FlatSymmetry.perm a b) hb D hD hit'

end Erdos773.InverseTubeLaw
