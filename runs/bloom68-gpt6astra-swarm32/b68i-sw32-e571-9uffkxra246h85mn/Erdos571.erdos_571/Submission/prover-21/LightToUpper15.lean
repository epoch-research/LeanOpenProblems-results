import Submission.CleanToUpper15
import Submission.NicePathBound27
import Submission.GlobalExtremalBound26

/-!
# The canonical light-path input for upper-bound integration

Locally good paths are precisely the short-good paths counted by the completed
`NicePathBound27` argument. For `AnchoredPaths.graph F k`, the branch length is
`k + 1`, the full path length is `k + 3`, and the vertex domain is `Fin (k + 4)`.
The bounds below require no positivity or monotonicity of the thresholds, no
heavy-path or abundance hypothesis, and no finiteness of the sides of `F`.
-/

namespace Erdos571.LightToUpper15

open SimpleGraph GoodPaths24

variable {A B V : Type*}

/-- Local goodness supplies the canonical `Nice` fields directly. The change
from a natural short length to its bounded `Fin` index needs no path casts. -/
theorem nice_of_mem_locallyGoodSequences [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f : ℕ → ℕ} {ell : ℕ} {p : Fin (ell + 3) → V}
    (hp : p ∈ locallyGoodSequences G f ell (ell + 2)) :
    NicePathCounts19.Nice G f ell (p 0) (p (Fin.last (ell + 2))) p := by
  obtain ⟨hpath, hgood⟩ := mem_locallyGoodSequences.mp hp
  refine ⟨hpath, rfl, rfl, ?_⟩
  intro j hj i
  exact hgood ⟨j, by omega⟩ hj i

/-- An explicit light-path count for every finite host, not necessarily
bipartite or nonempty. This applies the actual all-path counting theorem. -/
theorem card_locallyGoodSequences_le
    [Fintype V] [DecidableEq V] [Nontrivial (A ⊕ B)]
    (F : SimpleGraph (A ⊕ B)) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hupper : ∀ m : ℕ, (extremalNumber m F : ℝ) ≤ C * (m : ℝ) ^ r)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D k : ℕ) (f : ℕ → ℕ) (hdegree : ∀ v, G.degree v ≤ D)
    (hfree : (AnchoredPaths.graph F k).Free G) :
    ((locallyGoodSequences G f (k + 1) (k + 3)).card : ℝ) ≤
      ((NicePathBound27.lightFactor f k : ℝ) * C * (2 : ℝ) ^ r) *
        (Fintype.card V : ℝ) ^ 2 * (D : ℝ) ^ r := by
  exact NicePathBound27.card_le_all_rpow F hF hA hB r C hr hC hupper
    G D k f hdegree (locallyGoodSequences G f (k + 1) (k + 3))
    (fun _ hp => nice_of_mem_locallyGoodSequences hp) hfree

/-- The unrestricted light-path estimate implies the integration interface
with any predicate on thresholds. The old extremal constant is made pointwise
before counting, so the coefficient is uniform in host order and degree. -/
theorem lightPathBound_of_isBigO_for [Nontrivial (A ⊕ B)]
    (F : SimpleGraph (A ⊕ B)) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (r : ℝ) (hr : 0 ≤ r)
    (hupper : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (extremalNumber n F : ℝ)) (fun n : ℕ => (n : ℝ) ^ r))
    (k : ℕ) (P : (ℕ → ℕ) → Prop) :
    CleanToUpper15.LightPathBound (AnchoredPaths.graph F k) (k + 1) (k + 3) r P := by
  classical
  obtain ⟨C, hC, hpointwise⟩ := uniform_extremal_bound_of_isBigO F r hupper
  intro f _
  refine ⟨(NicePathBound27.lightFactor f k : ℝ) * C * (2 : ℝ) ^ r,
    by positivity, ?_⟩
  intro N D G _ hfree hdegree
  simpa only [Fintype.card_fin] using
    card_locallyGoodSequences_le F hF hA hB r C hr hC.le hpointwise
      G D k f hdegree hfree

/-- The canonical light-path input, with no restrictions on the thresholds.
All `k : ℕ` are allowed, including `k = 0`. -/
theorem lightPathBound_of_isBigO [Nontrivial (A ⊕ B)]
    (F : SimpleGraph (A ⊕ B)) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (r : ℝ) (hr : 0 ≤ r)
    (hupper : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (extremalNumber n F : ℝ)) (fun n : ℕ => (n : ℝ) ^ r))
    (k : ℕ) :
    CleanToUpper15.LightPathBound (AnchoredPaths.graph F k) (k + 1) (k + 3) r
      (fun _ => True) :=
  lightPathBound_of_isBigO_for F hF hA hB r hr hupper k (fun _ => True)

end Erdos571.LightToUpper15
