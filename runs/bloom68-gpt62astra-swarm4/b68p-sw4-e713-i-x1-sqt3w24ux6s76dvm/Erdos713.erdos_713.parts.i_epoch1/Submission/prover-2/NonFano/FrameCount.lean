import Submission.NonFano.NFFrameExceptions
import Submission.NonFano.NFFrameClean

/-! # Fano frames in an ordinary graph with small pair defect

No four-cycle restriction is made. The budget `badMass` pays for pairs with
nonunique or missing joins and meets, including repeated labels. Ordinary
point/line collisions are excluded by charging adjacent pairs of point
roles. The staged fiber estimates are in `NFFrameFibers`; the ordinary
shortened non-Fano copy is constructed in `NFFrameClean`.
-/
namespace NonFano.Geo
open SimpleGraph FrameCount
open scoped Classical

/-- Absorb the `n³D` cost of two adjacent base labels. When `D² < n` the
number of covered pairs can be bounded by the number of two-step walks. -/
private lemma absorb_arc_cost (n D b : ℕ) (cover : n^2 ≤ b + n * D^2) :
    (b+n*D)*(n^2+D^4) ≤ 2*(b*(n^2+D^4) + n^2*D^3 + n*D^5) := by
  have h : n*D*n^2 ≤ b*n^2+n^2*D^3 := by
    by_cases hs : n ≤ D^2
    · calc
        n*D*n^2 = n^2*(n*D) := by ring
        _ ≤ n^2*(D^2*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right D hs)
        _ ≤ _ := by ring_nf; omega
    · have hD : D ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans (le_of_not_ge hs)
      have hm := Nat.mul_le_mul_right b (Nat.mul_le_mul_left n hD)
      calc
        n*D*n^2 ≤ n*D*(b+n*D^2) := Nat.mul_le_mul_left _ cover
        _ = (n*D)*b+n^2*D^3 := by ring
        _ ≤ _ := by ring_nf at hm ⊢; omega
  calc
    _ = b*(n^2+D^4)+n*D*n^2+n*D^5 := by ring
    _ ≤ b*(n^2+D^4)+(b*n^2+n^2*D^3)+n*D^5 :=
      Nat.add_le_add_right (Nat.add_le_add_left h _) _
    _ ≤ _ := by ring_nf; omega

/-- Explicit bound, also valid for `n = 0` or `D = 0`. -/
theorem frameCount_lower_explicit (n D : ℕ) (G : SimpleGraph (Fin n))
    (hf : pattern.Free G) (deg : ∀ x, G.degree x ≤ D) :
    n^4 ≤ frames G + 146 * (badMass G * (n^2 + D^4) + n^2*D^3 + n*D^5) := by
  obtain ⟨L⟩ := listing_exists deg
  have hc : n^2 ≤ badMass G + n*D^2 := by simpa using coverage G L
  have he : unitCost G D ≤ 2*(badMass G*(n^2+D^4)+n^2*D^3+n*D^5) := by
    simpa only [unitCost,Fintype.card_fin] using absorb_arc_cost n D (badMass G) hc
  have hq := clean_count deg
  rw [Fintype.card_fin] at hq
  calc
    n^4 ≤ count (Clean G) + 73 * unitCost G D := hq
    _ ≤ frames G + 73 * (2*(badMass G*(n^2+D^4)+n^2*D^3+n*D^5)) :=
      Nat.add_le_add (clean_le_frames hf) (Nat.mul_le_mul_left _ he)
    _ = _ := by ring

/-- Core frame-count inverse: in a pattern-free ordinary simple graph,
almost all ordered bases produce distinct good Fano frames when
`D = O(√n)` and `badMass G = o(n²)`. -/
theorem frameCount_lower : ∃ C : ℕ, ∀ (n D : ℕ) (G : SimpleGraph (Fin n)),
    NonFano.pattern.Free G → (∀ x, G.degree x ≤ D) →
    n^4 ≤ frames G + C * (badMass G * (n^2 + D^4) + n^2*D^3 + n*D^5 + n^2) := by
  refine ⟨146,fun n D G hf deg => (frameCount_lower_explicit n D G hf deg).trans ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _

end NonFano.Geo
