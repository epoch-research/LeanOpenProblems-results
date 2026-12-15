import Submission.GapWilsonDeficit

/-!
A fixed gap yields distinct backwards-repeated endpoints.  The result is
finite and does not establish the asymptotic conjecture.
-/

open Finset

namespace Erdos478

/-- Positive starting indices of collisions at a fixed gap. -/
def positiveGapCollisions (p d : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (p - d)).filter
    (fun n => n.factorial % p = (n + d).factorial % p)

/-- Their upper endpoints. -/
def positiveGapEndpoints (p d : ℕ) : Finset ℕ :=
  (positiveGapCollisions p d).image (fun n => n + d)

theorem positiveGapEndpoints_card (p d : ℕ) :
    (positiveGapEndpoints p d).card = (positiveGapCollisions p d).card := by
  unfold positiveGapEndpoints
  apply Finset.card_image_of_injective
  intro a b h
  change a + d = b + d at h
  omega

/-- A collision at a positive gap removes one image index, and these
    deletions are distinct for distinct starting indices. -/
theorem factorialSupport_add_positiveGapCollisions_le (p d : ℕ) (hd : 0 < d) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card +
      (positiveGapCollisions p d).card ≤ p - 1 := by
  classical
  let s := Finset.Ico 1 p
  let r := positiveGapEndpoints p d
  let f : ℕ → ℕ := fun n => n.factorial % p
  have hr : r ⊆ s := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hm' := Finset.mem_filter.mp hm
    have hmrange := Finset.mem_Ico.mp hm'.1
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hrep : ∀ n ∈ r, ∃ m ∈ s, m < n ∧ f m = f n := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hm' := Finset.mem_filter.mp hm
    have hmrange := Finset.mem_Ico.mp hm'.1
    exact ⟨m, Finset.mem_Ico.mpr ⟨hmrange.1, by omega⟩, by omega, hm'.2⟩
  have h := card_image_add_card_le_of_backward_repeats s r f hr hrep
  have hc : r.card = (positiveGapCollisions p d).card := positiveGapEndpoints_card p d
  rw [hc] at h
  simpa only [s, f, Nat.card_Ico] using h

end Erdos478
