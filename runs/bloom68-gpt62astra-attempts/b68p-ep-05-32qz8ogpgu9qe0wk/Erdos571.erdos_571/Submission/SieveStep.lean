import Submission.SieveSegments
import Submission.SieveExtensions

/-! A full sieve step, simultaneously excluding heavy segments at every position of a
fixed length. The heavy-path rarity denominator pays for positions and extensions. -/
namespace Ex571.Sieve
open Finset

/-- The denominator that makes the total loss at this length cost at most half the
previous density lower bound. -/
def rarity (s j K Z : ℕ) : ℕ := 2*Z * (s-j+1) * K^(s-j)

open Classical in
theorem sieve_step {V : Type} [Fintype V] [Inhabited V] {G : SimpleGraph V}
    {K d s j B M Z : ℕ} {A : Finset (List V)} (hjs : j ≤ s) (deg : ∀ x, G.degree x ≤ K*d)
    (paths : Paths G s A) (bound : SegBound A s (j-1) B)
    (large : Fintype.card V * d^s ≤ Z*A.card)
    (small : ∀ T : Finset (List V), Paths G j T → SegBound T j (j-1) B → Rich T M →
      rarity s j K Z * T.card ≤ Fintype.card V * d^j) :
    ∃ A' : Finset (List V), Paths G s A' ∧ SegBound A' s j (max B M) ∧
      Fintype.card V * d^s ≤ (2*Z)*A'.card := by
  classical
  let S (i : ℕ) := A.image (Seg i j)
  let T (i : ℕ) := heavyPart (S i) M
  let loss (i : ℕ) := A.filter fun p => Seg i j p ∈ T i
  let I := range (s-j+1)
  let U := I.biUnion loss
  let A' := A \ U
  have sub : A' ⊆ A := sdiff_subset
  have pos (i : ℕ) : i ∈ I ↔ i+j ≤ s := by simp only [I, mem_range]; omega
  have cost (i : ℕ) (hi : i ∈ I) : (2*Z * (s-j+1)) * (loss i).card ≤ Fintype.card V * d^s := by
    have hij := (pos i).mp hi
    have ht := small (T i) (paths_shrink heavyPart_subset (segment_paths paths hij))
      (bound_shrink heavyPart_subset (segment_bound bound hij)) rich_heavyPart
    have hp : Paths G (j+(s-j)) (loss i) := by
      rw [Nat.add_sub_of_le hjs]; exact paths_shrink (filter_subset ..) paths
    have ext := extensions_bound deg j (s-j) i (by omega) hp (T := T i)
      (fun _ h => (mem_filter.mp h).2)
    calc
      _ ≤ (2*Z * (s-j+1)) * ((K*d)^(s-j) * (T i).card) := Nat.mul_le_mul_left _ ext
      _ = (rarity s j K Z * (T i).card) * d^(s-j) := by rw [rarity, mul_pow]; ac_rfl
      _ ≤ (Fintype.card V * d^j) * d^(s-j) := Nat.mul_le_mul_right _ ht
      _ = Fintype.card V * d^s := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjs]
  -- Bound the union by the number of positions times the largest positional loss.
  obtain ⟨b, hb, hmax⟩ := I.exists_max_image (fun i => (loss i).card) (by simp [I, nonempty_range_iff])
  have budget : (2*Z) * U.card ≤ Fintype.card V * d^s := calc
    _ ≤ (2*Z) * (I.card * (loss b).card) := Nat.mul_le_mul_left _ (card_biUnion_le_card_mul I loss _ hmax)
    _ = (2*Z * (s-j+1)) * (loss b).card := by simp only [I, card_range, mul_assoc]
    _ ≤ _ := cost b hb
  refine ⟨A', paths_shrink sub paths, ?_, ?_⟩
  · intro i l hlo hil hhi x y
    by_cases he : l = j
    · subst l
      apply le_trans _ (le_max_right B M)
      apply light_of_avoiding (S := S i) (image_subset_image sub)
      intro q hq hbad
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr
        ⟨i, (pos i).mpr hil, mem_filter.mpr ⟨sub hp, hbad⟩⟩)
    · exact ((bound_shrink sub bound) i l hlo hil (by omega) x y).trans (le_max_left ..)
  · have hcard : A.card ≤ A'.card + U.card := card_le_card_sdiff_add_card
    have twice : 2*(Fintype.card V * d^s) ≤ (2*Z)*A'.card + (2*Z)*U.card := calc
      _ ≤ 2*(Z*A.card) := Nat.mul_le_mul_left _ large
      _ = (2*Z)*A.card := (mul_assoc ..).symm
      _ ≤ (2*Z)*(A'.card+U.card) := Nat.mul_le_mul_left _ hcard
      _ = _ := Nat.mul_add ..
    omega

end Ex571.Sieve
