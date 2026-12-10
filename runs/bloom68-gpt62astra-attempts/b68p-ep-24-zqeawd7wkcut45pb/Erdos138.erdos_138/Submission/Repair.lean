import Submission.TagCount
import Submission.Tables
import Submission.Blocks

/-!
# From classified progressions to a Boolean word

Only traces realized by valid progressions are sent to the repair table. The
larger affine trace cover is used solely to count the unbalanced family.
-/

namespace E138

open Finset

/-- A single coarse table balances every injective short joint-tag trace. -/
theorem short_table {M D G H s : ℕ} (P : Fin G → ℕ) (C : Finset ℝ) (hs : 128 ≤ s)
    (htag : tagBound G D H C.card s ≤ 2 ^ (s / 128)) :
    ∃ b : JointTag G D → Bool, ∀ x v : ℕ,
      Function.Injective (fun i : Fin s => jointTag M D G H P C (x + i.val * v)) →
      ∀ c : Bool, s ≤ 16 * ((univ : Finset (Fin s)).filter fun i =>
        b (jointTag M D G H P C (x + i.val * v)) = c).card := by
  classical
  obtain ⟨A, hA, hm⟩ := joint_traces M D G H s P C
  obtain ⟨b, hb⟩ := coarse_table hs A (hA.trans htag)
  exact ⟨b, fun x v => hb _ (hm x v)⟩

set_option linter.unusedVariables.funArgs false in
/-- If every unbalanced valid progression has an affine lift and the repair
budget is less than one, XOR correction gives a word with no monochromatic
valid progression. The short length `s` is only needed upstream of `hclass`. -/
theorem word_of_classification {M D G H k s q : ℕ} (P : Fin G → ℕ) (C : Finset ℝ)
    (hM : 2 ≤ M) (hk : 2 ≤ k) (hq : 2 ≤ q) (b : JointTag G D → Bool)
    (hclass : ∀ a d : ℕ, 0 < d → a + (k - 1) * d < M ^ D →
      ¬ Balanced (b ∘ jointTag M D G H P C) k a d →
      ∃ u v : Fin D → ℝ, (∀ j, 0 ≤ u j ∧ u j < 1) ∧ (∀ j, |v j| ≤ 1) ∧
        ∀ (j : Fin D) (i : Fin k), y M j (a + i.val * d) = u j + (i.val : ℝ) * v j)
    (hbudget : 2 * ((M ^ D : ℕ) : ℝ) ^ 2 * (1 / (q : ℝ)) ^ (k / 128) +
      2 * (repairBound M D G H C.card k : ℝ) * (1 - 1 / (q : ℝ)) ^ (k / 2) < 1) :
    ∃ f : ℕ → Bool, ∀ a d : ℕ, 0 < d → a + (k - 1) * d < M ^ D →
      ∀ c : Bool, ¬ ∀ i : Fin k, f (a + i.val * d) = c := by
  classical
  let N := M ^ D
  let pairs := (range N ×ˢ range N).filter fun p => 0 < p.2 ∧ p.1 + (k - 1) * p.2 < N
  have mem_pairs (p : ℕ × ℕ) : p ∈ pairs ↔ 0 < p.2 ∧ p.1 + (k - 1) * p.2 < N := by
    refine ⟨fun hp => (mem_filter.mp hp).2, fun hp => mem_filter.mpr ⟨?_, hp⟩⟩
    have hend := hp.2
    have : p.2 ≤ (k - 1) * p.2 := Nat.le_mul_of_pos_left _ (by omega)
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  let bits := b ∘ jointTag M D G H P C
  let tr (p : ℕ × ℕ) (i : Fin k) :=
    (bits (p.1 + i.val * p.2), fineKey M D k (p.1 + i.val * p.2))
  let bal (p : ℕ × ℕ) := Balanced bits k p.1 p.2
  let R := (pairs.filter bal).image tr
  let S := (pairs.filter fun p => ¬ bal p).image tr
  have hall : R ∪ S = pairs.image tr := by
    dsimp only [R, S]
    rw [← image_union, filter_union_filter_not_eq]
  have hR : R.card ≤ N ^ 2 := calc
    R.card ≤ (pairs.filter bal).card := card_image_le
    _ ≤ pairs.card := card_filter_le ..
    _ ≤ (range N ×ˢ range N).card := card_filter_le ..
    _ = N ^ 2 := by simp [pow_two]
  obtain ⟨cover, hc, hm⟩ := repair_traces M D G H k P C b (by omega)
  have hS : S ⊆ cover := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    obtain ⟨hp, hnb⟩ := mem_filter.mp hp
    obtain ⟨hd, hend⟩ := (mem_pairs p).mp hp
    exact hm p.1 p.2 (hclass p.1 p.2 hd hend hnb)
  have hcap : ∀ w ∈ R ∪ S, ∀ x, (univ.filter fun i => (w i).2 = x).card ≤ 2 := by
    intro w hw x
    rw [hall] at hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    obtain ⟨hd, hend⟩ := (mem_pairs p).mp hp
    exact fineKey_cap hM hd hend x
  have hbal : ∀ w ∈ R, ∀ c : Bool, k ≤ 64 * (univ.filter fun i => (w i).1 = c).card := by
    intro w hw c
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hp).2 c
  have hR' : (R.card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hR
  have hS' : (S.card : ℝ) ≤ (repairBound M D G H C.card k : ℝ) := by
    exact_mod_cast (card_le_card hS).trans hc
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hp : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr (by
    simpa only [one_div] using inv_le_one_of_one_le₀ hq')
  obtain ⟨flip, hflip⟩ := repair_table (by omega : 0 < k) R S hcap hbal q hq (by
    refine lt_of_le_of_lt ?_ hbudget
    gcongr)
  refine ⟨fun n => Bool.xor (bits n) (flip (fineKey M D k n)), fun a d hd hend => ?_⟩
  have hw : tr (a, d) ∈ R ∪ S := by
    rw [hall]
    exact mem_image_of_mem tr ((mem_pairs (a, d)).mpr ⟨hd, hend⟩)
  exact hflip _ hw

end E138
