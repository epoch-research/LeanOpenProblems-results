import Submission.FixedScores

/-! # A single common class of a dense pair-capped family

When the two labels of each mark have the same class, their class may still
vary with the mark. Average the total number of labels of each class against
its number of marks, then apply the pair cap in the selected class.
-/

namespace Erdos104.AlikeQuota

open Finset

/-- Uniform density loss for retaining one common class; positive even for zero parameters. -/
def commonCost (j d : ℕ) : ℕ := d * j ^ 2 + 1

/-- A class which uses few labels relative to its mass must itself carry many marks. -/
private theorem class_bound {n j d s t m : ℕ} (hm : 0 < m) (cap : m ≤ d * (s * t))
    (efficient : n * (s + t) ≤ 2 * j * m) : n ^ 2 ≤ d * j ^ 2 * m := by
  apply Nat.le_of_mul_le_mul_right (c := 4 * m) _ (by positivity)
  calc
    n ^ 2 * (4 * m) ≤ n ^ 2 * (4 * (d * (s * t))) := by gcongr
    _ = d * n ^ 2 * (4 * s * t) := by ring
    _ ≤ d * n ^ 2 * (s + t) ^ 2 := Nat.mul_le_mul_left _ (four_mul_le_sq_add s t)
    _ = d * (n * (s + t)) ^ 2 := by ring
    _ ≤ d * (2 * j * m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left efficient 2)
    _ = d * j ^ 2 * m * (4 * m) := by ring

variable {E A B C X : Type*}

/-- Extract marks on which both class maps have a single value, with a loss
controlled only by the given density and the pair cap. -/
theorem common (S : Finset E) (a : E → A) (b : E → B) (c : E → C) (u : B → X) (v : C → X)
    {n d j : ℕ} (hn : 0 < n) (wn : PolarScores.width S b c a ≤ n)
    (rich : n ^ 2 ≤ j * S.card) (bc : PolarScores.Cap S b c d)
    (same : ∀ e ∈ S, u (b e) = v (c e)) :
    ∃ M ⊆ S, ∃ χ : X, n ^ 2 ≤ commonCost j d * M.card ∧
      ∀ e ∈ M, u (b e) = χ ∧ v (c e) = χ := by
  classical
  let label (e : E) := u (b e)
  let K := S.image label
  let M (χ : X) := S.filter fun e => label e = χ
  let Bs (χ : X) := (S.image b).filter fun i => u i = χ
  let Cs (χ : X) := (S.image c).filter fun i => v i = χ
  have mass : S.card = ∑ χ ∈ K, (M χ).card := card_eq_sum_card_image label S
  have hB : ∑ χ ∈ K, (Bs χ).card ≤ n :=
    (sum_card_fiberwise_eq_card_filter (S.image b) K u).trans_le
      ((card_filter_le ..).trans (max_le_iff.mp wn).1)
  have hC : ∑ χ ∈ K, (Cs χ).card ≤ n :=
    (sum_card_fiberwise_eq_card_filter (S.image c) K v).trans_le
      ((card_filter_le ..).trans (max_le_iff.mp (max_le_iff.mp wn).2).1)
  have nonempty : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hn 2).trans_le rich))
  have avg : ∑ χ ∈ K, n * ((Bs χ).card + (Cs χ).card) ≤ ∑ χ ∈ K, 2 * j * (M χ).card := calc
    _ = n * ((∑ χ ∈ K, (Bs χ).card) + ∑ χ ∈ K, (Cs χ).card) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ n * (n + n) := Nat.mul_le_mul_left _ (Nat.add_le_add hB hC)
    _ = 2 * n ^ 2 := by ring
    _ ≤ 2 * (j * S.card) := Nat.mul_le_mul_left _ rich
    _ = _ := by rw [← mul_sum, ← mass, mul_assoc]
  obtain ⟨χ, hχ, efficient⟩ := exists_le_of_sum_le (nonempty.image label) avg
  have fixed (e : E) (he : e ∈ M χ) : u (b e) = χ ∧ v (c e) = χ := by
    obtain ⟨hs, hx⟩ := mem_filter.mp he
    exact ⟨hx, (same e hs).symm.trans hx⟩
  have maps (e : E) (he : e ∈ M χ) : (b e, c e) ∈ Bs χ ×ˢ Cs χ := by
    have hs := (mem_filter.mp he).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hs, (fixed e he).1⟩,
      mem_filter.mpr ⟨mem_image_of_mem _ hs, (fixed e he).2⟩⟩
  have fibers (p : B × C) (_ : p ∈ Bs χ ×ˢ Cs χ) :
      ((M χ).filter fun e => (b e, c e) = p).card ≤ d := by
    apply (card_le_card ?_).trans (bc p.1 p.2)
    intro e he
    obtain ⟨he, hp⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  have cap : (M χ).card ≤ d * ((Bs χ).card * (Cs χ).card) := by
    simpa only [card_product] using card_le_mul_card_image_of_maps_to maps d fibers
  have hm : 0 < (M χ).card := by
    obtain ⟨e, he, hx⟩ := mem_image.mp hχ
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩⟩
  exact ⟨M χ, filter_subset .., χ,
    (class_bound hm cap efficient).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), fixed⟩

end Erdos104.AlikeQuota
