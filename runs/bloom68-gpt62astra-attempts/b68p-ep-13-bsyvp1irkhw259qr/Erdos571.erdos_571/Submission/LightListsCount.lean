import Submission.LightListsRecursion

/-! Discarding extensions of admissible heavy segments of the full path. -/
namespace T571.LightLists
open Finset SimpleGraph
open scoped Classical

/-- Number of tests (length and start), times a uniform degree-ratio loss. -/
private def loss (k l K : ℕ) := (k+1) * (l+1) * (K+1)^l

/-- Precision requested of the heavy-path bound; chosen before any light cutoffs. -/
def precision (k l K : ℕ) := (2 * 2^l) * loss k l K

theorem precision_pos (k l K : ℕ) : 0 < precision k l K := by
  unfold precision loss
  positivity

variable {X : Type} [Fintype X] {G : SimpleGraph X} {f : ℕ → ℕ}

/-- At a fixed tested position we only pay for steps *outside* the heavy block. -/
private theorem one_test {k l K d j a : ℕ} (hg : Almost G d K) (h : a+j ≤ l)
    (small : precision k l K * (bulky G f j).card ≤ Fintype.card X * d^j) :
    precision k l K * (extensions G l a j h (bulky G f j)).card ≤
      (K+1)^l * Fintype.card X * d^l := by
  have sumlen : j+(l-j) = l := by omega
  have hk : K^(l-j) ≤ (K+1)^l :=
    (Nat.pow_le_pow_left (Nat.le_succ K) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ ≤ precision k l K * ((bulky G f j).card * (K*d)^(l-j)) := Nat.mul_le_mul_left _
      (extensions_le G _ (fun x ↦ (hg x).2) l a j h _)
    _ = (precision k l K * (bulky G f j).card) * (K*d)^(l-j) := (mul_assoc ..).symm
    _ ≤ (Fintype.card X * d^j) * (K*d)^(l-j) := Nat.mul_le_mul_right _ small
    _ = K^(l-j) * Fintype.card X * (d^j * d^(l-j)) := by rw [mul_pow]; ring
    _ ≤ _ := by rw [← pow_add, sumlen]; gcongr

/-- With the chosen precision at most half the greedy path lower bound is lost. -/
theorem many_clean {k l K d : ℕ} (hg : Almost G d K) (hd : 2*l ≤ d)
    (small : ∀ j, 0 < j → j ≤ k → precision k l K * (bulky G f j).card ≤ Fintype.card X * d^j) :
    ∃ S : Finset (Seq X l), (∀ p ∈ S, IsPath G p ∧ Clean G f k p) ∧
      Fintype.card X * d^l ≤ (2 * 2^l) * S.card := by
  classical
  let T := Fin (k+1) × Fin (l+1)
  let test (b : T) : Finset (Seq X l) :=
    if h : 0 < b.1.val ∧ b.2.val+b.1.val ≤ l then extensions G l b.2.val b.1.val h.2 (bulky G f b.1.val)
    else ∅
  let bad := univ.biUnion test
  have per (b : T) : precision k l K * (test b).card ≤ (K+1)^l * Fintype.card X * d^l := by
    dsimp only [test]; split_ifs with h
    · exact one_test hg h.2 (small _ h.1 (by have := b.1.isLt; omega))
    · simp
  have total : precision k l K * bad.card ≤ loss k l K * (Fintype.card X * d^l) := by
    calc
      _ ≤ precision k l K * ∑ b, (test b).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ b, precision k l K * (test b).card := mul_sum ..
      _ ≤ ∑ _b : T, (K+1)^l * Fintype.card X * d^l := sum_le_sum (fun b _ ↦ per b)
      _ = _ := by simp [T, loss]; ring
  have discarded : (2 * 2^l) * bad.card ≤ Fintype.card X * d^l := by
    apply Nat.le_of_mul_le_mul_left (c := loss k l K) _ (by unfold loss; positivity)
    simpa only [precision, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using total
  let S := paths G l \ bad
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    obtain ⟨hs,hb⟩ := mem_sdiff.mp hp
    refine ⟨mem_paths.mp hs, clean_of_avoid G f (mem_paths.mp hs) ?_⟩
    intro j hj hk a h heavy
    let b : T := (⟨j, by omega⟩, ⟨a, by omega⟩)
    have valid : 0 < b.1.val ∧ b.2.val+b.1.val ≤ l := ⟨hj,h⟩
    apply hb (mem_biUnion.mpr ⟨b, mem_univ _, ?_⟩)
    dsimp only [test]
    rw [dif_pos valid]
    exact mem_extensions.mpr ⟨mem_paths.mp hs,heavy⟩
  · have hall : (paths G l).card ≤ S.card + bad.card := card_le_card_sdiff_add_card
    have h := (paths_many hg hd).trans (Nat.mul_le_mul_left _ hall)
    rw [Nat.mul_add] at h
    rw [Nat.mul_assoc] at discarded ⊢
    omega

end T571.LightLists
