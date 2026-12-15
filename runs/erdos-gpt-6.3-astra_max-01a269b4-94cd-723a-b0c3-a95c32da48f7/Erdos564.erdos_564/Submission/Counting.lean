import Submission.FiniteRamsey

/-!
# Counting monochromatic triple sets

If every colouring admits a monochromatic set of size `n`, one may use the
triples inside that set to store an arbitrary extra bit string. Only the set
and its colour need be saved to recover both the string and the colouring.
-/

namespace Erdos564

open Combinatorics

/-- The counting obstruction to the finite Ramsey property. -/
theorem Good.count {m n : ℕ} (h : Good m n) : 2 ^ n.choose 3 ≤ m.choose n * 2 := by
  classical
  let Colour := Finset (Fin m) → Bool
  let Bits := Fin (n.choose 3) → Bool
  let Blocks := (Finset.univ : Finset (Fin m)).powersetCard n
  have aux (c : Colour) : ∃ S : ↥Blocks, ∃ b : Bool, ∀ e ∈ S.val.powersetCard 3, c e = b := by
    obtain ⟨S, hs, b, hb⟩ := h c
    refine ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩, b, ?_⟩
    intro e he
    exact hb e (Finset.mem_powersetCard.mp he).1 (Finset.mem_powersetCard.mp he).2
  choose block bit hbit using aux
  let idx (S : ↥Blocks) : ↥(S.val.powersetCard 3) ≃ Fin (n.choose 3) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_powersetCard, (Finset.mem_powersetCard.mp S.property).2])
  let pack : Colour × Bits → (↥Blocks × Bool) × Colour := fun ⟨c, x⟩ =>
    ((block c, bit c), fun e =>
      if he : e ∈ (block c).val.powersetCard 3 then x (idx (block c) ⟨e, he⟩) else c e)
  let unpack : (↥Blocks × Bool) × Colour → Colour × Bits := fun ⟨⟨S, b⟩, f⟩ =>
    ((fun e => if e ∈ S.val.powersetCard 3 then b else f e),
      fun i => f (((idx S).symm i).val))
  have hinv : Function.LeftInverse unpack pack := by
    rintro ⟨c, x⟩
    refine Prod.ext ?_ ?_
    · funext e
      by_cases he : e ∈ (block c).val.powersetCard 3
      · simpa [unpack, pack, he] using (hbit c e he).symm
      · simp [unpack, pack, he]
    · funext i
      simp [unpack, pack, ((idx (block c)).symm i).property]
  have hm := Fintype.card_le_of_injective pack hinv.injective
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    show Blocks.card = m.choose n by simp [Blocks], Fintype.card_bool,
    show Fintype.card Bits = 2 ^ n.choose 3 by simp [Bits], mul_comm] at hm
  exact Nat.le_of_mul_le_mul_right hm Fintype.card_pos

theorem lower_of_count {m n : ℕ} (h : m.choose n * 2 < 2 ^ n.choose 3) :
    m < hypergraphRamsey 3 n := by
  rw [← not_le, ← good_iff]
  exact fun hg => h.not_ge hg.count

private lemma triple_formula (n : ℕ) : n.choose 3 * 6 = (n - 1) * (n - 2) * n := by
  have h1 := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at h1
  calc
    _ = n.choose 3 * 3 * 2 := by ring
    _ = n.choose 2 * (n - 2) * 2 := by rw [show n.choose 3 * 3 = _ from Nat.choose_succ_right_eq n 2]
    _ = (n.choose 2 * 2) * (n - 2) := by ring
    _ = _ := by rw [h1]; ring

/-- In particular the Ramsey number for triples has a single exponential
lower bound with a quadratic exponent. -/
theorem lower_quadratic {n : ℕ} (hn : 3 ≤ n) :
    2 ^ ((n - 1) * (n - 2) / 6) < hypergraphRamsey 3 n := by
  let k := (n - 1) * (n - 2) / 6
  have hkn : k * n ≤ n.choose 3 := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 6)
    rw [triple_formula, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right n (Nat.div_mul_le_self _ _)
  have hcard := Nat.choose_le_pow_div (α := ℚ) n (2 ^ k)
  have hf : (2 : ℚ) < n.factorial := by
    exact_mod_cast lt_of_lt_of_le (by decide : 2 < Nat.factorial 3) (Nat.factorial_le hn)
  have ha : (↑((2 ^ k : ℕ).choose n) : ℚ) * 2 < ↑(2 ^ k : ℕ) ^ n := by
    calc
      _ ≤ ((↑(2 ^ k : ℕ) : ℚ) ^ n / n.factorial) * 2 := mul_le_mul_of_nonneg_right hcard (by decide)
      _ < (↑(2 ^ k : ℕ) : ℚ) ^ n := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℚ) < n.factorial)]
        exact mul_lt_mul_of_pos_left hf (by positivity)
  apply lower_of_count
  calc
    _ < (2 ^ k : ℕ) ^ n := by exact_mod_cast ha
    _ = 2 ^ (k * n) := (Nat.pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hkn

end Erdos564
