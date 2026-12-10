import Submission.Lift
import Submission.HaarMatrix
import Submission.HaarFlow

/-! # Discounted blocks of arbitrary clearance

A leaf's price is two if its signed walk ends too near zero (after adding
the tag), and one otherwise. Fewer than half the leaves need price two.
Only the price-one leaf rows and their negatives can be nonzero ternary
relations, so deleting the near-zero endings gives arbitrary clearance.
-/

namespace Erdos1Construction
open Finset

/-- Positions of the minus steps in a path. -/
private def minusSet : (d : ℕ) → Leaf d → Finset (Fin d)
  | 0, _ => ∅
  | d+1, .inl p => (minusSet d p).map (Fin.succEmb d)
  | d+1, .inr p => insert 0 ((minusSet d p).map (Fin.succEmb d))

private theorem zero_not_shift {d} (s : Finset (Fin d)) : 0 ∉ s.map (Fin.succEmb d) := by
  rintro h
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  exact i.succ_ne_zero hi

private theorem minus_injective (d : ℕ) : Function.Injective (minusSet d) := by
  induction d with
  | zero => intro p q _; exact Subsingleton.elim (α := Unit) p q
  | succ d ih =>
    intro p q he
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg Sum.inl (ih (Finset.map_inj.mp he))
    · have hz : (0 : Fin (d+1)) ∈ minusSet (d+1) (.inr q) := mem_insert_self _ _
      rw [← he] at hz
      exact (zero_not_shift _ hz).elim
    · have hz : (0 : Fin (d+1)) ∈ minusSet (d+1) (.inr p) := mem_insert_self _ _
      rw [he] at hz
      exact (zero_not_shift _ hz).elim
    · have h' := congrArg (fun s : Finset (Fin (d+1)) => s.erase 0) he
      simp only [minusSet, erase_insert (zero_not_shift _)] at h'
      exact congrArg Sum.inr (ih (Finset.map_inj.mp h'))

private theorem walk_count (d : ℕ) (p : Leaf d) :
    walk d p = (d : ℤ) - 2 * (minusSet d p).card := by
  induction d with
  | zero => simp [walk, minusSet]
  | succ d ih =>
    rcases p with p | p <;> simp [walk, minusSet, ih] <;> omega

private theorem price_budget (T : ℕ) :
    ∃ (d : ℕ) (w : Leaf d → ℤ), (∀ p, 1 ≤ w p) ∧
      (∀ p, w p = 1 → (T : ℤ) ≤ |1 + walk d p|) ∧
      2 * (∑ p, w p) ≤ 3 * (2 : ℤ)^d := by
  classical
  let r := 4*T^2
  let d := 2*r
  let badP (p : Leaf d) : Prop := |1 + walk d p| < (T : ℤ)
  let badL := univ.filter badP
  let w (p : Leaf d) : ℤ := 1 + if badP p then 1 else 0
  have hmap : badL.card ≤ (ClearanceAudit.bad r T).card := by
    apply card_le_card_of_injOn (minusSet d) _ (minus_injective d).injOn
    intro p hp
    have h := (mem_filter.mp (show p ∈ univ.filter badP from hp)).2
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    change |1 + walk d p| < (T : ℤ) at h
    rw [walk_count] at h
    have hd : (d : ℤ) = 2*(r : ℤ) := by simp [d]
    rwa [hd, ← add_sub_assoc] at h
  have hcard : 2 * badL.card < 2^d := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmap) (ClearanceAudit.bad_strict T)
  have hfull : Fintype.card (Leaf d) ≤ 2^d := by
    simpa using Fintype.card_le_of_injective _ (minus_injective d)
  have hsum : (∑ p, w p) = (Fintype.card (Leaf d) : ℤ) + badL.card := by
    simp only [w, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [← Finset.natCast_card_filter]
  refine ⟨d, w, (fun p => ?_), (fun p hp => ?_), ?_⟩
  · simp only [w]; split <;> norm_num
  · by_contra! h
    have : badP p := h
    simp [w, this] at hp
  · have hcard' : 2 * (badL.card : ℤ) < (2 : ℤ)^d := by exact_mod_cast hcard
    have hfull' : (Fintype.card (Leaf d) : ℤ) ≤ (2 : ℤ)^d := by exact_mod_cast hfull
    rw [hsum]; omega

/-- For every prescribed threshold the determinant costs at most three
quarters of the number of binary words on the block's coordinates. -/
theorem cheap_block (T : ℕ) : ∃ B : Block T, 4*B.mat.det ≤ 3*(2:ℤ)^B.dim := by
  obtain ⟨d, w, hw, hw1, hwSum⟩ := price_budget T
  obtain ⟨M, e, ht, hp, hd, hspan⟩ := tree_matrix d w hw
  have hpos : 0 < M.det := by
    rw [Matrix.det_of_isLowerTriangular M ht]
    exact prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (hp i)
  have hs (z : Fin (2^d) → ℤ) (hz : z ≠ 0) (hbox : ∀ i, |Matrix.vecMul z M i| ≤ 1) :
      (T : ℤ) ≤ |∑ i, Matrix.vecMul z M i| := by
    obtain ⟨u, hu⟩ := hspan z
    have hb (v : Option (Node d)) : |flow w u v| ≤ 1 := by
      obtain ⟨i, rfl⟩ := e.surjective v
      exact hu i ▸ hbox i
    rcases flow_short d T w hw hw1 u hb with hzero | hlarge
    · exfalso
      apply hz
      exact Matrix.eq_zero_of_vecMul_eq_zero hpos.ne' (funext fun i => by rw [hu, hzero]; rfl)
    · rwa [Fintype.sum_equiv e _ _ hu]
  refine ⟨⟨2^d, M, ht, hp, hs⟩, ?_⟩
  change 4*M.det ≤ 3*(2:ℤ)^(2^d)
  refine le_of_mul_le_mul_right ?_ (show 0 < (2:ℤ)^d by positivity)
  rw [pow_succ] at hd
  have h' := mul_le_mul_of_nonneg_right hwSum (show 0 ≤ (2 : ℤ)^(2^d) by positivity)
  nlinarith only [hd, h']

end Erdos1Construction
