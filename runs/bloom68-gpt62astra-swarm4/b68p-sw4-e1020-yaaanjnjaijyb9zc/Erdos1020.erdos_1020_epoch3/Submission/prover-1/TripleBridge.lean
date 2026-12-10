import Submission.LayerReduction

/-!
# From the rank-three two-layer inequality to the matching bound

For a shifted triple family, the singleton and pair layers of the critical trace
are matching-free families on `3*k-1` vertices. Their ordinary extremal bounds
are enough: there is no two-layer assumption at rank two. This module does not
import `Submission.Spec`; the low-rank bounds are supplied at the family level.
-/

namespace Erdos1020.TripleBridge
open Finset Shifts Trace Interpolate
open scoped FinsetFamily

/-- Every matching-free `r`-uniform family on `Fin n` has cardinality at most `b`. -/
def FinsetBound (n r k b : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)), (F : Set (Finset (Fin n))).Sized r →
    ¬ HasMatching F k → F.card ≤ b

/-- Transfer a universal bound in either direction. The same bijection transports
both edge families and matching witnesses, preserving their cardinalities. -/
theorem finsetBound_iff {n r k b : ℕ} : FinsetBound n r k b ↔
    ∀ E : Set (Set (Fin n)), (∀ s ∈ E, s.ncard = r) →
      (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) → E.ncard ≤ b := by
  let e : Finset (Finset (Fin n)) ≃ Set (Set (Fin n)) :=
    Fintype.finsetEquivSet.trans (Equiv.Set.congr Fintype.finsetEquivSet)
  have img (F : Finset (Finset (Fin n))) :
      e F = ((↑) : Finset (Fin n) → Set (Fin n)) '' (F : Set (Finset (Fin n))) := rfl
  have card (F : Finset (Finset (Fin n))) : (e F).ncard = F.card := by
    rw [img, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  apply e.forall_congr
  intro F
  have uniform : (∀ s ∈ e F, s.ncard = r) ↔ (F : Set (Finset (Fin n))).Sized r := by
    simp only [img, Set.forall_mem_image, Set.ncard_coe_finset, Set.Sized]
  have matching : HasMatching F k ↔ ∃ M ⊆ e F, M.ncard = k ∧ M.PairwiseDisjoint id := by
    apply e.exists_congr
    intro M
    have disj : (e M).PairwiseDisjoint id ↔ (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
      rw [img, Finset.coe_injective.injOn.pairwiseDisjoint_image]
      exact Finset.pairwiseDisjoint_coe (f := id)
    rw [card, disj, img M, img F, Set.image_subset_image_iff Finset.coe_injective, Finset.coe_subset]
  rw [uniform, ← matching, card]

/-- On the critical prefix, use the rank-one and Erdős–Gallai cardinality
bounds for the lower layers and `TwoLayer 3 k` for the tradeoff between pairs
and triples. The conclusion is the rank-three family bound at every `n ≥ 3*k-1`. -/
theorem rank_three_bound {n k : ℕ} (hk : 2 ≤ k) (hP : LayerReduction.TwoLayer 3 k)
    (one : FinsetBound (3*k-1) 1 k (k-1))
    (two : FinsetBound (3*k-1) 2 k (max ((2*k-1).choose 2) (B (3*k-1) (k-1) 2)))
    (hn : 3*k-1 ≤ n) : FinsetBound n 3 k (max ((3*k-1).choose 3) (B n (k-1) 3)) := by
  classical
  intro F hu hno
  obtain ⟨G, hcard, hG, hnoG, hshift⟩ := exists_leftShifted F hu hno
  let m := 3*k-1
  let T := trace G hn
  let L := layer T
  have hm : k ≤ m := by dsimp [m]; omega
  have hT : ¬ HasMatching T k := not_hasMatching_trace hn hshift hG hnoG
  have h1 := one (L 1) (layer_sized T 1) (not_hasMatching_layer hT 1)
  have h2 : (L 2).card ≤ B m (k-1) 2 :=
    (two (L 2) (layer_sized T 2) (not_hasMatching_layer hT 2)).trans
      (max_le (choose_le_B (by decide : 1 ≤ 2) (by decide : 2 < 3) hk) le_rfl)
  -- An empty trace would force all m singletons into L 1, contrary to h1.
  have h0 : (L 0).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨htT, hc⟩ := mem_layer.mp ht
    obtain rfl := card_eq_zero.mp hc
    have hall (x : Fin m) : {x} ∈ L 1 := by
      apply mem_layer.mpr
      exact ⟨by simpa using insert_mem_trace hn hshift hG htT (by simp) (i := x) (by simp), by simp⟩
    have hle : m ≤ (L 1).card := by
      simpa using card_le_card_of_injOn (s := univ) (t := L 1) (fun x : Fin m ↦ {x})
        (fun x _ ↦ hall x) (Finset.singleton_injective.injOn)
    omega
  -- The only upper-shadow ratio needed is the step from singletons to pairs.
  have h1B : (L 1).card ≤ B m (k-1) 1 := by simpa [B, Nat.sub_sub_self (by omega : k-1 ≤ m)] using h1
  have hstep := Profile.upperShadow_profile (L 1) (by decide : 1 ≤ 1) (by omega : 1+1 ≤ m)
    (by omega : 1 ≤ k-1) (by omega : k-1 ≤ m) (layer_sized T 1) h1B
  have ratio : (L 1).card * B m (k-1) 2 ≤ (L 2).card * B m (k-1) 1 :=
    hstep.trans (Nat.mul_le_mul_right _ (card_le_card
      (upShadow_layer_subset hn hshift hG (by decide : 1 < 3))))
  have h23 : ¬ HasMatching (L 2 ∪ L 3) k := fun ⟨M, hM, hc, hd⟩ ↦
    hT ⟨M, hM.trans (union_subset (layer_subset T 2) (layer_subset T 3)), hc, hd⟩
  have htrade := hP (L 2) (L 3) (layer_sized T 2) (layer_sized T 3)
    (upShadow_layer_subset hn hshift hG (by decide : 2 < 3)) h23
  rw [← hcard]
  apply (card_le_sum_layers hn hG).trans
  apply sum_le_max (fun d ↦ (L d).card) (by decide : 2 ≤ 3) (by omega : 1 ≤ k-1)
    (by omega : k-1 ≤ m) (by omega : 3-1 ≤ m) hn h0 h2 _ htrade
  · simpa using (layer_sized T 3).card_le
  · intro d hd hlt
    obtain rfl : d = 1 := by omega
    exact ratio

end Erdos1020.TripleBridge
