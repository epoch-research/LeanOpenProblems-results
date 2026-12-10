import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Sqrt

/-! # Signing an incidence family with bounded squared discrepancy -/

namespace EG.SC

open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private def mark (U : Finset β) (p : β) : ℤ := if p ∈ U then 1 else 0

/-- Difference of the two column counts after selecting the rows in `T`. -/
private def discrepancy (R T : Finset α) (M N : α → Finset β) (p : β) : ℤ :=
  ((R.filter (fun r ↦ p ∈ (if r ∈ T then N r else M r))).card : ℤ) -
    ((T.filter (fun r ↦ p ∈ M r ∪ N r)).card : ℤ)

private theorem discrepancy_keep {r : α} {R T : Finset α} (hr : r ∉ R) (hT : T ⊆ R)
    (M N : α → Finset β) (p : β) :
    discrepancy (insert r R) T M N p = discrepancy R T M N p + mark (M r) p := by
  have hrT : r ∉ T := fun h ↦ hr (hT h)
  by_cases hp : p ∈ M r <;>
    simp [discrepancy, mark, Finset.filter_insert, hrT, hp, hr, Finset.card_insert_of_notMem]
  omega

private theorem discrepancy_select {r : α} {R T : Finset α} (hr : r ∉ R) (hT : T ⊆ R)
    (M N : α → Finset β) (hd : Disjoint (M r) (N r)) (p : β) :
    discrepancy (insert r R) (insert r T) M N p = discrepancy R T M N p - mark (M r) p := by
  have hrT : r ∉ T := fun h ↦ hr (hT h)
  have hrest : R.filter (fun x ↦ p ∈ (if x ∈ insert r T then N x else M x)) =
      R.filter (fun x ↦ p ∈ (if x ∈ T then N x else M x)) := by
    apply Finset.filter_congr
    intro x hx
    have hxr : x ≠ r := fun h ↦ hr (h ▸ hx)
    simp [hxr]
  simp only [discrepancy, Finset.filter_insert, hrest, Finset.mem_insert_self, if_true]
  by_cases hM : p ∈ M r
  · have hN : p ∉ N r := Finset.disjoint_left.mp hd hM
    simp [mark, hM, hN, hrT, Finset.card_insert_of_notMem]
    omega
  · by_cases hN : p ∈ N r <;>
      simp [mark, hM, hN, hr, hrT, Finset.card_insert_of_notMem]

/-- The sum of the two possible new energies is twice the old energy plus twice
    the number of coordinates hit. Thus at least one increment costs at most `U.card`. -/
private theorem choose_step (K U : Finset β) (hU : U ⊆ K) (d : β → ℤ) :
    (∑ p ∈ K, (d p + mark U p) ^ 2) ≤ (∑ p ∈ K, d p ^ 2) + U.card ∨
    (∑ p ∈ K, (d p - mark U p) ^ 2) ≤ (∑ p ∈ K, d p ^ 2) + U.card := by
  have hmark : (∑ p ∈ K, mark U p) = (U.card : ℤ) := by
    simp [mark, Finset.inter_eq_right.mpr hU]
  have hsum : (∑ p ∈ K, (d p + mark U p) ^ 2) + (∑ p ∈ K, (d p - mark U p) ^ 2) =
      2 * ((∑ p ∈ K, d p ^ 2) + U.card) := calc
    _ = ∑ p ∈ K, ((d p + mark U p) ^ 2 + (d p - mark U p) ^ 2) := Finset.sum_add_distrib.symm
    _ = ∑ p ∈ K, (2 * d p ^ 2 + 2 * mark U p) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p ∈ U <;> simp [mark, hp] <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmark, mul_add]
  omega

private theorem energy_signing (R : Finset α) (K : Finset β) (M N : α → Finset β) (t : ℕ)
    (hMk : ∀ r ∈ R, M r ⊆ K) (hsize : ∀ r ∈ R, (M r).card ≤ t)
    (hdis : ∀ r ∈ R, Disjoint (M r) (N r)) :
    ∃ T ⊆ R, (∑ p ∈ K, discrepancy R T M N p ^ 2) ≤ (R.card : ℤ) * t := by
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, fun _ h ↦ h, by simp [discrepancy]⟩
  | @insert r S hr ih =>
    have hsub := Finset.subset_insert r S
    have hr' := Finset.mem_insert_self r S
    obtain ⟨T, hT, hE⟩ := ih (fun s hs ↦ hMk s (hsub hs)) (fun s hs ↦ hsize s (hsub hs))
      (fun s hs ↦ hdis s (hsub hs))
    have hbound : (∑ p ∈ K, discrepancy S T M N p ^ 2) + (M r).card ≤
        ((insert r S).card : ℤ) * t := by
      rw [Finset.card_insert_of_notMem hr, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add hE (by exact_mod_cast hsize r hr')
    rcases choose_step K (M r) (hMk r hr') (discrepancy S T M N) with h | h
    · refine ⟨T, hT.trans hsub, ?_⟩
      simpa only [discrepancy_keep hr hT] using h.trans hbound
    · refine ⟨insert r T, Finset.insert_subset_insert r hT, ?_⟩
      simpa only [discrepancy_select hr hT M N (hdis r hr')] using h.trans hbound

private theorem counts_of_sq_le {a b n : ℕ} (h : ((a : ℤ) - b) ^ 2 ≤ (n : ℤ)) :
    a ≤ b + n.sqrt ∧ b ≤ a + n.sqrt := by
  have habs : (((a : ℤ) - b).natAbs : ℤ) ^ 2 ≤ (n : ℤ) := by rwa [Int.natAbs_pow_two]
  have hn : ((a : ℤ) - b).natAbs ^ 2 ≤ n := by exact_mod_cast habs
  have hJ := Nat.le_sqrt'.2 hn
  omega

/-- Select rows so that the two column counts are uniformly close. The squared
    error budget is the number of rows times the maximum size of an `M` row. -/
theorem signing {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (K : Finset β) (M N : α → Finset β) (t : ℕ)
    (hMk : ∀ r ∈ R, M r ⊆ K) (hsize : ∀ r ∈ R, (M r).card ≤ t)
    (hdis : ∀ r ∈ R, Disjoint (M r) (N r)) :
    ∃ T ⊆ R, ∃ J : ℕ, J ^ 2 ≤ R.card * t ∧ ∀ p ∈ K,
      let a := (R.filter (fun r ↦ p ∈ (if r ∈ T then N r else M r))).card
      let b := (T.filter (fun r ↦ p ∈ M r ∪ N r)).card
      a ≤ b + J ∧ b ≤ a + J := by
  obtain ⟨T, hT, hE⟩ := energy_signing R K M N t hMk hsize hdis
  refine ⟨T, hT, (R.card * t).sqrt, Nat.sqrt_le' _, ?_⟩
  intro p hp
  have hcoord := Finset.single_le_sum (fun q (_ : q ∈ K) ↦ sq_nonneg (discrepancy R T M N q)) hp
  apply counts_of_sq_le
  simpa only [discrepancy, Nat.cast_mul] using hcoord.trans hE

end EG.SC
