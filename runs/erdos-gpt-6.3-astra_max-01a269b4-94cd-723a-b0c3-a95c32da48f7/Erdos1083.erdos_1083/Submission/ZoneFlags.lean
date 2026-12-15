import FormalConjecturesUtil
import Submission.ZoneBasic

/-! # Counting nested cube flags

We use `J ⊆ L` in place of the pair of disjoint sets `J, K` with `L = J ∪ K`.
The two levels of the recurrence have `#L = n` and `#L = n - 1`, respectively.
-/

open Finset

namespace Erdos1083.Zone

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- A flag is a strict pattern with an inner cube in `Z` and an outer cube in `P`. -/
noncomputable def flags (P Z : Finset (I → Bool)) (S : Finset I) (a b : ℕ) :
    Finset ((I → Bool) × Finset I × Finset I) := by
  classical
  exact {x ∈ proj Z S ×ˢ (S.powerset ×ˢ S.powerset) |
    x.2.1 ⊆ x.2.2 ∧ #x.2.1 = a ∧ #x.2.2 = b ∧ Cube Z S x.1 x.2.1 ∧ Cube P S x.1 x.2.2}

variable {P Z : Finset (I → Bool)} {S : Finset I} {a b : ℕ}

theorem mem_flags {x : (I → Bool) × Finset I × Finset I} : x ∈ flags P Z S a b ↔
    x.1 ∈ proj Z S ∧ x.2.1 ⊆ x.2.2 ∧ x.2.2 ⊆ S ∧ #x.2.1 = a ∧ #x.2.2 = b ∧
      Cube Z S x.1 x.2.1 ∧ Cube P S x.1 x.2.2 := by
  classical
  simp only [flags, mem_filter, mem_product, mem_powerset]
  exact ⟨fun ⟨⟨hp, _, hL⟩, hJ, h⟩ => ⟨hp, hJ, hL, h⟩,
    fun ⟨hp, hJ, hL, h⟩ => ⟨⟨hp, hJ.trans hL, hL⟩, hJ, h⟩⟩

/-- A rough bound to start the induction when there are very few coordinates. -/
theorem card_flags_le (P Z : Finset (I → Bool)) (S : Finset I) (a b : ℕ) :
    #(flags P Z S a b) ≤ 2 ^ #S * (2 ^ #S * 2 ^ #S) := by
  classical
  unfold flags
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_product, card_powerset]
  exact Nat.mul_le_mul_right _ (card_proj_le Z S)

/-- Forgetting the unique empty inner cube gives the desired sum. -/
theorem card_flags_zero (P Z : Finset (I → Bool)) (S : Finset I) (n : ℕ) :
    #(flags P Z S 0 n) = ∑ p ∈ proj Z S, #(cubes P S p n) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := proj Z S)
    (fun _ hx => (mem_flags.mp hx).1)]
  refine sum_congr rfl fun p hp => ?_
  have h : {x ∈ flags P Z S 0 n | x.1 = p} =
      (cubes P S p n).image (fun L => (p, ∅, L)) := by
    ext ⟨q, J, L⟩
    simp only [mem_filter, mem_flags, mem_image, mem_cubes, Prod.mk.injEq, card_eq_zero]
    constructor
    · rintro ⟨⟨-, -, hL, rfl, hn, -, hc⟩, rfl⟩
      exact ⟨L, ⟨hL, hn, hc⟩, rfl, rfl, rfl⟩
    · rintro ⟨K, ⟨hK, hn, hc⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hp, empty_subset _, hK, rfl, hn, cube_empty hp, hc⟩, rfl⟩
  rw [h, card_image_of_injective]
  exact fun _ _ h => congrArg (fun x => x.2.2) h

/-- At the diagonal all flags are already incidences entirely in `Z`. -/
theorem card_flags_diag_le (P Z : Finset (I → Bool)) (S : Finset I) (n : ℕ) :
    #(flags P Z S n n) ≤ ∑ p ∈ proj Z S, #(cubes Z S p n) := by
  rw [← card_flags_zero Z Z S n]
  refine card_le_card_of_injOn (fun x => (x.1, ∅, x.2.1)) ?_ ?_
  · intro x hx
    obtain ⟨hp, hJ, hL, ha, -, hc, -⟩ := mem_flags.mp hx
    exact mem_flags.mpr ⟨hp, empty_subset _, hJ.trans hL, rfl, ha, cube_empty hp, hc⟩
  · have eq : ∀ x ∈ flags P Z S n n, x.2.1 = x.2.2 := by
      intro x hx
      obtain ⟨-, hJ, -, ha, hb, -⟩ := mem_flags.mp hx
      exact eq_of_subset_of_card_le hJ (le_of_eq (hb.trans ha.symm))
    intro x hx y hy he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (Prod.ext he.2.2
      ((eq x hx).symm.trans (he.2.2.trans (eq y hy))))

/-- Remove one free coordinate outside the inner cube. Each shortened flag has at
most two possible extensions, by the hypothesis on `P`. -/
theorem card_flags_extend (h : TwoExtensions (b + 1) P Z) (ha : a ≤ b) (S : Finset I) :
    #(flags P Z S a (b + 1)) ≤ 2 * #(flags P Z S a b) := by
  let expand (x : (I → Bool) × Finset I × Finset I) :=
    (extensions P S x.1 x.2.2).image fun i => (x.1, x.2.1, insert i x.2.2)
  have hs : flags P Z S a (b + 1) ⊆ (flags P Z S a b).biUnion expand := by
    rintro ⟨p, J, L⟩ hx
    obtain ⟨hp, hJ, hL, hJa, hLb, hcJ, hcL⟩ := mem_flags.mp hx
    have hn : ¬L ⊆ J := by
      intro hLJ
      have hle := card_le_card hLJ
      change #J = a at hJa
      change #L = b + 1 at hLb
      omega
    obtain ⟨i, hi, hiJ⟩ := not_subset.mp hn
    apply mem_biUnion.mpr
    refine ⟨(p, J, L.erase i), mem_flags.mpr ⟨hp, subset_erase.mpr ⟨hJ, hiJ⟩,
      (erase_subset i L).trans hL, hJa, ?_, hcJ, hcL.mono (erase_subset i L)⟩, ?_⟩
    · change #(L.erase i) = b
      change #L = b + 1 at hLb
      rw [card_erase_of_mem hi, hLb, Nat.add_sub_cancel]
    · refine mem_image.mpr ⟨i, mem_extensions.mpr ⟨hL hi, notMem_erase _ _, ?_⟩, ?_⟩
      · simpa only [insert_erase hi] using hcL
      · simp only [insert_erase hi]
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _x ∈ flags P Z S a b, 2 := by
      refine sum_le_sum fun x hx => card_image_le.trans ?_
      obtain ⟨hp, -, hL, -, hb, -⟩ := mem_flags.mp hx
      exact h S x.1 hp x.2.2 hL hb
    _ = _ := by simp [Nat.mul_comm]

/-- With the erased coordinate fixed, unmerged flags project injectively. A pair
which merges supplies both an inner and an outer cube with one more free coordinate. -/
theorem card_flags_delete_le (P Z : Finset (I → Bool)) {i : I} (hi : i ∈ S) (a b : ℕ) :
    #{x ∈ flags P Z S a b | i ∉ x.2.2} ≤ #(flags P Z (S.erase i) a b) +
      #{x ∈ flags P Z S (a + 1) (b + 1) | i ∈ x.2.1} := by
  refine card_le_of_collisions (fun x => (restrict (S.erase i) x.1, x.2))
    (fun x => (x.1, insert i x.2.1, insert i x.2.2)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hiL⟩ := mem_filter.mp hx
    obtain ⟨hp, hJ, hL, ha, hb, hcJ, hcL⟩ := mem_flags.mp hx
    have hS := erase_subset i S
    exact mem_flags.mpr ⟨restrict_mem_proj hp hS, hJ, subset_erase.mpr ⟨hL, hiL⟩,
      ha, hb, hcJ.project hS, hcL.project hS⟩
  · rintro ⟨p, J, L⟩ hx ⟨q, K, M⟩ hy he hne
    simp only [Prod.mk.injEq] at he
    obtain ⟨he, rfl, rfl⟩ := he
    obtain ⟨hx, hiL⟩ := mem_filter.mp hx
    obtain ⟨hp, hJ, hL, ha, hb, hcJ, hcL⟩ := mem_flags.mp hx
    obtain ⟨hq, -, -, -, -, hdJ, hdL⟩ := mem_flags.mp (mem_filter.mp hy).1
    have hiJ : i ∉ J := fun h => hiL (hJ h)
    have hneq : p i ≠ q i := fun h => hne (Prod.ext (eq_of_erase hp hq he h) rfl)
    exact mem_filter.mpr ⟨mem_flags.mpr ⟨hp, insert_subset_insert i hJ, insert_subset hi hL,
      (card_insert_of_notMem hiJ).trans (congrArg Nat.succ ha),
      (card_insert_of_notMem hiL).trans (congrArg Nat.succ hb),
      hcJ.join hdJ he hneq, hcL.join hdL he hneq⟩, mem_insert_self _ _⟩
  · have back : ∀ x ∈ flags P Z S a b, i ∉ x.2.2 →
        (x.1, (insert i x.2.1).erase i, (insert i x.2.2).erase i) = x := by
      intro x hx hiL
      have hiJ : i ∉ x.2.1 := fun h => hiL ((mem_flags.mp hx).2.1 h)
      rw [erase_insert hiJ, erase_insert hiL]
    intro x hx y hy he
    obtain ⟨hx, hix⟩ := mem_filter.mp hx
    obtain ⟨hy, hiy⟩ := mem_filter.mp hy
    exact (back x hx hix).symm.trans ((congrArg (fun z => (z.1, z.2.1.erase i, z.2.2.erase i))
      he).trans (back y hy hiy))

omit [DecidableEq I] [Fintype I] in
private theorem sum_card_test {α : Type*} (X : Finset α) (S : Finset I) (r : I → α → Prop)
    [∀ i x, Decidable (r i x)] (c : ℕ) (h : ∀ x ∈ X, #{i ∈ S | r i x} = c) :
    ∑ i ∈ S, #{x ∈ X | r i x} = c * #X := by
  calc
    _ = ∑ x ∈ X, #{i ∈ S | r i x} := by simp only [card_filter]; rw [sum_comm]
    _ = ∑ _x ∈ X, c := sum_congr rfl h
    _ = _ := by simp [Nat.mul_comm]

/-- Summing the deletion inequality counts each short flag `#S - b` times and each
exceptional long flag at most `a+1` times, by its distinguished inner coordinate. -/
theorem card_flags_recurrence (P Z : Finset (I → Bool)) (S : Finset I) (a b : ℕ) :
    (#S - b) * #(flags P Z S a b) ≤ (∑ i ∈ S, #(flags P Z (S.erase i) a b)) +
      (a + 1) * #(flags P Z S (a + 1) (b + 1)) := by
  have h := sum_le_sum (s := S) fun i hi => card_flags_delete_le P Z hi a b
  rw [sum_add_distrib, sum_card_test (flags P Z S a b) S (fun i x => i ∉ x.2.2) (#S - b),
    sum_card_test (flags P Z S (a + 1) (b + 1)) S (fun i x => i ∈ x.2.1) (a + 1)] at h
  · exact h
  · intro x hx
    obtain ⟨-, hJ, hL, ha, -⟩ := mem_flags.mp hx
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hJ.trans hL), ha]
  · intro x hx
    obtain ⟨-, -, hL, -, hb, -⟩ := mem_flags.mp hx
    rw [filter_notMem_eq_sdiff, card_sdiff_of_subset hL, hb]

end Erdos1083.Zone
