import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Finite groups with more than three quarters of their elements squaring to one -/

namespace Erdos713.Stability

open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

/-- A proper subgroup cannot contain more than half the elements of `G`. -/
private theorem subgroup_eq_top_of_large_subset (H : Subgroup G) (S : Finset G)
    (hS : ∀ x ∈ S, x ∈ H) (h : Fintype.card G < 2 * S.card) : H = ⊤ := by
  by_contra hH
  have hsub : S ⊆ (H : Set G).toFinset := fun x hx => Set.mem_toFinset.mpr (hS x hx)
  have hle : S.card ≤ Nat.card H :=
    (Finset.card_le_card hsub).trans_eq (Nat.card_eq_card_toFinset (H : Set G)).symm
  have hi : 2 ≤ H.index := H.one_lt_index_of_ne_top hH
  exact h.not_ge <| (Nat.mul_le_mul hi hle).trans_eq
    (H.index_mul_card.trans Nat.card_eq_fintype_card)

private theorem all_mul_self_eq_one_of_three_fourths {I : Finset G}
    (h : 3 * Fintype.card G < 4 * I.card) (hI : ∀ x ∈ I, x * x = 1) (g : G) :
    g * g = 1 := by
  have central (a : G) (ha : a * a = 1) : Subgroup.centralizer {a} = ⊤ := by
    -- The translate by `a⁻¹ = a`: membership of `x` means that `a * x ∈ I`.
    let J := I.map (Equiv.mulLeft a).symm.toEmbedding
    apply subgroup_eq_top_of_large_subset _ (I ∩ J)
    · intro x hx
      obtain ⟨hxI, hxJ⟩ := Finset.mem_inter.mp hx
      have hax : a * x ∈ I := Finset.mem_map_equiv.mp hxJ
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      -- All of `a`, `x`, and `a * x` equal their inverses.
      simpa only [mul_inv_rev, inv_eq_of_mul_eq_one_right ha,
        inv_eq_of_mul_eq_one_right (hI x hxI)] using inv_eq_of_mul_eq_one_right (hI (a * x) hax)
    · have hJ : J.card = I.card := Finset.card_map _
      have hcount := Finset.card_union_add_card_inter I J
      have hunion := (I ∪ J).card_le_univ
      omega
  -- Centrality makes the product of two elements squaring to one square to one as well.
  let H : Subgroup G := {
    carrier := {x | x * x = 1}
    one_mem' := one_mul 1
    mul_mem' := fun {x y} (hx : x * x = 1) (hy : y * y = 1) => by
      have hyx : Commute y x := Subgroup.mem_centralizer_singleton_iff.mp
        ((Subgroup.eq_top_iff' _).mp (central x hx) y)
      exact (hyx.mul_mul_mul_comm x y).trans (by rw [hx, hy, one_mul])
    inv_mem' := fun {x} (hx : x * x = 1) => by
      simpa only [Set.mem_ofPred_eq, mul_inv_rev, inv_one] using congrArg Inv.inv hx
  }
  have hH : H = ⊤ := subgroup_eq_top_of_large_subset H I hI (by omega)
  exact (Subgroup.eq_top_iff' H).mp hH g

/-- If more than three quarters of the elements of a finite group square to one,
then the group has order a power of two. -/
theorem card_pow_two_of_three_fourths_involutions (G : Type*) [Group G] [Fintype G]
    (h : 3 * Fintype.card G < 4 * (Finset.univ.filter (fun g : G => g * g = 1)).card) :
    ∃ k : ℕ, Fintype.card G = 2 ^ k := by
  have hG : IsPGroup 2 G := by
    intro g
    refine ⟨1, ?_⟩
    simpa only [pow_one, pow_two] using
      all_mul_self_eq_one_of_three_fourths h (fun _ hx => (Finset.mem_filter.mp hx).2) g
  simpa only [Nat.card_eq_fintype_card] using hG.exists_card_eq

end Erdos713.Stability
