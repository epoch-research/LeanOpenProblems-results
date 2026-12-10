import FormalConjecturesUtil

/-! # Finite groups with more than three quarters of their elements self-inverse -/

namespace Erdos713.Latin

open Finset

variable {G : Type*} [Group G] [Fintype G]

/-- A subgroup containing more than half the elements cannot be proper, by Lagrange. -/
private theorem eq_top_of_dense_subset (H : Subgroup G) (s : Finset G)
    (hs : (s : Set G) ⊆ H) (hc : Fintype.card G < 2 * s.card) : H = ⊤ := by
  have hle : s.card ≤ Nat.card H := calc
    s.card = Nat.card s := (Nat.card_eq_finsetCard s).symm
    _ ≤ Nat.card H := Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)
  apply H.eq_top_of_card_eq
  symm
  apply Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' H.card_subgroup_dvd_card
  exact Nat.card_eq_fintype_card.trans_lt (hc.trans_le (Nat.mul_le_mul_left 2 hle))

variable [DecidableEq G]

/-- Above density `3/4`, every group element squares to one. -/
theorem mul_self_eq_one_of_many_involutions
    (h : 3 * Fintype.card G < 4 * (univ.filter fun x : G ↦ x * x = 1).card) :
    ∀ x : G, x * x = 1 := by
  let T := univ.filter fun x : G ↦ x * x = 1
  change 3 * Fintype.card G < 4 * T.card at h
  have memT {x : G} : x ∈ T ↔ x * x = 1 := by simp [T]
  -- For g ∈ T, more than half the elements x have both x and g*x in T.
  have central {g : G} (hg : g ∈ T) (y : G) : Commute g y := by
    let U := T.map (Equiv.mulLeft g).symm.toEmbedding
    have hsum := card_union_add_card_inter T U
    have hU : U.card = T.card := card_map _
    have hmax := (T ∪ U).card_le_univ
    have hlarge : Fintype.card G < 2 * (T ∩ U).card := by omega
    have hsub : (↑(T ∩ U) : Set G) ⊆ Subgroup.centralizer {g} := by
      intro x hx
      obtain ⟨hxT, hxU⟩ := mem_inter.mp hx
      have hprod : g * x ∈ T := mem_map_equiv.mp hxU
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      calc
        x * g = (g * x)⁻¹ := by
          rw [mul_inv_rev, inv_eq_iff_mul_eq_one.mpr (memT.mp hxT),
            inv_eq_iff_mul_eq_one.mpr (memT.mp hg)]
        _ = g * x := inv_eq_iff_mul_eq_one.mpr (memT.mp hprod)
    have htop := eq_top_of_dense_subset _ _ hsub hlarge
    have hy : y ∈ Subgroup.centralizer {g} := by simp [htop]
    exact (Subgroup.mem_centralizer_singleton_iff.mp hy).symm
  -- Since its elements are central, T is itself a subgroup of density > 1/2.
  let H : Subgroup G := {
    carrier := T
    one_mem' := memT.mpr (one_mul 1)
    mul_mem' := fun {a b} ha hb ↦ memT.mpr <| by
      simpa only [pow_two, memT.mp ha, memT.mp hb, mul_one] using (central ha b).mul_pow 2
    inv_mem' := fun {a} ha ↦ by rw [inv_eq_iff_mul_eq_one.mpr (memT.mp ha)]; exact ha }
  have htop : H = ⊤ := eq_top_of_dense_subset H T (fun _ hx ↦ hx) (by omega)
  intro x
  exact memT.mp (show x ∈ H by simp [htop])

/-- A finite group in which more than three quarters of the elements square to one
has order a power of two. -/
theorem power_two_of_many_involutions
    (h : 3 * Fintype.card G < 4 * (univ.filter fun x : G ↦ x * x = 1).card) :
    ∃ e : ℕ, Fintype.card G = 2 ^ e := by
  have hG : IsPGroup 2 G := fun x ↦ ⟨1, by
    simpa only [pow_one, pow_two] using mul_self_eq_one_of_many_involutions h x⟩
  simpa only [Nat.card_eq_fintype_card] using IsPGroup.iff_card.mp hG

end Erdos713.Latin
