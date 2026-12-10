import FormalConjecturesUtil

/-! # Finite groups with more than three quarters of their elements squaring to one -/

namespace E713.Scale

open scoped Classical Pointwise

variable {G : Type*} [Group G] [Fintype G]

/-- By Lagrange's theorem, a subgroup containing more than half the group is the whole group. -/
private theorem eq_top_of_large_subset (H : Subgroup G) (A : Finset G)
    (hsub : (A : Set G) ⊆ H) (hA : Fintype.card G < 2 * A.card) : H = ⊤ := by
  have hle : A.card ≤ Nat.card H := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub
  rw [← Nat.card_eq_fintype_card] at hA
  exact H.eq_top_of_card_eq <|
    (Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' H.card_subgroup_dvd_card
      (hA.trans_le (Nat.mul_le_mul_left 2 hle))).symm

/-- A set of density greater than `3/4` meets each translate in more than half the group. -/
private theorem large_inter_translate (I : Finset G) (s : G)
    (h : 3 * Fintype.card G < 4 * I.card) : Fintype.card G < 2 * (I ∩ s • I).card := by
  have hsum := Finset.card_union_add_card_inter I (s • I)
  rw [Finset.card_smul_finset] at hsum
  have hunion := Finset.card_le_univ (I ∪ s • I)
  omega

/-- If more than three quarters of the elements of a finite group square to one, its order
is a power of two. The identity is included among the elements counted. -/
theorem card_eq_two_pow_of_many_involutions (G : Type*) [Group G] [Fintype G]
    (h : 3 * Fintype.card G < 4 * (Finset.univ.filter (fun g : G ↦ g * g = 1)).card) :
    ∃ k : ℕ, Fintype.card G = 2 ^ k := by
  let I := Finset.univ.filter (fun g : G ↦ g * g = 1)
  change 3 * Fintype.card G < 4 * I.card at h
  have memI {g : G} : g ∈ I ↔ g * g = 1 := by simp [I]
  have central {s : G} (hs : s ∈ I) : s ∈ Subgroup.center G := by
    have hC : Subgroup.centralizer {s} = ⊤ := by
      refine eq_top_of_large_subset _ (I ∩ s • I) ?_ (large_inter_translate I s h)
      intro x hx
      obtain ⟨hxI, hxtr⟩ := Finset.mem_inter.mp hx
      have hsInv := inv_eq_of_mul_eq_one_right (memI.mp hs)
      have hxInv := inv_eq_of_mul_eq_one_right (memI.mp hxI)
      have hsx : s * x ∈ I := by
        simpa only [smul_eq_mul, hsInv] using Finset.inv_smul_mem_iff.mpr hxtr
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      simpa only [mul_inv_rev, hxInv, hsInv] using inv_eq_of_mul_eq_one_right (memI.mp hsx)
    exact (Subgroup.centralizer_eq_top_iff_subset.mp hC) (Set.mem_singleton s)
  -- Centrality makes the square-one elements closed under multiplication.
  let H : Subgroup G :=
    { carrier := I
      one_mem' := memI.mpr (one_mul 1)
      mul_mem' := by
        intro a b ha hb
        have hab : Commute a b := Subgroup.mem_center_iff.mp (central hb) a
        apply memI.mpr
        simpa only [pow_two, memI.mp ha, memI.mp hb, one_mul] using hab.mul_pow 2
      inv_mem' := by
        intro a ha
        rwa [inv_eq_of_mul_eq_one_right (memI.mp ha)] }
  have htop : H = ⊤ := eq_top_of_large_subset H I (by rfl) (by omega)
  have h₂ : IsPGroup 2 G := by
    intro g
    have hg : g ∈ H := by simp [htop]
    exact ⟨1, by simpa only [pow_one, pow_two] using memI.mp hg⟩
  simpa only [Nat.card_eq_fintype_card] using h₂.exists_card_eq

end E713.Scale
