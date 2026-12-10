import Mathlib

namespace NonFano.Latin

/-- A subgroup containing more than half of a finite group has index one. -/
private lemma eq_top_of_large_subset {Γ : Type*} [Group Γ] [Fintype Γ]
    (H : Subgroup Γ) (s : Finset Γ) (hs : ∀ x ∈ s, x ∈ H)
    (hlarge : Fintype.card Γ < 2 * s.card) : H = ⊤ := by
  classical
  have hcard : s.card ≤ Nat.card H := by
    change s.card ≤ Nat.card (H : Set Γ)
    rw [Nat.card_eq_card_toFinset]
    exact Finset.card_le_card fun x hx => Set.mem_toFinset.mpr (hs x hx)
  by_contra hH
  have hindex : 2 ≤ H.index := Subgroup.one_lt_index_of_ne_top hH
  exact hlarge.not_ge <| calc
    2 * s.card ≤ H.index * Nat.card H := Nat.mul_le_mul hindex hcard
    _ = Fintype.card Γ := H.index_mul_card.trans Nat.card_eq_fintype_card

open scoped Classical in
theorem card_pow_two_of_many_involutions (Γ : Type*) [Group Γ] [Fintype Γ]
    (h : 3 * Fintype.card Γ < 4 * (Finset.univ.filter (fun x : Γ => x * x = 1)).card) :
    ∃ r : ℕ, Fintype.card Γ = 2 ^ r := by
  classical
  let U := Finset.univ.filter (fun x : Γ => x * x = 1)
  change 3 * Fintype.card Γ < 4 * U.card at h
  have memU (x : Γ) : x ∈ U ↔ x * x = 1 := by simp [U]
  have central (u : Γ) (hu : u * u = 1) (v : Γ) : Commute v u := by
    -- V is the set of x such that u * x belongs to U.
    let V := U.map (Equiv.mulLeft u).symm.toEmbedding
    have hc : Subgroup.centralizer {u} = ⊤ := by
      apply eq_top_of_large_subset _ (U ∩ V)
      · intro x hx
        obtain ⟨hxU, hxV⟩ := Finset.mem_inter.mp hx
        have hxx := (memU x).mp hxU
        have hux : (u * x) * (u * x) = 1 := (memU _).mp <| by
          simpa only [V, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.coe_mulLeft] using hxV
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        simpa only [mul_inv_rev, inv_eq_of_mul_eq_one_right hxx, inv_eq_of_mul_eq_one_right hu]
          using inv_eq_of_mul_eq_one_right hux
      · have hV : V.card = U.card := Finset.card_map _
        have hsum := Finset.card_inter_add_card_union U V
        have hbound := (U ∪ V).card_le_univ
        omega
    exact Subgroup.mem_centralizer_singleton_iff.mp (by simp only [hc, Subgroup.mem_top])
  -- Centrality makes the elements squaring to one into a subgroup.
  let H : Subgroup Γ :=
    { carrier := {x | x * x = 1}
      one_mem' := one_mul _
      mul_mem' := by
        intro x y hx hy
        change (x * y) * (x * y) = 1
        rw [(central x hx y).mul_mul_mul_comm x y, show x * x = 1 from hx,
          show y * y = 1 from hy, one_mul]
      inv_mem' := by
        intro x hx
        change x⁻¹ * x⁻¹ = 1
        rw [← mul_inv_rev, show x * x = 1 from hx, inv_one] }
  have htop : H = ⊤ := eq_top_of_large_subset H U (fun x hx => (memU x).mp hx) (by omega)
  have hp : IsPGroup 2 Γ := by
    intro x
    have hx : x ∈ H := by simp only [htop, Subgroup.mem_top]
    exact ⟨1, by simpa only [pow_one, pow_two] using (show x * x = 1 from hx)⟩
  simpa only [Nat.card_eq_fintype_card] using IsPGroup.iff_card.mp hp

end NonFano.Latin
