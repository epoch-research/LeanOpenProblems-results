import Mathlib

/-! A finite group with more than three quarters of its elements self-inverse
has exponent dividing two, and hence order a power of two. -/
namespace NonFano.GroupRounding
open Finset

variable {G : Type*} [Group G] [Fintype G]

private lemma translated_inter (S : Finset G) (x : G) :
    ∃ B : Finset G, 2*S.card ≤ Fintype.card G + B.card ∧
      ∀ t ∈ B, t ∈ S ∧ x*t ∈ S := by
  classical
  let C := S.map (Equiv.mulLeft x).symm.toEmbedding
  refine ⟨S ∩ C, ?_, ?_⟩
  · have := card_union_add_card_inter S C
    have := (S ∪ C).card_le_univ
    have : C.card = S.card := card_map _
    omega
  · intro t ht
    exact ⟨(mem_inter.mp ht).1, mem_map_equiv.mp (mem_inter.mp ht).2⟩

/-- Any set of density greater than half has difference set the whole group. -/
private lemma difference_cover (S : Finset G) (hS : Fintype.card G < 2*S.card) (x : G) :
    ∃ a ∈ S, ∃ b ∈ S, x = a*b⁻¹ := by
  obtain ⟨B,hB,hm⟩ := translated_inter S x
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < B.card by omega)
  exact ⟨x*t,(hm t ht).2,t,(hm t ht).1,by simp [mul_assoc]⟩

lemma all_self_inverse (I : Finset G) (hI : 3*Fintype.card G < 4*I.card)
    (hi : ∀ t ∈ I, t⁻¹ = t) (x : G) : x⁻¹ = x := by
  -- Each member of I commutes with more than half the group, hence with every difference.
  have central (g : G) (hg : g ∈ I) (y : G) : Commute g y := by
    obtain ⟨B,hB,hm⟩ := translated_inter I g
    have hb (t : G) (ht : t ∈ B) : Commute g t := by
      have h := hi _ (hm t ht).2
      rw [mul_inv_rev, hi _ (hm t ht).1, hi _ hg] at h
      exact h.symm
    obtain ⟨a,ha,b,hb',rfl⟩ := difference_cover B (by omega) y
    exact (hb a ha).mul_right (hb b hb').inv_right
  obtain ⟨a,ha,b,hb,rfl⟩ := difference_cover I (by omega) x
  rw [hi b hb, mul_inv_rev, hi a ha, hi b hb]
  exact (central a ha b).eq.symm

lemma order_pow_two (I : Finset G) (hI : 3*Fintype.card G < 4*I.card)
    (hi : ∀ t ∈ I, t⁻¹ = t) : ∃ k : ℕ, Fintype.card G = 2^k := by
  have pg : IsPGroup 2 G := by
    intro x
    refine ⟨1, ?_⟩
    simpa only [pow_one, pow_two, all_self_inverse I hI hi x] using (inv_mul_cancel x)
  simpa only [Nat.card_eq_fintype_card] using pg.exists_card_eq

end NonFano.GroupRounding
