import FormalConjecturesUtil

/-! # Simultaneous avoidance by many translates -/

open Finset

namespace Erdos66.ABBA

/-- Choose finitely many translates of a bad set in a finite group, so that every point
belongs to fewer than `t` translates. The hypothesis is an elementary union bound. -/
theorem exists_translates {G J : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [Fintype J] (B : Finset G) (t : ℕ)
    (h : Fintype.card J ^ t * Fintype.card G * B.card ^ t < Fintype.card G ^ t) :
    ∃ a : J → G, ∀ x : G, (univ.filter (fun j : J => x + a j ∈ B)).card < t := by
  classical
  let q := Fintype.card G
  let m := Fintype.card J
  change m ^ t * q * B.card ^ t < q ^ t at h
  by_cases ht : t ≤ m
  · let I := (univ : Finset J).powersetCard t
    let bad (x : G) (i : Finset J) := Fintype.piFinset
      (fun j => if j ∈ i then B.map (Equiv.addLeft x).symm.toEmbedding else univ)
    have card_bad (x : G) (i : Finset J) (hi : i ∈ I) :
        (bad x i).card = B.card ^ t * q ^ (m - t) := by
      have H : i.card = t := (mem_powersetCard.mp hi).2
      have Ec : univ.filter (fun j : J => j ∉ i) = iᶜ := by ext; simp
      dsimp only [bad]
      rw [Fintype.card_piFinset]
      simp only [apply_ite Finset.card, card_map, card_univ, prod_ite,
        filter_univ_mem, prod_const, Ec, card_compl, H, q, m]
    have hc : I.card ≤ m ^ t := by simpa [I, m] using Nat.choose_le_pow (Fintype.card J) t
    have hx (x : G) : (I.biUnion (bad x)).card ≤ m ^ t * (B.card ^ t * q ^ (m-t)) :=
      (card_biUnion_le_card_mul _ _ _ (fun i hi => (card_bad x i hi).le)).trans (Nat.mul_le_mul_right _ hc)
    let E := (univ : Finset G).biUnion (fun x => I.biUnion (bad x))
    have he : E.card ≤ (m ^ t * q * B.card ^ t) * q ^ (m-t) := by
      refine (card_biUnion_le_card_mul _ _ _ (fun x _ => hx x)).trans_eq ?_
      rw [card_univ]; dsimp only [q]; ring
    have he' : E.card < (univ : Finset (J → G)).card := by
      refine he.trans_lt ((Nat.mul_lt_mul_of_pos_right h (pow_pos (Fintype.card_pos (α := G)) _)).trans_eq ?_)
      rw [← pow_add, Nat.add_sub_of_le ht, card_univ, Fintype.card_fun]
    obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card he'
    refine ⟨a, fun x => not_le.mp fun hbad => ha ?_⟩
    obtain ⟨i, hi, hi'⟩ := exists_subset_card_eq hbad
    refine mem_biUnion.mpr ⟨x, mem_univ _, mem_biUnion.mpr ⟨i, mem_powersetCard.mpr ⟨subset_univ _, hi'⟩, ?_⟩⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j ∈ i
    · rw [if_pos hj, mem_map_equiv]; exact (mem_filter.mp (hi hj)).2
    · rw [if_neg hj]; exact mem_univ _
  · exact ⟨fun _ => 0, fun x => (card_le_univ _).trans_lt (lt_of_not_ge ht)⟩

end Erdos66.ABBA
