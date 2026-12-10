import Mathlib

namespace E1D

/-- Upper triangular integral relations for a list of labels in a finite abelian group.
The product of the positive diagonal entries is at most the order of the group. -/
theorem exists_tri_rel {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ}
    (h : Fin d → G) :
    ∃ H : Matrix (Fin d) (Fin d) ℤ,
      (∀ i j, j < i → H i j = 0) ∧ (∀ i, 0 < H i i) ∧
      (∀ j, ∑ i, H i j • h i = 0) ∧ (∏ i, (H i i).natAbs) ≤ Fintype.card G := by
  classical
  induction d generalizing G with
  | zero =>
    refine ⟨0, (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i), (fun j ↦ Fin.elim0 j), ?_⟩
    simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := G))
  | succ d ih =>
    let S := AddSubgroup.zmultiples (h 0)
    let π := QuotientAddGroup.mk' S
    obtain ⟨A, htri, hpos, hrel, hprod⟩ := ih (G := G ⧸ S) (fun i ↦ π (h i.succ))
    -- A relation in the quotient lifts to a multiple of the first label.
    have hmul (j : Fin d) : ∃ c : ℤ, c • h 0 = ∑ i, A i j • h i.succ := by
      apply AddSubgroup.mem_zmultiples_iff.mp
      apply (QuotientAddGroup.eq_zero_iff (N := S) _).mp
      change π (∑ i, A i j • h i.succ) = 0
      simpa only [map_sum, map_zsmul] using hrel j
    choose c hc using hmul
    let H : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := fun i j ↦
      Fin.cases (Fin.cases (addOrderOf (h 0) : ℤ) (fun k ↦ -c k) j)
        (fun k ↦ Fin.cases 0 (fun l ↦ A k l) j) i
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · intro j hj
        exact (Fin.not_lt_zero j hj).elim
      · intro j
        refine Fin.cases ?_ (fun l ↦ ?_) j
        · intro _; rfl
        · intro hl
          exact htri k l (Fin.succ_lt_succ_iff.mp hl)
    · intro i
      refine Fin.cases ?_ (fun k ↦ hpos k) i
      change 0 < (addOrderOf (h 0) : ℤ)
      exact_mod_cast addOrderOf_pos (h 0)
    · intro j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [Fin.sum_univ_succ, H, addOrderOf_nsmul_eq_zero]
      · simp [Fin.sum_univ_succ, H, hc]
    · have hcard := S.card_eq_card_quotient_mul_card_addSubgroup
      rw [show Nat.card S = addOrderOf (h 0) from Nat.card_zmultiples (h 0),
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
      rw [Fin.prod_univ_succ]
      simp only [H, Fin.cases_zero, Fin.cases_succ, Int.natAbs_natCast]
      calc
        _ ≤ addOrderOf (h 0) * Fintype.card (G ⧸ S) := Nat.mul_le_mul_left _ hprod
        _ = Fintype.card G := (Nat.mul_comm ..).trans hcard.symm

end E1D
