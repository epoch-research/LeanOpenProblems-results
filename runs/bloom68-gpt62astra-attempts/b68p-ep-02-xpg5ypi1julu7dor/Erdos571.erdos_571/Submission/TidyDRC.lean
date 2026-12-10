import Submission.Common

/-! Transposed dependent random choice for an unequal bipartite relation. We count
by successive choices of distinct vertices on the small side. Popular large-side
vertices retain many choices even after all previously selected vertices are removed. -/

namespace E571.TidyProof
open Finset

open scoped Classical in
/-- `T` is the natural scale of the large part (later `d^(j-1)`). Neither the
size comparison `Q` nor the degree cutoff depends on the definition of `rel`. -/
theorem unequal_drc (K P H s : ℕ) (hP : 0 < P) (hH : 0 < H) :
    ∃ Q D : ℕ, ∀ {V : Type} (U Y : Finset V) (rel : V → V → Prop) (d T : ℕ),
      D ≤ d → 0 < T → U.card ≤ K*d → Y.card ≤ P*T →
      d*T ≤ H * ∑ y ∈ Y, (U.filter fun x ↦ rel x y).card →
      ∃ R Z : Finset V, R ⊆ U ∧ R.card = s ∧ Z ⊆ Y ∧ T ≤ Q*Z.card ∧
        ∀ x ∈ R, ∀ y ∈ Z, rel x y := by
  classical
  let B := 2*H*P
  let C := 2*H*K
  let J := 2*B*K
  refine ⟨C*J^s, 2*B*s+1, ?_⟩
  intro V U Y rel d T hd hT hU hY he
  have hd' : 0 < d := by omega
  let N (y : V) := U.filter fun x ↦ rel x y
  let pop := Y.filter fun y ↦ d ≤ B*(N y).card
  have hsize : T ≤ C*pop.card := by
    have hsum : B * ∑ y ∈ Y, (N y).card ≤ pop.card*(B*(K*d)) + Y.card*d := by
      rw [mul_sum]
      calc
        _ ≤ ∑ y ∈ Y, ((if d ≤ B*(N y).card then B*(K*d) else 0) + d) := by
          apply sum_le_sum
          intro y hy
          split_ifs with h
          · exact (Nat.mul_le_mul_left B ((card_filter_le ..).trans hU)).trans (Nat.le_add_right ..)
          · omega
        _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [pop]
    have hh : B*(d*T) ≤ H*(pop.card*(B*(K*d)) + P*T*d) := calc
      _ ≤ B*(H * ∑ y ∈ Y, (N y).card) := Nat.mul_le_mul_left B he
      _ = H*(B * ∑ y ∈ Y, (N y).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left H (hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hY) _))
    apply Nat.le_of_mul_le_mul_left (c := H*P*d) _ (by positivity)
    dsimp [B, C] at hh ⊢
    linarith only [hh]
  have aux (t : ℕ) (ht : t ≤ s) : ∃ R Z : Finset V, R ⊆ U ∧ R.card = t ∧ Z ⊆ pop ∧
      T ≤ C*J^t*Z.card ∧ ∀ x ∈ R, ∀ y ∈ Z, rel x y := by
    induction t with
    | zero => exact ⟨∅, pop, empty_subset _, by simp, Subset.rfl, by simpa using hsize, by simp⟩
    | succ t ih =>
      obtain ⟨R,Z,hRU,hR,hZ,hcount,hrel⟩ := ih (by omega)
      let U' := U \ R
      have hav (y) (hy : y ∈ Z) : d ≤ 2*B*(U'.filter fun x ↦ rel x y).card := by
        have hpop := (mem_filter.mp (hZ hy)).2
        have eq : N y \ R = U'.filter fun x ↦ rel x y := by ext x; simp [N,U']; tauto
        have h₁ : (N y).card ≤ (U'.filter fun x ↦ rel x y).card + R.card :=
          eq ▸ (card_le_card_sdiff_add_card (s := N y) (t := R))
        have h₂ := Nat.mul_le_mul_left B h₁
        have h₃ := Nat.mul_le_mul_left (2*B) (show t ≤ s by omega)
        rw [Nat.mul_add,hR] at h₂
        change d ≤ B*(N y).card at hpop
        linarith only [hpop,h₂,h₃,hd]
      have hne : U'.Nonempty := by
        obtain ⟨y,hy⟩ : Z.Nonempty := card_pos.mp (by by_contra! hc; simp [Nat.eq_zero_of_le_zero hc] at hcount; omega)
        have hh := hav y hy
        by_contra! h
        rw [h] at hh
        simp at hh; omega
      obtain ⟨x,hx,hmax⟩ := exists_max_image U' (fun x ↦ (Z.filter (rel x)).card) hne
      let Z' := Z.filter (rel x)
      have hfrac : Z.card ≤ J*Z'.card := by
        apply Nat.le_of_mul_le_mul_right (c := d) _ hd'
        calc
          Z.card*d ≤ ∑ y ∈ Z, 2*B*(U'.filter fun x ↦ rel x y).card := Z.card_nsmul_le_sum _ _ hav
          _ = 2*B* ∑ y ∈ Z, (U'.filter fun x ↦ rel x y).card := by rw [mul_sum]
          _ = 2*B* ∑ x ∈ U', (Z.filter (rel x)).card := congrArg _
            (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U') (t := Z) rel).symm
          _ ≤ 2*B*(U'.card*Z'.card) := Nat.mul_le_mul_left _ (U'.sum_le_card_nsmul _ _ hmax)
          _ ≤ 2*B*((K*d)*Z'.card) := by gcongr; exact (card_le_card sdiff_subset).trans hU
          _ = J*Z'.card*d := by dsimp [J]; ring
      have hxu := mem_sdiff.mp hx
      refine ⟨insert x R,Z',insert_subset hxu.1 hRU,by rw [card_insert_of_notMem hxu.2,hR],
        (filter_subset ..).trans hZ,hcount.trans ?_,?_⟩
      · calc
          C*J^t*Z.card ≤ C*J^t*(J*Z'.card) := Nat.mul_le_mul_left _ hfrac
          _ = _ := by rw [pow_succ]; ring
      · intro a ha y hy
        rcases mem_insert.mp ha with rfl | ha
        · exact (mem_filter.mp hy).2
        · exact hrel a ha y (mem_filter.mp hy).1
  obtain ⟨R,Z,hRU,hR,hZ,hc,hr⟩ := aux s le_rfl
  exact ⟨R,Z,hRU,hR,hZ.trans (filter_subset ..),hc,hr⟩

end E571.TidyProof
