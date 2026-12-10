import Submission.Framework

/-! # Common rich partners, counted with their incident pairs as weights -/

namespace E571.Heavy

/-- Prune terminals of small degree, then pin distinct first coordinates one at a
 time. Each pin preserves a constant fraction of the *pairs*, not just terminals. -/
theorem common_partners {V : Type} (X Y : Finset V) (R : Finset (V × V)) (h B : ℕ)
    (hR : R ⊆ X ×ˢ Y) (hB : 0 < B) (hdense : X.card * Y.card ≤ B * R.card)
    (hsize : 4*B*h < X.card) :
    ∃ S ⊆ X, S.card = h ∧ ∃ T ⊆ R,
      (∀ p ∈ T, ∀ x ∈ S, (x,p.2) ∈ R) ∧ R.card ≤ 2*(4*B)^h*T.card := by
  classical
  let N (y : V) := X.filter fun x => (x,y) ∈ R
  let good (p : V × V) := X.card ≤ 2*B*(N p.2).card
  let F := R.filter good
  let bad := R.filter fun p => ¬good p
  have hcost : 2*B*bad.card ≤ X.card*Y.card := by
    have he : bad.card = ∑ y ∈ Y, (bad.filter fun p => p.2 = y).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp => (Finset.mem_product.mp (hR (Finset.mem_filter.mp hp).1)).2
    rw [he, Finset.mul_sum, mul_comm X.card]
    calc ∑ y ∈ Y, 2*B*(bad.filter fun p => p.2 = y).card ≤ ∑ _y ∈ Y, X.card := by
           apply Finset.sum_le_sum
           intro y _
           let F' := bad.filter fun p => p.2 = y
           by_cases hne : F'.Nonempty
           · obtain ⟨p,hp⟩ := hne
             obtain ⟨hb,hy⟩ := Finset.mem_filter.mp hp
             have hl := (Finset.mem_filter.mp hb).2
             change ¬ X.card ≤ 2*B*(N p.2).card at hl
             rw [hy] at hl
             apply le_trans _ (le_of_lt (lt_of_not_ge hl))
             apply Nat.mul_le_mul_left
             apply Finset.card_le_card_of_injOn Prod.fst
             · intro a ha
               obtain ⟨hb,he⟩ := Finset.mem_filter.mp ha
               have haR := (Finset.mem_filter.mp hb).1
               exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hR haR)).1, he ▸ haR⟩
             · intro a ha b hb he
               exact Prod.ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
           · have he := Finset.not_nonempty_iff_eq_empty.mp hne
             change 2*B*F'.card ≤ _
             simp [he]
         _ = _ := by simp
  have hret : R.card ≤ 2*F.card := by
    have hh : 2*bad.card ≤ R.card := Nat.le_of_mul_le_mul_left (c := B) (by
      calc B*(2*bad.card) = 2*B*bad.card := by ac_rfl
           _ ≤ _ := hcost.trans hdense) hB
    have hs : F.card + bad.card = R.card := Finset.card_filter_add_card_filter_not good
    omega
  have select (i : ℕ) (hi : i ≤ h) : ∃ S ⊆ X, S.card = i ∧ ∃ T ⊆ F,
      (∀ p ∈ T, ∀ x ∈ S, (x,p.2) ∈ R) ∧ F.card ≤ (4*B)^i*T.card := by
    induction i with
    | zero => exact ⟨∅, Finset.empty_subset _, by simp, F, Finset.Subset.rfl, by simp, by simp⟩
    | succ i ih =>
      obtain ⟨S,hS,hSc,T,hT,hcommon,hcount⟩ := ih (by omega)
      let Z := X \ S
      have hz : Z.Nonempty := by
        obtain ⟨x,hx,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := X) (by
          have hb1 : 1 ≤ 4*B := by omega
          have hl : 1*h ≤ (4*B)*h := Nat.mul_le_mul_right _ hb1
          omega)
        exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,hs⟩⟩
      let T' (x : V) := T.filter fun p => (x,p.2) ∈ R
      obtain ⟨x,hx,hmax⟩ := Z.exists_max_image (fun x => (T' x).card) hz
      have hn (p : V × V) (hp : p ∈ T) : X.card ≤ 4*B*(Z.filter fun x => (x,p.2) ∈ R).card := by
        have hg : X.card ≤ 2*B*(N p.2).card := (Finset.mem_filter.mp (hT hp)).2
        have he : N p.2 \ S = Z.filter fun x => (x,p.2) ∈ R := by ext; simp [N,Z]; tauto
        have hl := Finset.card_le_card_sdiff_add_card (s := N p.2) (t := S)
        rw [he,hSc] at hl
        have ha := hg.trans (Nat.mul_le_mul_left (2*B) hl)
        rw [Nat.mul_add] at ha
        have hb : 4*B*i ≤ 4*B*h := Nat.mul_le_mul_left _ (by omega)
        have hc : 4*B*i = 2*(2*B*i) := by ring
        rw [hc] at hb
        rw [show 4*B*(Z.filter fun x => (x,p.2) ∈ R).card = 2*(2*B*(Z.filter fun x => (x,p.2) ∈ R).card) by ring]
        omega
      have hswap : ∑ p ∈ T, (Z.filter fun x => (x,p.2) ∈ R).card = ∑ x ∈ Z, (T' x).card := by
        simp only [T', Finset.card_filter]; exact Finset.sum_comm
      have hstep : T.card ≤ 4*B*(T' x).card := by
        apply Nat.le_of_mul_le_mul_left (c := X.card) _ (by omega)
        calc X.card*T.card = ∑ _p ∈ T, X.card := by simp [mul_comm]
             _ ≤ ∑ p ∈ T, 4*B*(Z.filter fun x => (x,p.2) ∈ R).card := Finset.sum_le_sum hn
             _ = 4*B*∑ x ∈ Z, (T' x).card := by rw [← Finset.mul_sum, hswap]
             _ ≤ 4*B*∑ _u ∈ Z, (T' x).card := Nat.mul_le_mul_left _ (Finset.sum_le_sum hmax)
             _ ≤ X.card*(4*B*(T' x).card) := by
               simp only [Finset.sum_const, smul_eq_mul]
               calc _ ≤ 4*B*(X.card*(T' x).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_card (show Z ⊆ X from Finset.sdiff_subset)))
                    _ = _ := by ac_rfl
      obtain ⟨hxX,hxS⟩ := Finset.mem_sdiff.mp hx
      refine ⟨insert x S, Finset.insert_subset hxX hS, by simp [hxS,hSc], T' x,
        (Finset.filter_subset ..).trans hT, ?_, ?_⟩
      · intro p hp u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact (Finset.mem_filter.mp hp).2
        · exact hcommon p (Finset.mem_filter.mp hp).1 u hu
      · exact (hcount.trans (Nat.mul_le_mul_left _ hstep)).trans_eq (by rw [pow_succ]; ac_rfl)
  obtain ⟨S,hS,hs,T,hT,hr,hcnt⟩ := select h le_rfl
  exact ⟨S,hS,hs,T,hT.trans (Finset.filter_subset ..),hr,
    (hret.trans (Nat.mul_le_mul_left 2 hcnt)).trans_eq (mul_assoc ..).symm⟩

end E571.Heavy
