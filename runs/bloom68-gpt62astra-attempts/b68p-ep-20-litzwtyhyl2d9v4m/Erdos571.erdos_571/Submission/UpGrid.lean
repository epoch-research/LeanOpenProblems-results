import Submission.UpFin

/-! A quantitative rectangular grid in a two-scale dense incidence relation. -/
namespace E571.Up
noncomputable section
open Function Finset
open scoped Classical

def gridQ (B J : ℕ) := 2*B*J
def gridC (K J B m : ℕ) := 2*B*K*(2*gridQ B J*K)^m

theorem common_grid {α β : Type} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    {K J B N d m : ℕ} (hJ : 0 < J) (hN : 0 < N) (hd : 2*gridQ B J*m+1 ≤ d)
    (hX : X.card ≤ K*d) (hY : Y.card ≤ J*N)
    (hden : d*N ≤ B*(∑ y ∈ Y, (X.filter (fun x => R x y)).card)) :
    ∃ U ⊆ X, U.card = m ∧ ∃ T ⊆ Y, N ≤ gridC K J B m*T.card ∧ ∀ x ∈ U, ∀ y ∈ T, R x y := by
  let q := gridQ B J
  let deg (y : β) := (X.filter (fun x => R x y)).card
  let H := Y.filter (fun y => d ≤ q*deg y)
  let L := Y.filter (fun y => ¬ d ≤ q*deg y)
  have hsplit : (∑ y ∈ H, deg y) + (∑ y ∈ L, deg y) = ∑ y ∈ Y, deg y := sum_filter_add_sum_filter_not ..
  have hlow : 2*B*(∑ y ∈ L, deg y) ≤ d*N := by
    apply Nat.le_of_mul_le_mul_left (c := J) _ hJ
    calc J*(2*B*(∑ y ∈ L, deg y)) = ∑ y ∈ L, q*deg y := by rw [← mul_sum]; dsimp only [q,gridQ]; ring
         _ ≤ L.card*d := sum_le_card_nsmul _ _ _ (fun y hy => (lt_of_not_ge (mem_filter.mp hy).2).le)
         _ ≤ J*N*d := Nat.mul_le_mul_right _ ((card_filter_le ..).trans hY)
         _ = _ := by ring
  have hhigh : d*N ≤ 2*B*(∑ y ∈ H, deg y) := by
    change d*N ≤ B*∑ y ∈ Y, deg y at hden
    rw [← hsplit,mul_add] at hden; rw [mul_assoc] at hlow ⊢; omega
  have hpop : N ≤ 2*B*K*H.card := by
    apply Nat.le_of_mul_le_mul_left (c := d) _ (by omega)
    calc d*N ≤ 2*B*(∑ y ∈ H, deg y) := hhigh
         _ ≤ 2*B*(H.card*(K*d)) := Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ (fun y _ => (card_filter_le ..).trans hX))
         _ = _ := by ring
  have build (i : ℕ) (hi : i ≤ m) : ∃ U ⊆ X, U.card = i ∧ ∃ T ⊆ H,
      N ≤ gridC K J B i*T.card ∧ ∀ x ∈ U, ∀ y ∈ T, R x y := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,rfl,H,Subset.rfl,by simpa [gridC] using hpop,by simp⟩
    | succ i ih =>
      obtain ⟨U,hU,hu,T,hT,ht,hR⟩ := ih (by omega)
      let Z := X \ U
      let left (y : β) := Z.filter (fun x => R x y)
      let right (x : α) := T.filter (fun y => R x y)
      have hleft y (hy : y ∈ T) : d ≤ (2*q)*(left y).card := by
        have he : (X.filter (fun x => R x y)) \ U = left y := by ext z; simp [left,Z,and_assoc,and_left_comm,and_comm]
        have hc := le_card_sdiff U (X.filter (fun x => R x y)); rw [he,hu] at hc
        change deg y - i ≤ (left y).card at hc
        have hdeg := (mem_filter.mp (hT hy)).2
        have hq := Nat.mul_le_mul_left q (show deg y ≤ (left y).card + i by omega); rw [mul_add] at hq
        have hud : (2*q)*i ≤ (2*q)*m := Nat.mul_le_mul_left _ (by omega)
        change (2*q)*m+1 ≤ d at hd
        simp only [Nat.mul_assoc] at hud hd ⊢; omega
      have hTpos : T.Nonempty := by by_contra h; simp [not_nonempty_iff_eq_empty.mp h] at ht; omega
      obtain ⟨y,hy⟩ := hTpos
      have hZ : Z.Nonempty := by by_contra h; have h := hleft y hy; simpa [left,not_nonempty_iff_eq_empty.mp ‹¬ Z.Nonempty›,show d ≠ 0 by omega] using h
      obtain ⟨x,hx,hmax⟩ := Z.exists_max_image (fun x => (right x).card) hZ
      have hsum : ∑ y ∈ T,(left y).card = ∑ x ∈ Z,(right x).card := by simp only [left,right,card_filter]; rw [sum_comm]
      have hav : T.card ≤ (2*q*K)*(right x).card := by
        apply Nat.le_of_mul_le_mul_right (c := d) _ (by omega)
        calc T.card*d = ∑ _ ∈ T,d := by simp
             _ ≤ ∑ y ∈ T,(2*q)*(left y).card := sum_le_sum hleft
             _ = (2*q)*(∑ x ∈ Z,(right x).card) := by rw [← mul_sum,hsum]
             _ ≤ (2*q)*(Z.card*(right x).card) := Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ hmax)
             _ ≤ (2*q)*((K*d)*(right x).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((card_le_card (show Z ⊆ X from sdiff_subset)).trans hX))
             _ = _ := by ring
      refine ⟨insert x U,insert_subset (mem_sdiff.mp hx).1 hU,by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,hu],right x,(filter_subset ..).trans hT,?_,?_⟩
      · exact ht.trans ((Nat.mul_le_mul_left (gridC K J B i) hav).trans_eq (by simp [gridC,q,pow_succ,mul_assoc]))
      · intro a ha b hb; rcases mem_insert.mp ha with rfl|ha
        · exact (mem_filter.mp hb).2
        · exact hR _ ha _ (mem_filter.mp hb).1
  obtain ⟨U,hU,hm,T,hT,hsize,h⟩ := build m le_rfl
  exact ⟨U,hU,hm,T,hT.trans (filter_subset ..),hsize,h⟩
end
end E571.Up
