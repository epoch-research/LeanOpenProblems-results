import Submission.PathDefs

namespace E571.Extracting
open Finset
open scoped Classical
noncomputable section

/-- Split a sum into a small exceptional family and uniformly bounded other terms. -/
theorem split_sum_bound {α : Type*} (s : Finset α) (P : α → Prop) (f : α → ℕ)
    (A B : ℕ) (ha : ∀ x ∈ s, P x → f x ≤ A) (hb : ∀ x ∈ s, ¬P x → f x ≤ B) :
    ∑ x ∈ s, f x ≤ (s.filter P).card * A + s.card * B := by
  rw [← sum_filter_add_sum_filter_not s P f]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _x ∈ s.filter P, A := sum_le_sum fun x hx => ha x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      _ = _ := by simp
  · calc
      _ ≤ ∑ _x ∈ s.filter (fun x => ¬P x), B := sum_le_sum fun x hx => hb x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      _ = (s.filter (fun x => ¬P x)).card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right B (card_filter_le ..)

/-- Many incidences force a large set of columns with many available rows each. -/
private theorem dense_columns {α β : Type*} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    {D E B : ℕ} (hd : 0 < D) (hx : X.card ≤ D) (hy : Y.card ≤ E)
    (hdens : D * E ≤ B * (((X ×ˢ Y).filter fun xy => R xy.1 xy.2).card)) :
    ∃ T : Finset β, T ⊆ Y ∧ E ≤ 2*B*T.card ∧
      ∀ y ∈ T, D ≤ 2*B*(X.filter (fun x => R x y)).card := by
  let deg (y : β) := (X.filter (fun x => R x y)).card
  let P (y : β) := D ≤ 2*B*deg y
  let T := Y.filter P
  refine ⟨T,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  have hi : (((X ×ˢ Y).filter fun xy => R xy.1 xy.2).card) = ∑ y ∈ Y, deg y := by
    simp only [deg, card_filter, sum_product_right]
  rw [hi] at hdens
  have h := split_sum_bound Y P (fun y => 2*B*deg y) (2*B*D) D
    (fun y _ _ => Nat.mul_le_mul_left _ ((card_filter_le ..).trans hx))
    (fun y _ hn => le_of_lt (Nat.lt_of_not_ge hn))
  rw [← mul_sum] at h
  have h' : 2*B*(∑ y ∈ Y, deg y) ≤ T.card*(2*B*D) + Y.card*D := by
    convert! h using 1; dsimp only [T]; congr!
  apply Nat.le_of_mul_le_mul_left (c := D) _ hd
  have hy' := Nat.mul_le_mul_right D hy
  nlinarith only [hdens,h',hy']

/-- From uniformly dense columns, select a row preserving a constant fraction of them. -/
private theorem pick_row {α β : Type*} (X : Finset α) (Z : Finset β) (R : α → β → Prop)
    {D A : ℕ} (hd : 0 < D) (hx : X.card ≤ D) (hz : Z.Nonempty)
    (hcol : ∀ y ∈ Z, D ≤ A*(X.filter (fun x => R x y)).card) :
    ∃ x ∈ X, Z.card ≤ A*(Z.filter (R x)).card := by
  have hne : X.Nonempty := by
    obtain ⟨y,hy⟩ := hz
    have h := hcol y hy
    by_contra! hX
    simp [hX] at h; omega
  obtain ⟨x,hx',hm⟩ := X.exists_max_image (fun x => (Z.filter (R x)).card) hne
  refine ⟨x,hx',Nat.le_of_mul_le_mul_left (c := D) ?_ hd⟩
  calc
    D * Z.card = ∑ _y ∈ Z, D := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ Z, A*(X.filter fun x => R x y).card := sum_le_sum hcol
    _ = A * ∑ x ∈ X, (Z.filter (R x)).card := by
      rw [← mul_sum]; congr 1; simp only [card_filter]; exact sum_comm
    _ ≤ A * ∑ _x ∈ X, (Z.filter (R x)).card := Nat.mul_le_mul_left _ (sum_le_sum hm)
    _ ≤ A * (D * (Z.filter (R x)).card) := by simpa using Nat.mul_le_mul_left A (Nat.mul_le_mul_right (Z.filter (R x)).card hx)
    _ = _ := by ac_rfl

def rectLoss (B s : ℕ) : ℕ := 2*B*(4*B)^s

/-- An `s`-element set of distinct rows and a common neighborhood of density at least
`1 / rectLoss B s`. Rows and columns need not be disjoint. -/
theorem common_rectangle {α β : Type*} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    (s : ℕ) {D E B : ℕ} (hd : 0 < D) (he : 0 < E) (hbig : 4*B*s ≤ D)
    (hx : X.card ≤ D) (hy : Y.card ≤ E)
    (hdens : D*E ≤ B * (((X ×ˢ Y).filter fun xy => R xy.1 xy.2).card)) :
    ∃ (rows : Fin s ↪ α) (Z : Finset β), (∀ i, rows i ∈ X) ∧ Z ⊆ Y ∧
      (∀ i y, y ∈ Z → R (rows i) y) ∧ E ≤ rectLoss B s * Z.card := by
  obtain ⟨T,hTY,hT,ht⟩ := dense_columns X Y R hd hx hy hdens
  have grow (n : ℕ) (hn : n ≤ s) : ∃ (U : Finset α) (Z : Finset β), U ⊆ X ∧ U.card = n ∧
      Z ⊆ T ∧ (∀ x ∈ U, ∀ y ∈ Z, R x y) ∧ E ≤ rectLoss B n * Z.card := by
    induction n with
    | zero => exact ⟨∅,T,empty_subset _,card_empty,Subset.rfl,by simp,by simpa [rectLoss] using hT⟩
    | succ n ih =>
      obtain ⟨U,Z,hUX,hU,hZT,huz,hsz⟩ := ih (by omega)
      let F := X \ U
      have hz : Z.Nonempty := by
        apply card_pos.mp; by_contra! h; rw [show Z.card = 0 by omega,mul_zero] at hsz; omega
      have hc (y) (hyZ : y ∈ Z) : D ≤ 4*B*(F.filter fun x => R x y).card := by
        have h1 := ht y (hZT hyZ)
        have h2 : (X.filter (fun x => R x y)).card ≤ (F.filter (fun x => R x y)).card + n := by
          rw [← hU]; convert! (card_le_card_sdiff_add_card (s := X.filter fun x => R x y) (t := U)) using 2
          congr 1; ext x; simp [F,and_assoc,and_comm]
        have h3 := Nat.mul_le_mul_left (2*B) h2
        have h4 := (Nat.mul_le_mul_left (4*B) (show n ≤ s by omega)).trans hbig
        nlinarith only [h1,h3,h4]
      obtain ⟨x,hxF,hxZ⟩ := pick_row F Z R hd ((card_le_card sdiff_subset).trans hx) hz hc
      obtain ⟨hxX,hxU⟩ := mem_sdiff.mp hxF
      refine ⟨insert x U, Z.filter (R x),insert_subset hxX hUX,by simp [hxU,hU],
        (filter_subset ..).trans hZT,?_,?_⟩
      · intro a ha y hy'
        rcases mem_insert.mp ha with rfl | ha
        · exact (mem_filter.mp hy').2
        · exact huz a ha y (mem_filter.mp hy').1
      · exact (hsz.trans (Nat.mul_le_mul_left _ hxZ)).trans_eq (by simp [rectLoss,pow_succ]; ac_rfl)
  obtain ⟨U,Z,hUX,hU,hZT,huz,hsz⟩ := grow s le_rfl
  let e := (Fintype.equivFinOfCardEq (α := ↥U) (by simpa using hU)).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), Z, fun i => hUX (e i).property,
    hZT.trans hTY, fun i => huz _ (e i).property,hsz⟩

end
end E571.Extracting
