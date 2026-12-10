import Submission.E713.RoundCover

/-!
# From coset edit counts to point-pair cover agreement

A change of one point in a row costs at most twice the size of that row in ordered
within-row pairs. The bound sums over rows, including rows replaced by the empty set;
it needs no hypothesis on degrees of points *after* rounding.
-/

namespace E713.Round
open Finset
noncomputable section
variable {K R : Type*} [Fintype K] [DecidableEq K]

lemma hits_finset (s : Finset K) : hits (fun x => x ∈ s) = s.card := by
  classical
  rw [hits_eq_card, Fintype.card_subtype]; simp

omit [Fintype K] in
lemma loss_mem_finset (s v : Finset K) : loss (fun x : s => x.val ∈ v) = (s \ v).card := by
  classical
  unfold loss; rw [hits_eq_card, ← Fintype.card_coe (s := s \ v)]
  apply Fintype.card_congr
  exact { toFun := fun x => ⟨x.val.val,mem_sdiff.mpr ⟨x.val.property,x.property⟩⟩
          invFun := fun x => ⟨⟨x.val,(mem_sdiff.mp x.property).1⟩,(mem_sdiff.mp x.property).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

omit [Fintype K] in
lemma lost_pairs (s v : Finset K) : ((s ×ˢ s) \ (v ×ˢ v)).card ≤ 2*s.card*(s \ v).card := by
  classical
  have sub : (s ×ˢ s) \ (v ×ˢ v) ⊆ ((s \ v) ×ˢ s) ∪ (s ×ˢ (s \ v)) := by
    intro p hp
    obtain ⟨hs,hv⟩ := mem_sdiff.mp hp; obtain ⟨ha,hb⟩ := mem_product.mp hs
    by_cases h : p.1 ∈ v
    · exact mem_union_right _ (mem_product.mpr ⟨ha,mem_sdiff.mpr ⟨hb,fun h' => hv (mem_product.mpr ⟨h,h'⟩)⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨ha,h⟩,hb⟩)
  apply ((card_le_card sub).trans (card_union_le _ _)).trans_eq
  rw [card_product, card_product]; ring

variable [Fintype R]

/-- Total budget of row edits, weighted by the two row sizes. -/
def editBudget (old new : R → Finset K) : ℕ := ∑ r,
  (2*(old r).card*(old r \ new r).card + 2*(new r).card*(new r \ old r).card)

theorem cover_edit_bound (old new : R → Finset K) :
    loss (fun p : K × K => cover (fun r => ↑(old r)) p = cover (fun r => ↑(new r)) p) ≤
      editBudget old new := by
  classical
  let Δ (r : R) := ((old r ×ˢ old r) \ (new r ×ˢ new r)) ∪ ((new r ×ˢ new r) \ (old r ×ˢ old r))
  have hΔ (r : R) := (card_union_le ((old r ×ˢ old r) \ (new r ×ˢ new r))
    ((new r ×ˢ new r) \ (old r ×ˢ old r))).trans (Nat.add_le_add (lost_pairs _ _) (lost_pairs _ _))
  have h := hits_mono (Q := fun p : K × K => p ∈ univ.biUnion Δ) (P := fun p : K × K =>
    cover (fun r => ↑(old r)) p ≠ cover (fun r => ↑(new r)) p) (by
      intro p hn; by_contra he; apply hn; ext r
      have hd : p ∉ Δ r := fun hp => he (mem_biUnion.mpr ⟨r,mem_univ _,hp⟩)
      change (p.1 ∈ old r ∧ p.2 ∈ old r) ↔ (p.1 ∈ new r ∧ p.2 ∈ new r)
      simp only [Δ, mem_union, mem_sdiff, mem_product] at hd; tauto)
  rw [hits_finset] at h
  exact (h.trans card_biUnion_le).trans (sum_le_sum (fun r _ => hΔ r))

/-- Add the budget of pairs without suitable original witnesses. -/
theorem goodCover_edit_bound (old new : R → Finset K) :
    loss (GoodCover old (fun r => ↑(new r))) ≤ editBudget old new +
      loss (fun p : K × K => ∃ r s, r ∈ cover (fun i => ↑(old i)) p ∧
        s ∈ cover (fun i => ↑(old i)) p ∧ ((old r) ∩ (old s)).card ≤ 3) :=
  (loss_and_le _ _).trans (Nat.add_le_add_right (cover_edit_bound _ _) _)

namespace CosetFit
variable [AddCommGroup K] {S : Finset K} {c : K} {t : ℕ} (F : CosetFit S c t)

open Classical in
def cell : Finset K := univ.filter fun x => x-F.g ∈ F.H

omit [DecidableEq K] in
lemma mem_cell {x : K} : x ∈ F.cell ↔ x-F.g ∈ F.H := by classical simp [cell]

def cellEquiv : F.H ≃ F.cell where
  toFun h := ⟨F.g+h.val,F.mem_cell.mpr (by simp)⟩
  invFun x := ⟨x.val-F.g,F.mem_cell.mp x.property⟩
  left_inv _ := by apply Subtype.ext; simp
  right_inv _ := by apply Subtype.ext; simp

omit [DecidableEq K] in
lemma isCoset : CosetOrEmpty (↑F.cell : Set K) := Or.inr ⟨F.g,F.H,fun _ => F.mem_cell⟩

omit [DecidableEq K] in
lemma card_cell : F.cell.card = Nat.card F.H := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]; exact (Nat.card_congr F.cellEquiv).symm

lemma old_sdiff : (S \ F.cell).card ≤ t := by
  rw [← loss_mem_finset]; simpa only [mem_cell] using F.outside

lemma cell_sdiff : (F.cell \ S).card ≤ 5*t := by
  classical
  rw [← loss_mem_finset, ← loss_comp_equiv F.cellEquiv]; exact F.missing

end CosetFit
end
end E713.Round
