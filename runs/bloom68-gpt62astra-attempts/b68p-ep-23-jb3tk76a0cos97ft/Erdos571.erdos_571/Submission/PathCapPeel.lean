import Submission.Host

/-! # Charging positive fibres in a finite peeling process

The keys need not form a partition. Erasing a fibre erases its key permanently;
other (overlapping) fibres are tested on the *remaining* rows.
-/
namespace E571.PathCap
open Finset
noncomputable section
variable {α β : Type*}

open scoped Classical in
def fiber (F : Finset α) (key : α → β) (v : β) : Finset α := F.filter (fun p => key p = v)

@[simp] lemma mem_fiber {F : Finset α} {key : α → β} {v : β} {p : α} :
    p ∈ fiber F key v ↔ p ∈ F ∧ key p = v := by classical simp [fiber]

lemma card_le_fibers (F : Finset α) (key : α → β) (T : Finset β) {c : ℕ}
    (maps : ∀ p ∈ F, key p ∈ T) (bound : ∀ v ∈ T, #(fiber F key v) ≤ c) : #F ≤ #T*c := by
  classical
  rw [card_eq_sum_card_fiberwise (f := key) (t := T) maps]
  simpa [fiber] using sum_le_sum (s := T) bound

open scoped Classical in
lemma peel (F : Finset α) (keys : Finset β) (rel : α → β → Prop) (cost : β → ℕ) :
    ∃ S ⊆ F, #F ≤ #S + ∑ k ∈ keys, cost k ∧
      ∀ k ∈ keys, ∀ p ∈ S, rel p k → cost k < #(S.filter (fun x => rel x k)) := by
  classical
  by_cases done : ∀ k ∈ keys, ∀ p ∈ F, rel p k → cost k < #(F.filter (fun x => rel x k))
  · exact ⟨F,Subset.rfl,Nat.le_add_right ..,done⟩
  push Not at done
  obtain ⟨k,hk,p,_,_,small⟩ := done
  let dead := F.filter (fun x => rel x k)
  obtain ⟨S,sub,loss,core⟩ := peel (F \ dead) (keys.erase k) rel cost
  refine ⟨S,sub.trans sdiff_subset,?_,?_⟩
  · have size : #(F \ dead) = #F-#dead := card_sdiff_of_subset (filter_subset ..)
    have price := add_sum_erase keys cost hk
    change #dead ≤ cost k at small; omega
  · intro v hv x hx he
    by_cases e : v = k
    · subst v; obtain ⟨hF,hn⟩ := mem_sdiff.mp (sub hx); exact (hn (mem_filter.mpr ⟨hF,he⟩)).elim
    · exact core v (mem_erase.mpr ⟨e,hv⟩) x hx he
termination_by keys.card
decreasing_by exact card_erase_lt_of_mem hk

open scoped Classical in
/-- Four projections sharing a common population, with independent prices.
The cardinal loss is charged to the *original* images just once. -/
lemma peel_four {B C D E : Type*} (F : Finset α) (b : α → B) (c : α → C) (d : α → D) (e : α → E)
    (w x y z : ℕ) : ∃ S ⊆ F,
      #F ≤ #S + (#(F.image b)*w + #(F.image c)*x + #(F.image d)*y + #(F.image e)*z) ∧
      ∀ p ∈ S, w < #(fiber S b (b p)) ∧ x < #(fiber S c (c p)) ∧
        y < #(fiber S d (d p)) ∧ z < #(fiber S e (e p)) := by
  classical
  let keys := (F.image b).disjSum ((F.image c).disjSum ((F.image d).disjSum (F.image e)))
  let rel (p : α) : B ⊕ C ⊕ D ⊕ E → Prop := Sum.elim (b p = ·) (Sum.elim (c p = ·) (Sum.elim (d p = ·) (e p = ·)))
  let price : B ⊕ C ⊕ D ⊕ E → ℕ := Sum.elim (fun _ => w) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) (fun _ => z)))
  obtain ⟨S,hS,h,core⟩ := peel F keys rel price
  refine ⟨S,hS,?_,fun p hp => ?_⟩
  · simpa [keys,price,sum_disjSum,add_assoc] using h
  · have hm := hS hp
    exact ⟨core (.inl (b p)) (by simp [keys,mem_image_of_mem b hm]) p hp rfl,
      core (.inr (.inl (c p))) (by simp [keys,mem_image_of_mem c hm]) p hp rfl,
      core (.inr (.inr (.inl (d p)))) (by simp [keys,mem_image_of_mem d hm]) p hp rfl,
      core (.inr (.inr (.inr (e p)))) (by simp [keys,mem_image_of_mem e hm]) p hp rfl⟩

end
end E571.PathCap
