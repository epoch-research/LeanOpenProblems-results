import Submission.Light.PLProjection

/-! # A finite black-white sample, using all subsets and double counting -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {α V : Type} [Fintype V]

/-- Simultaneously force at most J prescribed black/white vertex colours per
item. One sample saves at least a 2^{-J} fraction of all items. -/
theorem colour_sample (E : Finset α) (yes no : α→Finset V) (J : ℕ)
    (ok : ∀ e∈E, Disjoint (yes e) (no e)) (sz : ∀ e∈E, (yes e∪no e).card≤J) :
    ∃ S : Finset V, E.card ≤ 2^J*(E.filter (fun e => yes e⊆S ∧ Disjoint (no e) S)).card := by
  let good e (S : Finset V) := yes e⊆S ∧ Disjoint (no e) S
  let Z := (univ : Finset V).powerset
  have hitem e (he : e∈E) : Z.card ≤ 2^J*(Z.filter (good e)).card := by
    let B := yes e∪no e
    let free := (univ : Finset V)\B
    have hsub : free.powerset.card ≤ (Z.filter (good e)).card := by
      apply card_le_card_of_injOn (fun s => s∪yes e)
      · intro s hs; refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),subset_union_right,?_⟩
        refine disjoint_left.mpr ?_; intro x hx hh
        rcases mem_union.mp hh with h|h
        · exact (mem_sdiff.mp (mem_powerset.mp hs h)).2 (mem_union_right _ hx)
        · exact disjoint_left.mp (ok e he) h hx
      · intro s hs t ht eq
        apply Finset.ext; intro x; by_cases h : x∈yes e
        · have nh (A : Finset V) (hA : A∈free.powerset) : x∉A := fun hx => (mem_sdiff.mp (mem_powerset.mp hA hx)).2 (mem_union_left _ h)
          simp [nh _ hs,nh _ ht]
        · have heq := (Finset.ext_iff.mp eq) x; simpa [h] using heq
    have hn := card_sdiff_add_card_eq_card (subset_univ B)
    change free.card+B.card=_ at hn
    calc Z.card = 2^B.card*free.powerset.card := by simp only [Z,card_powerset,← pow_add,← hn,add_comm]
         _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 1≤2) (sz e he)) hsub
  obtain ⟨S,hS,hh⟩ := exists_max_image Z (fun S => (E.filter fun e => good e S).card) (by exact ⟨∅,mem_powerset.mpr (empty_subset _)⟩)
  refine ⟨S,?_⟩
  have hsum := sum_le_sum (s := E) (fun e he => hitem e he)
  have hswap : (∑ e ∈ E, (Z.filter (good e)).card) = ∑ Q ∈ Z, (E.filter fun e => good e Q).card := by
    simp_rw [card_filter]; rw [sum_comm]
  have hbound := sum_le_card_nsmul _ _ _ hh
  rw [sum_const,nsmul_eq_mul,← mul_sum,hswap] at hsum
  apply Nat.le_of_mul_le_mul_left (c := Z.card) _ (card_pos.mpr ⟨S,hS⟩)
  simpa [good,nsmul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hsum.trans (Nat.mul_le_mul_left _ hbound)

end
end PP.PL
