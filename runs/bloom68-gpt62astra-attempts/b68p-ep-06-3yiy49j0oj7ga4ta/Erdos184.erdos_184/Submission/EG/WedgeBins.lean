import Submission.EG.DenseDefs

/-! A width-limited greedy colouring. A bin is unavailable if it contains a
conflicting item, or if it is already full. We count those obstructions
separately, without requiring anything about the order of the items. -/
namespace EG.Wedge

variable {α : Type*} {k : ℕ}

def fiber (T : Finset α) (c : α → Fin k) (j : Fin k) : Finset α :=
  T.filter fun a => c a = j

def conflicts (T : Finset α) (v : α → Finset ℕ) (a : α) : Finset α :=
  T.filter fun b => ¬Disjoint (v a) (v b)

structure Schedule (T : Finset α) (v : α → Finset ℕ) (c : α → Fin k) (w : ℕ) : Prop where
  sep : ∀ j, ((fiber T c j : Finset α) : Set α).PairwiseDisjoint v
  width : ∀ j, (fiber T c j).card ≤ w

/-- At most `3*d` bins are ruled out by conflicts. At most `d` more can be
full because the entire input fits into `d*w` slots. -/
theorem exists_schedule (P : Finset α) (v : α → Finset ℕ) {d w : ℕ} (hw : 0 < w)
    (hsize : P.card ≤ d*w) (hconf : ∀ a ∈ P, (conflicts P v a).card ≤ 3*d) :
    ∃ c : α → Fin (4*d+1), Schedule P v c w := by
  classical
  suffices go : ∀ T : Finset α, T ⊆ P → ∃ c : α → Fin (4*d+1), Schedule T v c w from
    go P (Finset.Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, ⟨by simp [fiber], by simp [fiber]⟩⟩
  | insert a T ha ih =>
    intro hsub
    obtain ⟨haP,hT⟩ := Finset.insert_subset_iff.mp hsub
    obtain ⟨c,hc⟩ := ih hT
    let blocked := (conflicts P v a).image c
    let full := Finset.univ.filter fun j => w ≤ (fiber T c j).card
    have hblocked : blocked.card ≤ 3*d := Finset.card_image_le.trans (hconf a haP)
    have hfull : full.card ≤ d := by
      apply Nat.le_of_mul_le_mul_right _ hw
      calc
        full.card*w = ∑ _ ∈ full, w := by simp
        _ ≤ ∑ j ∈ full, (fiber T c j).card := Finset.sum_le_sum fun _ hj => (Finset.mem_filter.mp hj).2
        _ ≤ T.card := by unfold fiber; rw [Finset.sum_card_fiberwise_eq_card_filter]; exact Finset.card_filter_le ..
        _ ≤ _ := (Finset.card_le_card hT).trans hsize
    have hlt : (blocked ∪ full).card < (Finset.univ : Finset (Fin (4*d+1))).card := by
      simp only [Finset.card_univ,Fintype.card_fin]
      have := Finset.card_union_le blocked full; omega
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have free (q) (hq : q ∈ fiber T c j) : Disjoint (v a) (v q) := by
      obtain ⟨hqT,hqj⟩ := Finset.mem_filter.mp hq
      by_contra hn
      have hqC : q ∈ conflicts P v a := Finset.mem_filter.mpr ⟨hT hqT,hn⟩
      exact hj (Finset.mem_union_left _ (hqj ▸ Finset.mem_image_of_mem c hqC))
    have room : (fiber T c j).card < w := by
      by_contra! hf; exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩))
    let c' := Function.update c a j
    have unchanged (l) : fiber T c' l = fiber T c l := by
      apply Finset.filter_congr; intro q hq
      rw [show c' q = c q from Function.update_of_ne (fun e : q = a => ha (e ▸ hq)) j c]
    have selected (l) : fiber (insert a T) c' l =
        if j = l then insert a (fiber T c l) else fiber T c l := by
      change (insert a T).filter (fun q => c' q = l) = _
      rw [Finset.filter_insert, show c' a = j from Function.update_self ..]
      change (if j = l then insert a (fiber T c' l) else fiber T c' l) = _
      rw [unchanged]
    refine ⟨c',⟨fun l => ?_,fun l => ?_⟩⟩
    · rw [selected]; split_ifs with he
      · subst l; rw [Finset.coe_insert]; exact (hc.sep j).insert (fun q hq _ => free q hq)
      · exact hc.sep l
    · rw [selected]; split_ifs with he
      · subst l; exact (Finset.card_insert_le ..).trans room
      · exact hc.width l

end EG.Wedge
