import Submission.Slots

/-! # Counting and separating the demands for closure of single and paired paths -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos184.SlotRouting
open Gluing

variable {V S P : Type*} {G : SimpleGraph V}

private def polarity : S ⊕ (P × Bool) → Bool
  | .inl _ => false
  | .inr (_, b) => b

private lemma eq_of_group_of_polarity {x y : S ⊕ (P × Bool)} (hg : group x = group y)
    (hb : polarity x = polarity y) : x = y := by
  rcases x with i|⟨j,b⟩ <;> rcases y with i'|⟨j',b'⟩ <;> simp_all [group, polarity]

lemma group_card [Fintype S] [Fintype P] (x : S ⊕ (P × Bool)) :
    (univ.filter (fun y : S ⊕ (P × Bool) ↦ group y = group x)).card ≤ 2 := by
  classical
  change _ ≤ (univ : Finset Bool).card
  apply card_le_card_of_injOn polarity (fun _ _ ↦ mem_univ _)
  intro u hu v hv h
  exact eq_of_group_of_polarity ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) h

lemma card_slots [Fintype S] [Fintype P] :
    Fintype.card (S ⊕ (P × Bool)) = Fintype.card S + 2 * Fintype.card P := by
  simp [mul_comm]

private lemma ne_end (p : PackedPath G) : p.src ≠ p.dst := by
  intro h
  have h₁ : 0 = p.walk.length :=
    (p.isPath.getVert_eq_end_iff (Nat.zero_le _)).mp (by simpa using h)
  exact (ne_of_gt p.pos) h₁.symm

private lemma apart_ends (p q : PackedPath G)
    (hd : Disjoint p.walk.support.toFinset q.walk.support.toFinset) :
    Disjoint ({p.dst, q.dst} : Finset V) {q.src, p.src} := by
  have hsep {v w} (hv : v ∈ p.walk.support) (hw : w ∈ q.walk.support) : v ≠ w := by
    rintro rfl
    exact (Finset.disjoint_left.mp hd) (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw)
  have h₁ := hsep p.walk.end_mem_support q.walk.start_mem_support
  have h₂ := (hsep p.walk.start_mem_support q.walk.end_mem_support).symm
  simp [Finset.disjoint_left, h₁, h₂, (ne_end p).symm, (ne_end q).symm]

variable (one : S → PackedPath G) (left right : P → PackedPath G)

lemma same_group_separate (hap : ∀ j, Disjoint (left j).walk.support.toFinset
      (right j).walk.support.toFinset) {i j : S ⊕ (P × Bool)} (hne : i ≠ j)
      (hg : group i = group j) :
    Disjoint ({source one left right i, target one left right i} : Finset V)
      {source one left right j, target one left right j} := by
  rcases i with e|⟨e,b⟩ <;> rcases j with f|⟨f,c⟩ <;> simp only [group, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at hg
  · exact False.elim (hne (congrArg Sum.inl hg))
  · subst f
    cases b <;> cases c
    · exact False.elim (hne rfl)
    · exact (apart_ends _ _ (hap e)).symm
    · exact apart_ends _ _ (hap e)
    · exact False.elim (hne rfl)

lemma endpoints_inside {A : Finset V}
    (h : ∀ i, ∀ v ∈ (base one left right i).walk.support, v ∈ A)
    (i : S ⊕ (P × Bool)) : source one left right i ∈ A ∧ target one left right i ∈ A := by
  rcases i with e | ⟨j,b⟩
  · exact ⟨h (.inl e) _ (one e).walk.end_mem_support,
      h (.inl e) _ (one e).walk.start_mem_support⟩
  · cases b
    · exact ⟨h (.inr (j,false)) _ (right j).walk.start_mem_support,
        h (.inr (j,true)) _ (left j).walk.start_mem_support⟩
    · exact ⟨h (.inr (j,true)) _ (left j).walk.end_mem_support,
        h (.inr (j,false)) _ (right j).walk.end_mem_support⟩

lemma endpoint_load [Fintype S] [Fintype P] {m d : ℕ}
    (h₁ : ∀ v, (univ.filter (fun i ↦ (one i).src = v ∨ (one i).dst = v)).card ≤ m)
    (h₂ : ∀ v, (univ.filter (fun z : P × Bool ↦
      v ∈ (base one left right (.inr z)).walk.support)).card ≤ d) (v : V) :
    (univ.filter (fun i ↦ source one left right i = v ∨ target one left right i = v)).card ≤
      m + 2 * d := by
  classical
  let s₁ := univ.filter (fun i ↦ (one i).src = v ∨ (one i).dst = v)
  let s₂ := univ.filter (fun z : P × Bool ↦ v ∈ (base one left right (.inr z)).walk.support)
  let flip (z : P × Bool) := (z.1, !z.2)
  have hs (z : P × Bool) (hz : v ∈ (base one left right (.inr z)).walk.support) : z ∈ s₂ :=
    mem_filter.mpr ⟨mem_univ _, hz⟩
  have good : univ.filter (fun i ↦ source one left right i = v ∨ target one left right i = v) ⊆
      s₁.disjSum (s₂ ∪ s₂.image flip) := by
    rintro (i | ⟨j,b⟩) hz
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.symm⟩)
    · apply inr_mem_disjSum.mpr
      obtain h|h := (mem_filter.mp hz).2
      · apply mem_union_left _
        apply hs
        rw [← h]
        cases b
        · exact (right j).walk.start_mem_support
        · exact (left j).walk.end_mem_support
      · apply mem_union_right _
        apply mem_image.mpr
        refine ⟨(j,!b), hs _ ?_, by simp [flip]⟩
        rw [← h]
        cases b
        · exact (left j).walk.start_mem_support
        · exact (right j).walk.end_mem_support
  have h₃ : (s₂.image flip).card ≤ s₂.card := card_image_le
  have h₄ := card_union_le s₂ (s₂.image flip)
  have h₅ := h₁ v; have h₆ := h₂ v
  change s₁.card ≤ m at h₅
  change s₂.card ≤ d at h₆
  calc _ ≤ (s₁.disjSum (s₂ ∪ s₂.image flip)).card := card_le_card good
       _ = s₁.card + (s₂ ∪ s₂.image flip).card := card_disjSum ..
       _ ≤ _ := by omega

end Erdos184.SlotRouting