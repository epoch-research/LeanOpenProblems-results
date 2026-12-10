import Submission.Proof.Work.HamPencil

/-! Sign vectors and rainbow frames for the discrete ham-sandwich argument. -/

namespace HamCut
open Finset

variable {α γ : Type*}

noncomputable def bit (P : Prop) : ZMod 2 := by classical exact if P then 1 else 0

noncomputable def sg (x : ℝ) : ℤ := by classical exact if x < 0 then -1 else if 0 < x then 1 else 0

noncomputable def imb (S : Finset α) (s : α → ℤ) : ℤ := ∑ a ∈ S, s a

def Bl (A : γ → Finset α) (s : α → ℤ) : Prop := ∀ i, imb (A i) s = 0

def Opp (B : Finset α) (r : α) (s : α → ℤ) : Prop := imb B s * s r < 0

noncomputable def wallMask (A : γ → Finset α) (B : Finset α) (r : α) (s : α → ℤ) : ZMod 2 :=
  bit (Bl A s ∧ Opp B r s)

noncomputable def tilt (A : γ → Finset α) (i : γ) (B : Finset α) (r : α) (s : α → ℤ) : ZMod 2 :=
  bit ((∀ j, j ≠ i → imb (A j) s = 0) ∧ |imb (A i) s| = 1 ∧ Opp B r s)

noncomputable def jump (F : (α → ℤ) → ZMod 2) (s : α → ℤ) (z : α) : ZMod 2 := by
  classical exact F (Function.update s z (-1)) + F (Function.update s z 1)

abbrev ChoiceFrame (A : γ → Finset α) := (i : γ) → A i

noncomputable def labels [Fintype γ] {A : γ → Finset α} (p : ChoiceFrame A) : Finset α := by
  classical exact univ.image (fun i => (p i).val)

noncomputable def normal {m} (v : α → Coeff m) (S : Finset α) : Coeff m := by
  classical exact if hs : S.card ≤ m then Classical.choose (exists_frame_normal v S hs) else 0

noncomputable def nsign {m} (v : α → Coeff m) (S : Finset α) (x : α) : ℤ :=
  sg (dotH (v x) (normal v S))

lemma normal_spec {m} (v : α → Coeff m) {S : Finset α} (hc : S.card ≤ m) :
    normal v S ≠ 0 ∧ ∀ i ∈ S, dotH (v i) (normal v S) = 0 := by
  classical simpa only [normal, dif_pos hc] using (Classical.choose_spec (exists_frame_normal v S hc))

lemma nsign_zeros {m} [Fintype α] {v : α → Coeff m} (hv : GenPos v) {S : Finset α}
    (hs : S.card = m) (x : α) : nsign v S x = 0 ↔ x ∈ S := by
  obtain ⟨hh, ho⟩ := normal_spec v hs.le
  rw [← dotH_eq_zero_iff_mem_frame hv hs hh ho]
  simp only [nsign, sg]; split_ifs <;> simp_all <;> linarith

lemma sg_cases (x : ℝ) : sg x = -1 ∨ sg x = 0 ∨ sg x = 1 := by
  unfold sg; split_ifs <;> simp

lemma labels_mem [Fintype γ] {A : γ → Finset α} {p : ChoiceFrame A} (i : γ) :
    (p i).val ∈ labels p := by classical exact mem_image_of_mem _ (mem_univ i)

lemma labels_card [Fintype γ] {A : γ → Finset α} (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (p : ChoiceFrame A) : (labels p).card = Fintype.card γ := by
  classical
  have h : Function.Injective (fun i => (p i).val) := by
    intro i j hij
    by_contra hn
    exact disjoint_left.mp (hd hn) (p i).property (by rw [show (p i).val = (p j).val from hij]; exact (p j).property)
  simpa [labels] using card_image_of_injective univ h

lemma mem_labels_iff [Fintype γ] {A : γ → Finset α} (p : ChoiceFrame A) {x : α} :
    x ∈ labels p ↔ ∃ i, (p i).val = x := by classical simp [labels]

lemma selected_iff_mem_labels [Fintype γ] {A : γ → Finset α}
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (p : ChoiceFrame A)
    {i : γ} {x : α} (hxi : x ∈ A i) : x ∈ labels p ↔ (p i).val = x := by
  rw [mem_labels_iff]; constructor
  · rintro ⟨j,hj⟩
    by_cases hij : i = j
    · subst j; exact hj
    · exact False.elim (disjoint_left.mp (hd hij) hxi (hj ▸ (p j).property))
  · exact fun hi => ⟨_,hi⟩

end HamCut
