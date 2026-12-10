import Submission.KG3HoleFlags
import Submission.KG3HoleMoments

/-! # Relabeling a hole in a left-shifted family

Sending the hole `i` to `j` by the transposition `(i j)` changes each row
by a left shift or not at all. It preserves the total number of flags and
cannot increase the number on which all three rows are missing.
-/
namespace K3Flags
open Finset
noncomputable section
namespace Hole
variable {n r : ℕ}

/-- Relabel the vertices of a uniform-slice element. -/
def relabel (e : Equiv.Perm (Fin n)) : Equiv.Perm (Slice n r) where
  toFun A := ⟨A.val.map e.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _, by simp⟩⟩
  invFun A := ⟨A.val.map e.symm.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _, by simp⟩⟩
  left_inv A := by apply Subtype.ext; simp [map_map]
  right_inv A := by apply Subtype.ext; simp [map_map]

@[simp] lemma relabel_val (e : Equiv.Perm (Fin n)) (A : Slice n r) :
    (relabel e A).val = A.val.map e.toEmbedding := rfl

/-- On a row avoiding `i`, the transposition cannot destroy membership. -/
lemma selected_relabel {F : Finset (Finset (Fin n))} (hs : Left F) {i j : Fin n} (hij : i ≤ j)
    {A : Slice n r} (hi : i ∉ A.val) (hA : A.val ∈ F) : (relabel (Equiv.swap i j) A).val ∈ F := by
  by_cases hj : j ∈ A.val
  · have hne : i ≠ j := fun e ↦ hi (e ▸ hj)
    have he : (relabel (Equiv.swap i j) A).val = insert i (A.val.erase j) := by
      ext k
      by_cases hki : k = i
      · subst k; simp [mem_map_equiv, hj]
      by_cases hkj : k = j
      · subst k; simp [mem_map_equiv, hi, hne.symm]
      simp [mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
    rw [he]
    exact hs _ hA _ hj _ (lt_of_le_of_ne hij hne) hi
  · have he : (relabel (Equiv.swap i j) A).val = A.val := by
      ext k
      by_cases hki : k = i
      · subst k; simp [mem_map_equiv, hi, hj]
      by_cases hkj : k = j
      · subst k; simp [mem_map_equiv, hi, hj]
      simp [mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hki hkj]
    rwa [he]

lemma rows_off_mono {F : Finset (Finset (Fin n))} (hs : Left F) {i j : Fin n} (hij : i ≤ j) :
    rows {i}ᶜ (ind (r := r) F) ≤ rows {j}ᶜ (ind (r := r) F) := by
  let e := relabel (r := r) (Equiv.swap i j)
  unfold rows
  calc
    _ ≤ ∑ A, (if (e A).val ⊆ {j}ᶜ then ind F (e A) else 0) := by
      refine sum_le_sum fun A _ ↦ ?_
      have hj : j ∈ (e A).val ↔ i ∈ A.val := by simp [e, mem_map_equiv]
      simp only [subset_compl_singleton, hj]
      by_cases hi : i ∈ A.val
      · simp [hi]
      by_cases ha : A.val ∈ F
      · simp [hi, ind, ha, show (e A).val ∈ F from selected_relabel hs hij hi ha]
      · simp [hi, ind, ha]; split <;> norm_num
    _ = _ := Equiv.sum_comp e (fun A ↦ if A.val ⊆ {j}ᶜ then ind F A else 0)

private lemma sum_relabel₃ (e : Equiv.Perm (Slice n r)) (f : Slice n r → Slice n r → Slice n r → ℝ) :
    (∑ A, ∑ B, ∑ C, f (e A) (e B) (e C)) = ∑ A, ∑ B, ∑ C, f A B C := calc
  _ = ∑ A, ∑ B, ∑ C, f (e A) (e B) C :=
    sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ Equiv.sum_comp e (f (e A) (e B))
  _ = ∑ A, ∑ B, ∑ C, f (e A) B C := sum_congr rfl fun A _ ↦ Equiv.sum_comp e (fun B ↦ ∑ C, f (e A) B C)
  _ = _ := Equiv.sum_comp e (fun A ↦ ∑ B, ∑ C, f A B C)

/-- Reindex all three sums simultaneously, changing the point left out. -/
lemma flags_relabel (i j : Fin n) (f : Slice n r → Slice n r → Slice n r → ℝ) :
    flags {j}ᶜ f = flags {i}ᶜ (fun A B C ↦
      f (relabel (Equiv.swap i j) A) (relabel (Equiv.swap i j) B) (relabel (Equiv.swap i j) C)) := by
  let e := relabel (r := r) (Equiv.swap i j)
  have hw (A B C : Slice n r) : weight {j}ᶜ (e A) (e B) (e C) = weight {i}ᶜ A B C := by
    have hv : Valid {j}ᶜ (e A) (e B) (e C) ↔ Valid {i}ᶜ A B C := by
      simp [Valid, e, mem_map_equiv, disjoint_map]
    by_cases h : Valid {i}ᶜ A B C
    · simp [weight, h, hv.mpr h]
    · simp [weight, h, mt hv.mp h]
  unfold flags
  rw [← sum_relabel₃ e (fun A B C ↦ weight {j}ᶜ A B C * f A B C)]
  simp only [hw, e]

lemma missing_off_antitone {F : Finset (Finset (Fin n))} (hs : Left F) {i j : Fin n} (hij : i ≤ j) :
    flags {j}ᶜ (missing (r := r) F) ≤ flags {i}ᶜ (missing (r := r) F) := by
  rw [flags_relabel i j]
  unfold flags
  refine sum_le_sum fun A _ ↦ sum_le_sum fun B _ ↦ sum_le_sum fun C _ ↦ ?_
  by_cases hv : Valid {i}ᶜ A B C
  · rw [weight, if_pos hv, one_mul, one_mul]
    have h (D : Slice n r) (hd : D.val ⊆ {i}ᶜ) : (relabel (Equiv.swap i j) D).val ∉ F → D.val ∉ F :=
      fun hnot hD ↦ hnot (selected_relabel hs hij (subset_compl_singleton.mp hd) hD)
    let e := relabel (r := r) (Equiv.swap i j)
    change missing F (e A) (e B) (e C) ≤ missing F A B C
    by_cases h₁ : (e A).val ∉ F ∧ (e B).val ∉ F ∧ (e C).val ∉ F
    · have h₂ : A.val ∉ F ∧ B.val ∉ F ∧ C.val ∉ F := And.intro (h A hv.1 h₁.1) ⟨h B hv.2.1 h₁.2.1, h C hv.2.2.1 h₁.2.2⟩
      simp only [missing, if_pos h₁, if_pos h₂, le_refl]
    · simp only [missing, if_neg h₁]; split <;> norm_num
  · simp [weight, hv]

end Hole

/-- Left-shifting orders the one-point slice coefficients. -/
theorem coef_ind_antitone {r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin (3*r+1)))} (h : Left F) :
    Antitone (coef (ind (r := r) F)) := by
  intro i j hij
  have hs := Hole.rows_off_mono (r := r) h hij
  rw [Hole.rows_off, Hole.rows_off] at hs
  apply sub_nonneg.mp
  rw [Hole.coef_diff]
  exact div_nonneg (by linarith only [hs]) (Hole.normalizer_pos hr (by omega)).le

end
end K3Flags
