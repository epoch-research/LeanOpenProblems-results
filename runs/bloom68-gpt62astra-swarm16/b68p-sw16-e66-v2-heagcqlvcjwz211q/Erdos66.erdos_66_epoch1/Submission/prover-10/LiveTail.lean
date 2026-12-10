import Submission.StreamFarRows

/-! # Far-row coverage does not require empty diagonal rows to be kept in the net -/
namespace Erdos66.Stream.Configuration
open Finset
variable (C : Configuration) (j : ℕ → ℕ) (n : ℕ)

theorem rows_eq_of_agree_on_nonempty {P Q : ℕ×ℕ → Prop}
    (h : ∀ i l, (C.rawPairs i l n).Nonempty → (P (i,l) ↔ Q (i,l))) :
    C.rows j n P = C.rows j n Q := by
  ext z
  simp only [C.mem_rows]
  constructor
  · rintro ⟨hs,ha,hb,hp⟩
    exact ⟨hs,ha,hb,(h _ _ ⟨z,mem_rawPairs.mpr ⟨hs,ha,hb⟩⟩).mp hp⟩
  · rintro ⟨hs,ha,hb,hq⟩
    exact ⟨hs,ha,hb,(h _ _ ⟨z,mem_rawPairs.mpr ⟨hs,ha,hb⟩⟩).mpr hq⟩

/-- It is enough that every *nonempty* diagonal row above the cutoff is kept;
this permits the finite near list plus its transpose as the exact retained family. -/
theorem farHits_le_of_live (R : ℕ×ℕ → Prop) (hj : C.ValidIndex j)
    (hR : ∀ i l, R (i,l) ↔ R (l,i)) {cut : ℕ}
    (href : ∀ i ≥ cut, (C.rawPairs i i n).Nonempty → R (i,i))
    (A : Finset Key) (hcut : ∀ a ∈ A, cut ≤ a.stage) (T : Finset (ℕ×ℕ))
    (hcover : ∀ i l, cut ≤ i → i < l → ¬ R (i,l) → (C.rawPairs i l n).Nonempty → (i,l) ∈ T) :
    C.farHits j R n A ≤ 2 * ∑ u ∈ T, ((C.activeRawRow u.1 u.2 n A).card : ℝ) := by
  let P (u : ℕ×ℕ) := R u ∨ u.1=u.2 ∧ cut ≤ u.1
  have heq : C.rows j n (fun u ↦ ¬R u) = C.rows j n (fun u ↦ ¬P u) :=
    C.rows_eq_of_agree_on_nonempty j n <| by
      intro a b h
      apply not_congr
      refine ⟨Or.inl,?_⟩
      rintro (hh|⟨hab,hc⟩)
      · exact hh
      · change a=b at hab
        subst b
        exact href _ hc h
  have hsym (i l : ℕ) : P (i,l) ↔ P (l,i) := by
    by_cases h : i=l
    · subst l; rfl
    · simpa [P,h,Ne.symm h] using hR i l
  have h' := C.farHits_le_two_sum_activeRawRow j P n hj hsym
    (fun i hi ↦ Or.inr ⟨rfl,hi⟩) A hcut T (fun i l hc hil hp ↦ hcover i l hc hil (hp ∘ Or.inl))
  simpa only [farHits, ←heq] using h'

end Erdos66.Stream.Configuration
