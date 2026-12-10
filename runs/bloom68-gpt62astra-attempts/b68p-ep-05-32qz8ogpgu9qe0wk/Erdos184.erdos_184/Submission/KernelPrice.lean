import Submission.Interfaces

/-! Geometric bookkeeping and deletion of cycles with too many edges of one colour.
The colour classes need not be disjoint. -/
namespace EG184.Kernel

open Finset
variable {ι : Type*} [LinearOrder ι]

/-- Integer reciprocal-price summation (including possibly empty intervals). -/
theorem sum_inverse (I : Finset ι) (q w : ι → ℕ) (B p : ℕ)
    (hsep : ∀ i j, i < j → 2 * q j ≤ q i)
    (hw : ∀ i ∈ I, w i * q i ≤ B) (hp : ∀ i ∈ I, p ≤ q i) :
    (∑ i ∈ I, w i) * p ≤ 2*B := by
  classical
  by_cases hn : I.Nonempty
  · let j := I.max' hn
    have hj := I.max'_mem hn
    have hs (i) (hi : i ∈ I.erase j) := (mem_erase.mp hi).2
    have hrest := sum_inverse (I.erase j) q w B (2*q j) hsep
      (fun i hi => hw i (hs i hi)) (fun i hi => hsep i j
        (lt_of_le_of_ne (I.le_max' i (hs i hi)) (mem_erase.mp hi).1))
    rw [← Nat.mul_left_comm] at hrest
    have hlast := hw j hj
    calc
      _ ≤ (∑ i ∈ I, w i) * q j := Nat.mul_le_mul_left _ (hp j hj)
      _ = w j * q j + (∑ i ∈ I.erase j, w i) * q j := by
        conv_lhs => rw [← add_sum_erase I w hj, add_mul]
      _ ≤ _ := by omega
  · simp [not_nonempty_iff_eq_empty.mp hn]
termination_by I.card
decreasing_by exact card_erase_lt_of_mem hj

/-- Ordinary (rather than reciprocal) price sum. -/
theorem sum_prices (I : Finset ι) (q : ι → ℕ) (b : ℕ)
    (hsep : ∀ i j, i < j → 2*q j ≤ q i) (hb : ∀ i ∈ I, q i ≤ b) :
    ∑ i ∈ I, q i ≤ 2*b := by
  classical
  by_cases hn : I.Nonempty
  · let j := I.min' hn
    have hj := I.min'_mem hn
    have hs (i) (hi : i ∈ I.erase j) := (mem_erase.mp hi).2
    have hrest := sum_prices (I.erase j) q (q j / 2) hsep (by
      intro i hi
      have := hsep j i (lt_of_le_of_ne (I.min'_le i (hs i hi)) (mem_erase.mp hi).1.symm)
      omega)
    change j ∈ I at hj
    rw [← add_sum_erase I q hj]; have := hb j hj; omega
  · simp [not_nonempty_iff_eq_empty.mp hn]
termination_by I.card
decreasing_by exact card_erase_lt_of_mem hj

/-- Repeatedly delete a cycle using more than `L` edges from `D`. -/
theorem clean_one (E D : ES) (L : ℕ) : ∃ R k, Strip E R k ∧
    k*L + (R ∩ D).card ≤ (E ∩ D).card ∧ ∀ C ⊆ R, Circ C → (C ∩ D).card ≤ L := by
  classical
  by_cases hall : ∀ C ⊆ E, Circ C → (C ∩ D).card ≤ L
  · exact ⟨E,0,Strip.refl E,by simp,hall⟩
  · push Not at hall
    obtain ⟨C,hC,hcirc,hl⟩ := hall
    have hs : Strip E (E \ C) 1 := ⟨sdiff_subset, by rw [Finset.sdiff_sdiff_eq_self hC]; exact Pay.circ hcirc⟩
    have hlt : (E \ C).card < E.card := by
      have := card_le_card (inter_subset_left (s₁ := C) (s₂ := D)); have := card_le_card hC; rw [card_sdiff_of_subset hC]; omega
    obtain ⟨R,k,hR,hk,ht⟩ := clean_one (E \ C) D L
    have hcut : (E \ C) ∩ D = (E ∩ D) \ (C ∩ D) := by ext; simp; tauto
    have hsub : C ∩ D ⊆ E ∩ D := inter_subset_inter_right hC
    rw [hcut, card_sdiff_of_subset hsub] at hk
    have := card_le_card hsub
    exact ⟨R,1+k,hs.trans hR,by rw [add_mul,one_mul]; omega,ht⟩
termination_by E.card

/-- Delete for all colours, preserving earlier barriers under edge deletions. -/
theorem clean_all {ι : Type*} [DecidableEq ι] (I : Finset ι) (E : ES) (D : ι → ES) (q : ι → ℕ)
    (B : ℕ) (hb : ∀ i ∈ I, (D i).card ≤ B*q i) (hq : ∀ i ∈ I, 0 < q i) :
    ∃ (R : ES) (w : ι → ℕ), Strip E R (∑ i ∈ I, w i) ∧ (∀ i ∈ I, w i * q i ≤ B) ∧
    ∀ i ∈ I, ∀ C ⊆ R, Circ C → (C ∩ D i).card ≤ (q i)^2 := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨E,fun _ => 0,by simpa using Strip.refl E,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨F,w,hF,hw,hclean⟩ := ih (fun j hj => hb j (mem_insert_of_mem hj)) (fun j hj => hq j (mem_insert_of_mem hj))
    obtain ⟨R,k,hR,hk,hc⟩ := clean_one F (D i) ((q i)^2)
    have hkb : k*q i ≤ B := by
      have hh : k*q i*q i ≤ B*q i := calc
        _ = k*(q i)^2 := by ring
        _ ≤ (F ∩ D i).card := by omega
        _ ≤ _ := (card_le_card inter_subset_right).trans (hb _ (mem_insert_self ..))
      exact Nat.le_of_mul_le_mul_right hh (hq _ (mem_insert_self ..))
    let w' := Function.update w i k
    have hsum : (∑ j ∈ insert i I, w' j) = (∑ j ∈ I, w j) + k := by
      rw [sum_insert hi, add_comm]; congr 1
      · exact sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
      · exact Function.update_self ..
    refine ⟨R,w',hsum ▸ hF.trans hR,?_,?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl | hj
      · simpa [w'] using hkb
      · simpa [w',ne_of_mem_of_not_mem hj hi] using hw j hj
    · intro j hj C hC hp; rcases mem_insert.mp hj with rfl | hj
      · exact hc C hC hp
      · exact hclean j hj C (hC.trans hR.1) hp

end EG184.Kernel
