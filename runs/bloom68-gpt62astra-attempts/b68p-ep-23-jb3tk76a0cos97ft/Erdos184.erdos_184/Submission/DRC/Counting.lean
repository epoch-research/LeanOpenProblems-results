import Mathlib

/-! Integer double counts for dependent random choice. The averaging space is the
whole finite set of functions, including functions with coincident coordinates. -/

noncomputable section
open Finset
namespace EG.DRC

variable {α β : Type*}

private def tuples (k : ℕ) (U : Finset β) : Finset (Fin k → β) :=
  Fintype.piFinset fun _ ↦ U

private lemma tuples_card (k : ℕ) (U : Finset β) : (tuples k U).card = U.card ^ k :=
  Fintype.card_piFinset_const U k

open scoped Classical in
/-- Count incidences `(f,x)` such that `x` accepts *every* coordinate of `f`. -/
private lemma tuple_incidence (k : ℕ) (U : Finset β) (T : Finset α) (R : α → β → Prop) :
    (∑ f ∈ tuples k U, (T.filter fun x ↦ ∀ i, R x (f i)).card) =
      ∑ x ∈ T, (U.filter (R x)).card ^ k := by
  classical
  calc
    _ = ∑ x ∈ T, ((tuples k U).filter fun f ↦ ∀ i, R x (f i)).card := by
      simp only [card_filter]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← tuples_card]
      congr 1
      ext f
      simp only [tuples, mem_filter, Fintype.mem_piFinset, forall_and]

open scoped Classical in
/-- Fixing a collision leaves only `k` free coordinates in a `(k+1)`-tuple. -/
private lemma collision_card (k : ℕ) {U : Finset β} (hU : U.Nonempty)
    {i j : Fin (k+1)} (hne : i ≠ j) :
    ((tuples (k+1) U).filter fun f ↦ f i = f j).card ≤ U.card ^ k := by
  classical
  obtain ⟨z,hz⟩ := hU
  calc
    _ ≤ ((tuples (k+1) U).filter fun f ↦ f i = z).card := by
      apply card_le_card_of_injOn (fun f : Fin (k+1) → β ↦ Function.update f i z)
      · intro f hf
        obtain ⟨hf, _⟩ := mem_filter.mp hf
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun l ↦ ?_), Function.update_self ..⟩
        by_cases h : l = i
        · simpa [h] using hz
        · simpa [Function.update_of_ne h] using Fintype.mem_piFinset.mp hf l
      · intro f hf g hg he
        have away (l) (hl : l ≠ i) : f l = g l := by
          simpa only [Function.update_of_ne hl] using congrFun he l
        funext l
        by_cases hl : l = i
        · subst l
          exact (mem_filter.mp hf).2.trans ((away j hne.symm).trans (mem_filter.mp hg).2.symm)
        · exact away l hl
    _ = _ := by simpa [tuples] using Fintype.card_filter_piFinset_const_eq_of_mem U i hz

open scoped Classical in
private lemma repeats_card (k : ℕ) {U : Finset β} (hU : U.Nonempty) :
    ((tuples (k+1) U).filter fun f ↦ ¬ Function.Injective f).card ≤
      ((k+1)*(k+1)) * U.card ^ k := by
  classical
  let I := (univ : Finset (Fin (k+1))).offDiag
  let F := tuples (k+1) U
  let E (p : Fin (k+1) × Fin (k+1)) := F.filter fun f ↦ f p.1 = f p.2
  have cover : (F.filter fun f ↦ ¬Function.Injective f) ⊆ I.biUnion E := by
    intro f hf
    obtain ⟨hf, hn⟩ := mem_filter.mp hf
    obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp hn
    exact mem_biUnion.mpr ⟨(i,j), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hn⟩,
      mem_filter.mpr ⟨hf, he⟩⟩
  calc
    _ ≤ (I.biUnion E).card := card_le_card cover
    _ ≤ ∑ p ∈ I, (E p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ I, U.card ^ k := sum_le_sum fun p hp ↦ collision_card k hU (mem_offDiag.mp hp).2.2
    _ ≤ _ := by
      simp [I, offDiag_card]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)

open scoped Classical in
/-- A division-free dense-bin Markov estimate: many rows have degree at
least `|U|/(2P)`. -/
lemma dense_rows (T : Finset α) {U : Finset β} (hU : U.Nonempty) (R : α → β → Prop) (P : ℕ)
    (hdense : T.card * U.card ≤ P * ∑ x ∈ T, (U.filter (R x)).card) :
    ∃ H ⊆ T, T.card ≤ (2*P)*H.card ∧ ∀ x ∈ H, U.card ≤ (2*P)*(U.filter (R x)).card := by
  classical
  let d (x : α) := (U.filter (R x)).card
  let H := T.filter fun x ↦ U.card ≤ (2*P)*d x
  refine ⟨H, filter_subset .., ?_, fun x hx ↦ (mem_filter.mp hx).2⟩
  have hterm (x) (_hx : x ∈ T) : (2*P)*d x ≤ U.card +
      (if U.card ≤ (2*P)*d x then (2*P)*U.card else 0) := by
    split_ifs with h
    · exact (Nat.mul_le_mul_left _ (card_filter_le U (R x))).trans (Nat.le_add_left ..)
    · omega
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib, ← sum_filter] at hsum
  simp only [sum_const, smul_eq_mul] at hsum
  change (2*P) * (∑ x ∈ T, d x) ≤ T.card * U.card + H.card * (2*P*U.card) at hsum
  change T.card * U.card ≤ P * ∑ x ∈ T, d x at hdense
  have h₂ := Nat.mul_le_mul_left 2 hdense
  rw [← mul_assoc 2 P] at h₂
  apply Nat.le_of_mul_le_mul_right (c := U.card) _ hU.card_pos
  rw [show 2*P*H.card*U.card = H.card*(2*P*U.card) by ac_rfl]
  omega

open scoped Classical in
/-- Finite score argument. `s` is the desired class size, `b` the bad-pair
threshold, and `n` the full debit paid by a noninjective tuple. -/
lemma extract_of_budgets (R : α → β → Prop) (T : Finset α) (U : Finset β) (H : Finset α)
    (k s b n d : ℕ) (hU : U.Nonempty) (hs : 0 < s) (hd : 0 < d) (hn : T.card ≤ n)
    (hH : H ⊆ T) (hdeg : ∀ x ∈ H, U.card ≤ d*(U.filter (R x)).card)
    (hmass : 3*s*d^(k+1) ≤ H.card) (hbad : n*n*b^(k+1) ≤ U.card^(k+1))
    (hrep : n*((k+1)*(k+1)) ≤ s*U.card) :
    ∃ C ⊆ T, s ≤ C.card ∧ ∃ W ⊆ U, W.card = k+1 ∧
      (∀ x ∈ C, ∀ z ∈ W, R x z) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → b ≤ (U.filter fun z ↦ R x z ∧ R y z).card := by
  classical
  let F := tuples (k+1) U
  let X (f : Fin (k+1) → β) := T.filter fun x ↦ ∀ i, R x (f i)
  let B := T.offDiag.filter fun p ↦ (U.filter fun z ↦ R p.1 z ∧ R p.2 z).card < b
  let Y (f : Fin (k+1) → β) := B.filter fun p ↦ ∀ i, R p.1 (f i) ∧ R p.2 (f i)
  let Z (f : Fin (k+1) → β) := if ¬ Function.Injective f then n else 0
  have hF : F.card = U.card^(k+1) := tuples_card ..
  have prod : 3*s*F.card ≤ ∑ f ∈ F, (X f).card := by
    apply Nat.le_of_mul_le_mul_left (c := d^(k+1)) _ (Nat.pow_pos hd)
    calc
      _ = (3*s*d^(k+1))*F.card := by ac_rfl
      _ ≤ H.card*F.card := Nat.mul_le_mul_right _ hmass
      _ = ∑ _x ∈ H, U.card^(k+1) := by simp [hF]
      _ ≤ ∑ x ∈ H, (d*(U.filter (R x)).card)^(k+1) := sum_le_sum fun x hx ↦
        Nat.pow_le_pow_left (hdeg x hx) _
      _ ≤ ∑ x ∈ T, (d*(U.filter (R x)).card)^(k+1) := sum_le_sum_of_subset hH
      _ = _ := by
        rw [show (∑ f ∈ F, (X f).card) = _ from tuple_incidence (k+1) U T R]
        simp only [mul_pow, mul_sum]
  have bad : (∑ f ∈ F, (Y f).card) ≤ F.card := by
    calc
      _ = ∑ p ∈ B, (U.filter fun z ↦ R p.1 z ∧ R p.2 z).card^(k+1) :=
        by
          convert! tuple_incidence (k+1) U B (fun p z ↦ R p.1 z ∧ R p.2 z) using 1 <;> congr!
      _ ≤ ∑ _p ∈ B, b^(k+1) := sum_le_sum fun p hp ↦
        Nat.pow_le_pow_left (Nat.le_of_lt (mem_filter.mp hp).2) _
      _ = B.card * b^(k+1) := by simp
      _ ≤ n*n*b^(k+1) := by
        apply Nat.mul_le_mul_right
        calc B.card ≤ T.offDiag.card := card_filter_le ..
             _ ≤ T.card*T.card := by rw [offDiag_card]; exact Nat.sub_le ..
             _ ≤ n*n := Nat.mul_le_mul hn hn
      _ ≤ _ := hbad.trans_eq hF.symm
  have rep : (∑ f ∈ F, Z f) ≤ s*F.card := by
    calc
      _ = n*(F.filter fun f ↦ ¬Function.Injective f).card := by
        dsimp only [Z]; rw [← sum_filter]; simp [mul_comm]
      _ ≤ n*(((k+1)*(k+1))*U.card^k) := Nat.mul_le_mul_left n (repeats_card k hU)
      _ = (n*((k+1)*(k+1)))*U.card^k := (mul_assoc ..).symm
      _ ≤ (s*U.card)*U.card^k := Nat.mul_le_mul_right _ hrep
      _ = _ := by rw [hF, pow_succ]; ac_rfl
  have hFpos : F.Nonempty := card_pos.mp (hF ▸ Nat.pow_pos hU.card_pos)
  have score : (∑ f ∈ F, (s + (Y f).card + Z f)) ≤ ∑ f ∈ F, (X f).card := by
    simp only [sum_add_distrib, sum_const, smul_eq_mul]
    have hb := bad.trans (Nat.le_mul_of_pos_left F.card hs)
    rw [mul_comm F.card s]
    rw [mul_assoc 3 s] at prod
    omega
  obtain ⟨f,hf,hscore⟩ := exists_le_of_sum_le hFpos score
  have hf_inj : Function.Injective f := by
    by_contra h
    have hXn := (card_filter_le T fun x ↦ ∀ i, R x (f i)).trans hn
    change (X f).card ≤ n at hXn
    simp only [Z, if_pos h] at hscore
    omega
  let C := X f \ (Y f).image Prod.fst
  have hCX : C ⊆ X f := sdiff_subset
  refine ⟨C, hCX.trans (filter_subset ..), ?_, univ.image f, ?_, ?_, ?_, ?_⟩
  · have hc : (X f).card ≤ C.card + ((Y f).image Prod.fst).card := card_le_card_sdiff_add_card
    have hi : ((Y f).image Prod.fst).card ≤ (Y f).card := card_image_le
    omega
  · exact image_subset_iff.mpr fun i _ ↦ Fintype.mem_piFinset.mp hf i
  · rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  · intro x hx z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (hCX hx)).2 i
  · intro x hx y hy hne
    by_contra! hsmall
    have hxy : (x,y) ∈ B := mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨(mem_filter.mp (hCX hx)).1, (mem_filter.mp (hCX hy)).1, hne⟩, hsmall⟩
    have hpair : (x,y) ∈ Y f := mem_filter.mpr ⟨hxy, fun i ↦
      ⟨(mem_filter.mp (hCX hx)).2 i, (mem_filter.mp (hCX hy)).2 i⟩⟩
    exact (mem_sdiff.mp hx).2 (mem_image_of_mem Prod.fst hpair)

end EG.DRC
