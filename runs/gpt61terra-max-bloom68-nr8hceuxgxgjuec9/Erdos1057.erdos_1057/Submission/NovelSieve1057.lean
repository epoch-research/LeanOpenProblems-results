import Mathlib

/-! Finite incidence inequalities underlying the short-interval argument.
No analytic number theory or statement from Submission.Spec is assumed. -/

open Finset
open scoped BigOperators

namespace NovelSieve1057

variable {α β : Type*}

open Classical in
/-- Real-valued incidence indicator. -/
noncomputable def edge (R : β → α → Prop) (t : β) (p : α) : ℝ :=
  if R t p then 1 else 0

lemma edge_nonneg (R : β → α → Prop) (t : β) (p : α) : 0 ≤ edge R t p := by
  classical
  unfold edge
  split_ifs <;> norm_num

/-- The exact finite incidence-to-second-moment step. -/
theorem incidence_second_moment (B : Finset α) (E : Finset β)
    (R : β → α → Prop) (L : ℝ) (hL : 0 ≤ L)
    (hdegree : ∀ p ∈ B, L ≤ ∑ t ∈ E, edge R t p) :
    (L * (B.card : ℝ)) ^ 2 ≤ (E.card : ℝ) *
      ∑ t ∈ E, (∑ p ∈ B, edge R t p) ^ 2 := by
  classical
  have hi : L * (B.card : ℝ) ≤ ∑ t ∈ E, ∑ p ∈ B, edge R t p := by
    calc
      L * (B.card : ℝ) = ∑ p ∈ B, L := by simp [mul_comm]
      _ ≤ ∑ p ∈ B, ∑ t ∈ E, edge R t p := Finset.sum_le_sum hdegree
      _ = ∑ t ∈ E, ∑ p ∈ B, edge R t p := Finset.sum_comm
  have h0 : 0 ≤ L * (B.card : ℝ) := mul_nonneg hL (Nat.cast_nonneg _)
  calc
    (L * (B.card : ℝ)) ^ 2 ≤ (∑ t ∈ E, ∑ p ∈ B, edge R t p) ^ 2 :=
      pow_le_pow_left₀ h0 hi 2
    _ ≤ (E.card : ℝ) * ∑ t ∈ E, (∑ p ∈ B, edge R t p) ^ 2 :=
      sq_sum_le_card_mul_sum_sq

/-- A bad point contaminates every center in the preceding half-window. -/
theorem window_degree (p L : ℕ) (E : Finset ℕ)
    (hp : 2 * L ≤ p)
    (hE : Finset.Ico (p - 2 * L) (p - L) ⊆ E) :
    (L : ℝ) ≤ ∑ t ∈ E, edge (fun t p ↦ t + L < p ∧ p ≤ t + 2 * L) t p := by
  classical
  let A := Finset.Ico (p - 2 * L) (p - L)
  let C := E.filter (fun t ↦ t + L < p ∧ p ≤ t + 2 * L)
  have hAC : A ⊆ C := by
    intro t ht
    have ht' := Finset.mem_Ico.mp ht
    have hmem : t ∈ E := hE ht
    simp only [C, Finset.mem_filter]
    constructor
    · exact hmem
    · omega
  have hA : A.card = L := by
    simp only [A, Nat.card_Ico]
    omega
  have hc : L ≤ C.card := by
    rw [← hA]
    exact Finset.card_le_card hAC
  have hc' : (L : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hc
  convert hc' using 1
  calc
    (∑ t ∈ E, edge (fun t p ↦ t + L < p ∧ p ≤ t + 2 * L) t p)
        = ∑ t ∈ E, (if t + L < p ∧ p ≤ t + 2 * L then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro t ht
          unfold edge
          split_ifs <;> rfl
    _ = (C.card : ℝ) := Finset.sum_boole (R := ℝ) (fun t ↦ t + L < p ∧ p ≤ t + 2 * L) E

/-- Fourth-moment refinement, obtained by applying Cauchy--Schwarz twice. -/
theorem incidence_fourth_moment (B : Finset α) (E : Finset β)
    (R : β → α → Prop) (L : ℝ) (hL : 0 ≤ L)
    (hdegree : ∀ p ∈ B, L ≤ ∑ t ∈ E, edge R t p) :
    (L * (B.card : ℝ)) ^ 4 ≤ (E.card : ℝ) ^ 3 *
      ∑ t ∈ E, (∑ p ∈ B, edge R t p) ^ 4 := by
  classical
  let D : β → ℝ := fun t ↦ ∑ p ∈ B, edge R t p
  have h2 : (L * (B.card : ℝ)) ^ 2 ≤
      (E.card : ℝ) * ∑ t ∈ E, (D t) ^ 2 :=
    incidence_second_moment B E R L hL hdegree
  have h4 := pow_le_pow_left₀ (sq_nonneg (L * (B.card : ℝ))) h2 2
  have hD : (∑ t ∈ E, (D t) ^ 2) ^ 2 ≤
      (E.card : ℝ) * ∑ t ∈ E, ((D t) ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  calc
    (L * (B.card : ℝ)) ^ 4 = ((L * (B.card : ℝ)) ^ 2) ^ 2 := by ring
    _ ≤ ((E.card : ℝ) * ∑ t ∈ E, (D t) ^ 2) ^ 2 := h4
    _ = (E.card : ℝ) ^ 2 * (∑ t ∈ E, (D t) ^ 2) ^ 2 := by ring
    _ ≤ (E.card : ℝ) ^ 2 *
        ((E.card : ℝ) * ∑ t ∈ E, ((D t) ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    _ = (E.card : ℝ) ^ 3 * ∑ t ∈ E, (D t) ^ 4 := by
      simp_rw [← pow_mul]
      ring

/-- The composite-successor selection removes every prime predecessor. -/
noncomputable def compositeSuccessors (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun n ↦ 1 < n + 1 ∧ ¬ Nat.Prime (n + 1))

theorem prime_predecessor_not_selected (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    p - 1 ∉ compositeSuccessors S := by
  classical
  intro h
  have hn : ¬ Nat.Prime (p - 1 + 1) := (Finset.mem_filter.mp h).2.2
  apply hn
  simpa only [Nat.sub_add_cancel hp.one_le] using hp

/-- Prime candidates in a finite point set whose predecessor at displacement
`h` lies in `S`. The condition `h < p` keeps the predecessor positive. -/
noncomputable def shiftCandidates (S P : Finset ℕ) (h : ℕ) : Finset ℕ :=
  P.filter (fun p ↦ p.Prime ∧ h < p ∧ p - h ∈ S)

/-- Those candidates lost when prime successors are deleted. -/
noncomputable def lostCandidates (S P : Finset ℕ) (h : ℕ) : Finset ℕ :=
  (shiftCandidates S P h).filter (fun p ↦ p - h ∉ compositeSuccessors S)

/-- Prime pairs with the gap `h - 1`, in the correct direction. -/
noncomputable def shiftedPrimePairs (P : Finset ℕ) (h : ℕ) : Finset ℕ :=
  P.filter (fun p ↦ p.Prime ∧ h < p ∧ (p - h + 1).Prime ∧ p - h + 1 < p)

/-- Each lost candidate has a prime successor at the smooth point. -/
theorem lost_candidate_has_prime_successor (S : Finset ℕ) {p h : ℕ}
    (hpos : h < p) (hS : p - h ∈ S) (hlost : p - h ∉ compositeSuccessors S) :
    (p - h + 1).Prime := by
  classical
  by_contra hq
  apply hlost
  apply Finset.mem_filter.mpr
  refine ⟨hS, ?_, hq⟩
  omega

/-- For displacement at least 2, losing a candidate injects it into a
finite set of pairs of distinct genuine primes. -/
theorem lost_candidates_subset_prime_pairs (S P : Finset ℕ) {h : ℕ} (hh : 2 ≤ h) :
    lostCandidates S P h ⊆ shiftedPrimePairs P h := by
  classical
  intro p hp
  have hpLost := Finset.mem_filter.mp hp
  have hpFull := Finset.mem_filter.mp hpLost.1
  rcases hpFull with ⟨hpP, hprime, hpos, hS⟩
  have hq := lost_candidate_has_prime_successor S hpos hS hpLost.2
  apply Finset.mem_filter.mpr
  refine ⟨hpP, hprime, hpos, hq, ?_⟩
  omega

/-- The corresponding exact finite cardinality inequality; the analytic
prime-pair sieve is not assumed or formalized here. -/
theorem lost_candidates_card_le_prime_pairs (S P : Finset ℕ) {h : ℕ} (hh : 2 ≤ h) :
    (lostCandidates S P h).card ≤ (shiftedPrimePairs P h).card :=
  Finset.card_le_card (lost_candidates_subset_prime_pairs S P hh)

/-- At displacement one, the composite-successor selection has no prime
candidate at all. -/
theorem selected_shift_one_empty (S P : Finset ℕ) :
    shiftCandidates (compositeSuccessors S) P 1 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  exact (prime_predecessor_not_selected S hp'.2.1) hp'.2.2.2

/-- At even displacement, deleting prime successors changes no prime
candidate when the primes are more than two beyond the displacement. -/
theorem lost_candidates_even_empty (S P : Finset ℕ) {h : ℕ}
    (heven : h % 2 = 0) (hfar : ∀ p ∈ P, h + 2 < p) :
    lostCandidates S P h = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hlost := Finset.mem_filter.mp hp
  have hfull := Finset.mem_filter.mp hlost.1
  rcases hfull with ⟨hpP, hprime, hpos, hS⟩
  have hq := lost_candidate_has_prime_successor S hpos hS hlost.2
  have hfar' := hfar p hpP
  have hmodp : p % 2 = 1 := (hprime.eq_two_or_odd).resolve_left (by omega)
  have hmodq : (p - h + 1) % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  omega

/-- The selected and deleted candidates form an exact disjoint partition. -/
theorem shift_candidates_partition (S P : Finset ℕ) (h : ℕ) :
    (shiftCandidates (compositeSuccessors S) P h).card + (lostCandidates S P h).card =
      (shiftCandidates S P h).card := by
  classical
  have hkeep : (shiftCandidates S P h).filter (fun p ↦ p - h ∈ compositeSuccessors S) =
      shiftCandidates (compositeSuccessors S) P h := by
    ext p
    simp only [shiftCandidates, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpP, hprime, hpos, hS⟩, hsel⟩
      exact ⟨hpP, hprime, hpos, hsel⟩
    · rintro ⟨hpP, hprime, hpos, hsel⟩
      have hS : p - h ∈ S := (Finset.mem_filter.mp hsel).1
      exact ⟨⟨hpP, hprime, hpos, hS⟩, hsel⟩
  have ht := Finset.card_filter_add_card_filter_not
    (s := shiftCandidates S P h) (fun p ↦ p - h ∈ compositeSuccessors S)
  simpa only [hkeep, lostCandidates] using ht

/-- The lost contribution is controlled by the prime-pair population. -/
theorem shift_count_le_selected_add_prime_pairs (S P : Finset ℕ) {h : ℕ} (hh : 2 ≤ h) :
    (shiftCandidates S P h).card ≤ (shiftCandidates (compositeSuccessors S) P h).card +
      (shiftedPrimePairs P h).card := by
  calc
    (shiftCandidates S P h).card =
        (shiftCandidates (compositeSuccessors S) P h).card + (lostCandidates S P h).card :=
      (shift_candidates_partition S P h).symm
    _ ≤ (shiftCandidates (compositeSuccessors S) P h).card +
        (shiftedPrimePairs P h).card :=
      Nat.add_le_add_left (lost_candidates_card_le_prime_pairs S P hh) _

/-- For even displacement the two counts agree exactly in the large-prime range. -/
theorem shift_count_even_eq (S P : Finset ℕ) {h : ℕ}
    (heven : h % 2 = 0) (hfar : ∀ p ∈ P, h + 2 < p) :
    (shiftCandidates (compositeSuccessors S) P h).card = (shiftCandidates S P h).card := by
  have hpart := shift_candidates_partition S P h
  rw [lost_candidates_even_empty S P heven hfar, Finset.card_empty, Nat.add_zero] at hpart
  exact hpart

/-- Concrete fourth-moment incidence bound for the preceding-window relation. -/
theorem bad_windows_fourth_moment (B E : Finset ℕ) (L : ℕ)
    (hbig : ∀ p ∈ B, 2 * L ≤ p)
    (hwin : ∀ p ∈ B, Finset.Ico (p - 2 * L) (p - L) ⊆ E) :
    ((L : ℝ) * (B.card : ℝ)) ^ 4 ≤ (E.card : ℝ) ^ 3 *
      ∑ t ∈ E, (∑ p ∈ B,
        edge (fun t p ↦ t + L < p ∧ p ≤ t + 2 * L) t p) ^ 4 := by
  classical
  apply incidence_fourth_moment B E
    (fun t p ↦ t + L < p ∧ p ≤ t + 2 * L) (L : ℝ) (Nat.cast_nonneg _)
  intro p hp
  exact window_degree p L E (hbig p hp) (hwin p hp)

/-- The bound actually used analytically: replace the bad points by any larger
point set, and the exceptional centers by any larger center set. -/
theorem bad_windows_fourth_moment_superset (B P E I : Finset ℕ) (L : ℕ)
    (hBP : B ⊆ P) (hEI : E ⊆ I)
    (hbig : ∀ p ∈ B, 2 * L ≤ p)
    (hwin : ∀ p ∈ B, Finset.Ico (p - 2 * L) (p - L) ⊆ E) :
    ((L : ℝ) * (B.card : ℝ)) ^ 4 ≤ (E.card : ℝ) ^ 3 *
      ∑ t ∈ I, (∑ p ∈ P,
        edge (fun t p ↦ t + L < p ∧ p ≤ t + 2 * L) t p) ^ 4 := by
  classical
  let R : ℕ → ℕ → Prop := fun t p ↦ t + L < p ∧ p ≤ t + 2 * L
  have hpoint (t : ℕ) : (∑ p ∈ B, edge R t p) ≤ ∑ p ∈ P, edge R t p :=
    Finset.sum_le_sum_of_subset_of_nonneg hBP (by
      intro p hp hn
      exact edge_nonneg R t p)
  have hpow (t : ℕ) : (∑ p ∈ B, edge R t p) ^ 4 ≤
      (∑ p ∈ P, edge R t p) ^ 4 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (by intro p hp; exact edge_nonneg R t p))
      (hpoint t) 4
  have hsum : (∑ t ∈ E, (∑ p ∈ B, edge R t p) ^ 4) ≤
      ∑ t ∈ I, (∑ p ∈ P, edge R t p) ^ 4 := by
    calc
      _ ≤ ∑ t ∈ E, (∑ p ∈ P, edge R t p) ^ 4 :=
        Finset.sum_le_sum (by intro t ht; exact hpow t)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hEI (by
        intro t ht hn
        positivity)
  exact (bad_windows_fourth_moment B E L hbig hwin).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

#print axioms incidence_second_moment
#print axioms window_degree
#print axioms incidence_fourth_moment
#print axioms prime_predecessor_not_selected
#print axioms bad_windows_fourth_moment
#print axioms bad_windows_fourth_moment_superset
#print axioms lost_candidate_has_prime_successor
#print axioms lost_candidates_card_le_prime_pairs
#print axioms selected_shift_one_empty
#print axioms lost_candidates_even_empty
#print axioms shift_candidates_partition
#print axioms shift_count_le_selected_add_prime_pairs
#print axioms shift_count_even_eq
end NovelSieve1057
