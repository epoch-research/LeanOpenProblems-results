import Submission.NonFano.LatinBase

/-! # Decoding products of normalized rows -/

noncomputable section

namespace NonFano.Latin

open Finset
open scoped Classical

private def flag (P : Prop) : ℕ := if P then 1 else 0

private lemma flag_ne_zero_iff {α : Type*} (a b : α) : flag (a ≠ b) = 0 ↔ a = b := by
  by_cases h : a = b <;> simp [flag, h]

/-- For a 0-1 count, it suffices to show that zero total error precludes the event. -/
private lemma flag_le {P : Prop} {n : ℕ} (h : n = 0 → ¬ P) : flag P ≤ n := by
  by_cases hp : P
  · simpa only [flag, if_pos hp] using Nat.one_le_iff_ne_zero.mpr (fun hn => h hn hp)
  · simp [flag, hp]

private lemma card_filter_flag {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ a ∈ s, flag (P a) := by
  rw [card_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [flag, h]

private lemma sum_outside {α : Type*} [Fintype α] (s : Finset α) :
    (∑ a, flag (a ∉ s)) = Fintype.card α - s.card := by
  calc
    _ = (univ.filter (fun a => a ∉ s)).card := (card_filter_flag ..).symm
    _ = sᶜ.card := by congr 1; ext a; simp
    _ = _ := card_compl _

private lemma ham_eq_sum {q : ℕ} (u v : Perm q) : ham u v = ∑ y, flag (u y ≠ v y) := by
  unfold ham hammingDist
  apply card_filter_flag

private lemma ham_eq_sum_test {q : ℕ} (u v p : Perm q) :
    ham u v = ∑ c, flag (u (p c) ≠ v (p c)) := by
  rw [Equiv.sum_comp p (fun y => flag (u y ≠ v y)), ham_eq_sum]

variable {q E : ℕ}

/-- At anchor `x`, decode the composite using the two padded columns. For fixed `b,x`,
this changes the label `a` by a genuine permutation, even at holes. -/
private def decoder (d : ApproxData q E) (b x : Fin q) : Perm q :=
  (d.p (d.g b x)).trans (d.p x).symm

private def swapError (d : ApproxData q E) (a b x : Fin q) : ℕ :=
  flag (d.g a (d.g b x) ≠ d.g b (d.g a x))

private def missing (d : ApproxData q E) (a x : Fin q) : ℕ := flag ((a, x) ∉ d.D)

private lemma swap_zero (d : ApproxData q E) (a b x : Fin q) :
    swapError d a b x = 0 ↔ d.g a (d.g b x) = d.g b (d.g a x) := flag_ne_zero_iff ..

private lemma missing_zero (d : ApproxData q E) (a x : Fin q) :
    missing d a x = 0 ↔ (a,x) ∈ d.D := by
  by_cases h : (a,x) ∈ d.D <;> simp [missing, flag, h]

private lemma sum_swap (d : ApproxData q E) (a b : Fin q) :
    (∑ x, swapError d a b x) = ham (d.g a * d.g b) (d.g b * d.g a) := by
  simp only [swapError, ham_eq_sum, Equiv.Perm.mul_apply]

private lemma sum_missing (d : ApproxData q E) : (∑ x, ∑ a, missing d a x) = holes d.D := by
  rw [sum_comm]
  have h := sum_outside d.D
  rw [Fintype.sum_prod_type] at h
  simpa only [missing, holes, Fintype.card_prod, Fintype.card_fin, pow_two] using h

/-- The table supplies the middle equality in the swap chain. Using `p x c` for the
common test point costs just *one* additional hole. -/
private lemma decoder_point (d : ApproxData q E) (b x a c : Fin q) :
    flag ((d.g a * d.g b) (d.p x c) ≠ d.g (decoder d b x a) (d.p x c)) ≤
      swapError d b c x + swapError d a c (d.g b x) + missing d a (d.g b x) +
      missing d (decoder d b x a) x + swapError d (decoder d b x a) c x + missing d c x := by
  apply flag_le
  simp only [Nat.add_eq_zero_iff, swap_zero, missing_zero, not_not]
  rintro ⟨⟨⟨⟨⟨hbc, hac⟩, ha⟩, hj⟩, hjc⟩, hc⟩
  have hanchor : d.g a (d.g b x) = d.g (decoder d b x a) x := by
    rw [← d.agree a _ ha, ← d.agree _ _ hj]
    simp [decoder]
  rw [d.agree c x hc, Equiv.Perm.mul_apply, hbc, hac, hanchor, ← hjc]

/-- Total commutation and hole counts in one column. -/
private def swapsAt (d : ApproxData q E) (x : Fin q) := ∑ a, ∑ c, swapError d a c x
private def holesAt (d : ApproxData q E) (x : Fin q) := ∑ a, missing d a x

private lemma sum_swapsAt (d : ApproxData q E) : (∑ x, swapsAt d x) ≤ 3 * E := by
  calc
    _ = ∑ a, ∑ x, ∑ c, swapError d a c x := sum_comm
    _ = ∑ a, ∑ c, ∑ x, swapError d a c x := sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by simpa only [sum_swap] using d.commBound

private lemma decoder_column (d : ApproxData q E) (b x : Fin q) :
    (∑ a, ham (d.g a * d.g b) (d.g (decoder d b x a))) ≤
      q * (∑ c, swapError d b c x) + swapsAt d (d.g b x) + q * holesAt d (d.g b x) +
      q * holesAt d x + swapsAt d x + q * holesAt d x := by
  calc
    _ = ∑ a, ∑ c, flag ((d.g a * d.g b) (d.p x c) ≠ d.g (decoder d b x a) (d.p x c)) :=
      sum_congr rfl fun _ _ => ham_eq_sum_test ..
    _ ≤ ∑ a, ∑ c, (swapError d b c x + swapError d a c (d.g b x) + missing d a (d.g b x) +
          missing d (decoder d b x a) x + swapError d (decoder d b x a) c x + missing d c x) :=
      sum_le_sum fun a _ => sum_le_sum fun c _ => decoder_point d b x a c
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
        ← mul_sum, Equiv.sum_comp (decoder d b x) (fun j => missing d j x),
        Equiv.sum_comp (decoder d b x) (fun j => ∑ c, swapError d j c x), swapsAt, holesAt]

/-- Integer form of the averaged decoder estimate. Each swap is counted `q` times,
and each possible hole is counted `q²` times. -/
private lemma decoder_total (d : ApproxData q E) :
    (∑ b, ∑ x, ∑ a, ham (d.g a * d.g b) (d.g (decoder d b x a))) ≤ 12 * E * q := by
  have hrow : (∑ b, ∑ x, ∑ c, swapError d b c x) = ∑ x, swapsAt d x := sum_comm
  have hmoveC (b : Fin q) : (∑ x, swapsAt d (d.g b x)) = ∑ x, swapsAt d x :=
    Equiv.sum_comp (d.g b) _
  have hmoveH (b : Fin q) : (∑ x, holesAt d (d.g b x)) = ∑ x, holesAt d x :=
    Equiv.sum_comp (d.g b) _
  have hH : (∑ x, holesAt d x) = holes d.D := sum_missing d
  have hC := Nat.mul_le_mul_left q (sum_swapsAt d)
  have hD := Nat.mul_le_mul_left q d.holeBound
  calc
    _ ≤ ∑ b, ∑ x, (q * (∑ c, swapError d b c x) + swapsAt d (d.g b x) +
          q * holesAt d (d.g b x) + q * holesAt d x + swapsAt d x + q * holesAt d x) :=
      sum_le_sum fun b _ => sum_le_sum fun x _ => decoder_column d b x
    _ = q * (∑ x, swapsAt d x) + q * (∑ x, swapsAt d x) + q * (q * holes d.D) +
        q * (q * holes d.D) + q * (∑ x, swapsAt d x) + q * (q * holes d.D) := by
      simp only [sum_add_distrib, ← mul_sum, hrow, hmoveC, hmoveH, sum_const, card_univ,
        Fintype.card_fin, Nat.nsmul_eq_mul, hH]
    _ ≤ _ := by nlinarith only [hC, hD]

private def noMatch (g : Fin q → Perm q) (B : Finset (Fin q)) (a b : Fin q) : Prop :=
  ¬ ∃ c ∈ B, 100 * ham (g a * g b) (g c) ≤ q

private lemma sum_noMatch (g : Fin q → Perm q) (B : Finset (Fin q)) :
    (∑ b, ∑ a, flag (noMatch g B a b)) = badPairs g B := by
  rw [badPairs, card_filter_flag, Fintype.sum_prod_type]
  exact sum_comm

/-- A bad pair either decodes outside `B` or incurs more than the cutoff in Hamming error. -/
private lemma noMatch_cost (g : Fin q → Perm q) (B : Finset (Fin q)) (a b j : Fin q) :
    q * flag (noMatch g B a b) ≤ 100 * ham (g a * g b) (g j) + q * flag (j ∉ B) := by
  by_cases h : noMatch g B a b
  · by_cases hj : j ∈ B
    · have hn : ¬ 100 * ham (g a * g b) (g j) ≤ q := fun ht => h ⟨j, hj, ht⟩
      simpa [flag, h, hj] using (le_of_lt (lt_of_not_ge hn))
    · simp [flag, h, hj]
  · simp [flag, h]

/-- Bound the number of pairs having no close product representative in `B`. -/
theorem badPairs_bound {q E : ℕ} (hq : 0 < q) (d : ApproxData q E) (B : Finset (Fin q)) :
    q * badPairs d.g B ≤ 1200 * E + (q - B.card) * q^2 := by
  have hout (b x : Fin q) : (∑ a, flag (decoder d b x a ∉ B)) = q - B.card := by
    rw [Equiv.sum_comp (decoder d b x) (fun j => flag (j ∉ B)), sum_outside, Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q * (q * badPairs d.g B) = ∑ b, ∑ _x : Fin q, ∑ a, q * flag (noMatch d.g B a b) := by
      simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, sum_noMatch]
    _ ≤ ∑ b, ∑ x, ∑ a, (100 * ham (d.g a * d.g b) (d.g (decoder d b x a)) +
          q * flag (decoder d b x a ∉ B)) :=
      sum_le_sum fun b _ => sum_le_sum fun x _ => sum_le_sum fun a _ => noMatch_cost ..
    _ = 100 * (∑ b, ∑ x, ∑ a, ham (d.g a * d.g b) (d.g (decoder d b x a))) +
          q * (q * (q * (q - B.card))) := by
      simp only [sum_add_distrib, ← mul_sum, hout, sum_const, card_univ, Fintype.card_fin,
        Nat.nsmul_eq_mul]
    _ ≤ 100 * (12 * E * q) + q * (q * (q * (q - B.card))) := by
      gcongr
      exact decoder_total d
    _ = _ := by ring

end NonFano.Latin
