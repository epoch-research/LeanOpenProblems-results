import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow

/-!
## Sampling with hits and exclusions

Count colorings of `U` by `range q`, selecting precisely the points of color zero.
All probability bounds are stated as inequalities of counts with denominators cleared.
-/

namespace EG
open Finset

namespace Sampling

variable {V : Type*} [DecidableEq V] {U T : Finset V} {q : ℕ}

private def colorings (U : Finset V) (q : ℕ) : Finset (∀ x ∈ U, ℕ) :=
  U.pi fun _ => range q

private lemma card_colorings (U : Finset V) (q : ℕ) :
    (colorings U q).card = q ^ U.card := by simp [colorings]

private def pick (U : Finset V) (c : ∀ x ∈ U, ℕ) : Finset V :=
  U.filter fun x => (if h : x ∈ U then c x h else 1) = 0

private lemma pick_subset (U : Finset V) (c : ∀ x ∈ U, ℕ) : pick U c ⊆ U :=
  filter_subset ..

private lemma mem_pick {c : ∀ x ∈ U, ℕ} {x : V} (hx : x ∈ U) :
    x ∈ pick U c ↔ c x hx = 0 := by simp [pick, hx]

/-- Restricting the colors on `T` to lie in `D` costs a factor of at least `a`. -/
private lemma count_restricted {D : Finset ℕ} {a : ℕ} (hT : T ⊆ U)
    (hD : a * D.card ^ T.card ≤ q ^ T.card) {F : Finset (∀ x ∈ U, ℕ)}
    (hF : F ⊆ colorings U q) (h : ∀ c ∈ F, ∀ x, ∀ hx : x ∈ U, x ∈ T → c x hx ∈ D) :
    a * F.card ≤ (colorings U q).card := by
  have sub : F ⊆ U.pi (fun x => if x ∈ T then D else range q) := by
    intro c hc
    refine mem_pi.mpr fun x hx => ?_
    split
    · exact h c hc x hx ‹x ∈ T›
    · exact mem_pi.mp (hF hc) x hx
  calc
    _ ≤ a * (U.pi fun x => if x ∈ T then D else range q).card :=
      Nat.mul_le_mul_left _ (card_le_card sub)
    _ = a * D.card ^ T.card * q ^ (U \ T).card := by
      rw [card_pi]
      simp only [apply_ite card, card_range]
      rw [prod_ite, filter_mem_eq_of_subset hT, filter_notMem_eq_sdiff,
        prod_const, prod_const, Nat.mul_assoc]
    _ ≤ q ^ T.card * q ^ (U \ T).card := Nat.mul_le_mul_right _ hD
    _ = _ := by
      rw [Nat.mul_comm, ← Nat.pow_add, card_sdiff_add_card_eq_card hT, card_colorings]

/-- A set of at least `r` points is fully selected with probability at most `q⁻ʳ`.
This also covers sets not contained in `U`. -/
private lemma count_contains (U : Finset V) (hq : 0 < q) {r : ℕ} (hr : r ≤ T.card) :
    q ^ r * ((colorings U q).filter fun c => T ⊆ pick U c).card ≤ (colorings U q).card := by
  by_cases hT : T ⊆ U
  · refine count_restricted (D := {0}) hT ?_ (filter_subset ..) ?_
    · simpa using Nat.pow_le_pow_right hq hr
    · intro c hc x hx hxt
      exact mem_singleton.mpr ((mem_pick hx).mp ((mem_filter.mp hc).2 hxt))
  · rw [card_filter_eq_zero_iff.mpr ?_, Nat.mul_zero]
    · exact Nat.zero_le _
    · intro c _ hc
      exact hT (hc.trans (pick_subset ..))

private lemma block_bound (hq : 0 < q) : 2 ^ q * (q - 1) ^ (q ^ 2) ≤ q ^ (q ^ 2) := by
  rw [Nat.pow_two, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  have h := pow_add_mul_le_add_pow (a := q - 1) (b := 1) (Nat.zero_le _) (Nat.zero_le _) q
  rw [Nat.cast_id, Nat.mul_one, Nat.sub_add_cancel hq] at h
  rw [Nat.two_mul]
  refine le_trans (Nat.add_le_add le_rfl ?_) h
  exact (mul_pow_sub_one hq.ne' _).symm.le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private def few (U T : Finset V) (q k : ℕ) : Finset (∀ x ∈ U, ℕ) :=
  (colorings U q).filter fun c => (T ∩ pick U c).card < k

private lemma count_miss (hq : 0 < q) (hT : T ⊆ U) (hs : T.card = q ^ 2) :
    2 ^ q * (few U T q 1).card ≤ (colorings U q).card := by
  refine count_restricted (D := (range q).erase 0) hT ?_ (filter_subset ..) ?_
  · rw [hs, card_erase_of_mem (mem_range.mpr hq), card_range]
    exact block_bound hq
  · intro c hc x hx hxt
    obtain ⟨hc, hm⟩ := mem_filter.mp hc
    refine mem_erase.mpr ⟨fun he => ?_, mem_pi.mp hc x hx⟩
    exact Nat.not_lt.mpr (card_pos.mpr ⟨x, mem_inter.mpr ⟨hxt, (mem_pick hx).mpr he⟩⟩) hm

/-- Peel off one block of `q²` points. Unless it is missed, it contributes at
least one point, so the remaining blocks only have to contribute `k` points. -/
private lemma count_few {k : ℕ} (hq : 0 < q) (hT : T ⊆ U) (hs : k * q ^ 2 ≤ T.card) :
    2 ^ q * (few U T q k).card ≤ k * (colorings U q).card := by
  classical
  induction k generalizing T with
  | zero => simp [few]
  | succ k ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨D, hD, hd⟩ := exists_subset_card_eq (s := T) (n := q ^ 2) (by omega)
    have hrem : k * q ^ 2 ≤ (T \ D).card := by
      rw [card_sdiff_of_subset hD, hd]
      omega
    have sub : few U T q (k + 1) ⊆ few U (T \ D) q k ∪ few U D q 1 := by
      intro c hc
      obtain ⟨hc, hf⟩ := mem_filter.mp hc
      have hcard := card_sdiff_add_card_inter (T ∩ pick U c) D
      rw [← sdiff_inter_right_comm, inter_right_comm, inter_eq_right.mpr hD] at hcard
      rcases lt_or_ge (D ∩ pick U c).card 1 with h | h
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hc, h⟩))
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hc, by omega⟩))
    refine le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))) ?_
    rw [Nat.mul_add, Nat.succ_mul]
    exact Nat.add_le_add (ih (sdiff_subset.trans hT) hrem) (count_miss hq (hD.trans hT) hd)

/-- Double-count incidences of selected points with colorings. Applying the
containment estimate to each singleton bounds the total sample size. -/
private lemma count_large (U : Finset V) (hq : 0 < q) :
    4 * ((colorings U q).filter fun c => 4 * U.card < (pick U c).card * q).card ≤
      (colorings U q).card := by
  rcases U.eq_empty_or_nonempty with rfl | hu
  · simp [pick]
  let Ω := colorings U q
  let E := Ω.filter fun c => 4 * U.card < (pick U c).card * q
  refine Nat.le_of_mul_le_mul_left ?_ (card_pos.mpr hu)
  change U.card * (4 * E.card) ≤ U.card * Ω.card
  calc
    _ = ∑ _c ∈ E, 4 * U.card := by
      rw [sum_const_nat (m := 4 * U.card) fun _ _ => rfl]
      ac_rfl
    _ ≤ ∑ c ∈ E, (pick U c).card * q := sum_le_sum fun _ hc => (mem_filter.mp hc).2.le
    _ ≤ ∑ c ∈ Ω, (pick U c).card * q := sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ x ∈ U, q * (Ω.filter fun c => x ∈ pick U c).card := by
      rw [← sum_mul, Nat.mul_comm, ← mul_sum]
      simp_rw [fun c => card_eq_sum_ite (pick_subset U c), card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ U, Ω.card := by
      refine sum_le_sum fun x _ => ?_
      simpa only [Nat.pow_one, singleton_subset_iff] using
        count_contains U hq (T := {x}) (r := 1) (by simp)
    _ = _ := sum_const_nat fun _ _ => rfl

/-- Union bound for a family of events each having probability at most `k / a`. -/
private lemma quarter {α β : Type*} [DecidableEq β] (I : Finset α) (F : α → Finset β)
    {a k N : ℕ} (ha : 0 < a) (hI : 4 * I.card * k ≤ a)
    (hF : ∀ i ∈ I, a * (F i).card ≤ k * N) : 4 * (I.biUnion F).card ≤ N := by
  refine Nat.le_of_mul_le_mul_left ?_ ha
  calc
    a * (4 * (I.biUnion F).card) = 4 * (a * (I.biUnion F).card) := Nat.mul_left_comm ..
    _ ≤ 4 * (a * ∑ i ∈ I, (F i).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
    _ = 4 * ∑ i ∈ I, a * (F i).card := by rw [mul_sum]
    _ ≤ 4 * ∑ _i ∈ I, k * N := Nat.mul_le_mul_left _ (sum_le_sum hF)
    _ = 4 * I.card * k * N := by
      rw [sum_const_nat (m := k * N) fun _ _ => rfl]
      simp only [Nat.mul_assoc]
    _ ≤ a * N := Nat.mul_le_mul_right _ hI

end Sampling

open Sampling in
theorem sample {V ι κ : Type*} [DecidableEq V]
    (U : Finset V) (I : Finset ι) (A : ι → Finset V) (J : Finset κ) (B : κ → Finset V)
    (q k r : ℕ) (hq : 2 ≤ q) (hI : 4 * I.card * k ≤ 2^q) (hJ : 4 * J.card ≤ q^r)
    (ha : ∀ i ∈ I, A i ⊆ U) (hs : ∀ i ∈ I, k * q^2 ≤ (A i).card)
    (hb : ∀ j ∈ J, r ≤ (B j).card) :
    ∃ S ⊆ U, S.card * q ≤ 4 * U.card ∧
      (∀ i ∈ I, k ≤ (A i ∩ S).card) ∧ ∀ j ∈ J, ¬ B j ⊆ S := by
  classical
  have hq' : 0 < q := by omega
  let Ω := colorings U q
  let large := Ω.filter fun c => 4 * U.card < (pick U c).card * q
  let miss := fun i => few U (A i) q k
  let full := fun j => Ω.filter fun c => B j ⊆ pick U c
  have hlarge : 4 * large.card ≤ Ω.card := count_large U hq'
  have hmiss : 4 * (I.biUnion miss).card ≤ Ω.card :=
    quarter I miss (Nat.pow_pos (by decide)) hI fun i hi =>
      count_few hq' (ha i hi) (hs i hi)
  have hfull : 4 * (J.biUnion full).card ≤ Ω.card := by
    refine quarter J full (k := 1) (a := q ^ r) (Nat.pow_pos hq') ?_ ?_
    · simpa only [Nat.mul_one] using hJ
    · intro j hj
      rw [Nat.one_mul]
      exact count_contains U hq' (hb j hj)
  have hbad : (large ∪ I.biUnion miss ∪ J.biUnion full).card < Ω.card := by
    have hpos : 0 < Ω.card := by rw [card_colorings]; exact Nat.pow_pos hq'
    have h₁ := card_union_le large (I.biUnion miss)
    have h₂ := card_union_le (large ∪ I.biUnion miss) (J.biUnion full)
    omega
  obtain ⟨c, hc, hn⟩ := exists_mem_notMem_of_card_lt_card hbad
  simp only [mem_union, not_or] at hn
  refine ⟨pick U c, pick_subset .., ?_, ?_, ?_⟩
  · exact le_of_not_gt fun h => hn.1.1 (mem_filter.mpr ⟨hc, h⟩)
  · intro i hi
    exact le_of_not_gt fun h => hn.1.2 (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hc, h⟩⟩)
  · intro j hj h
    exact hn.2 (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hc, h⟩⟩)

end EG
