import FormalConjecturesUtil
import Submission.LCProbCore

/-! # Sparse marks: cap the reads on all paths and hit a small dictionary

The two event families are simultaneous and can overlap arbitrarily. The cost
of a forbidden cylinder is computed on its *distinct* keys, not its slots.
-/

namespace LogCut

open Finset

/-- Avoid specified partial assignments on finite key sets. The budget is the
sum of their Bernoulli cylinder masses. `B i a` is the forbidden bit. -/
theorem exists_avoid_bit_patterns {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (K : ι → Finset α) (B : ι → α → Bool)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : (∑ i ∈ I, ∏ a ∈ K i, (if B i a then p else 1-p)) < 1) :
    ∃ f : α → Bool, ∀ i ∈ I, ∃ a ∈ K i, f a ≠ B i a := by
  let g (i : ι) (a : α) (c : Bool) : ℚ := if c = B i a then 1 else 0
  have hg (i : ι) (a : α) (c : Bool) : 0 ≤ g i a c := by
    dsimp only [g]; split <;> norm_num
  have hm (i : ι) (a : α) : p * g i a true + (1-p) * g i a false =
      if B i a then p else 1-p := by cases hc : B i a <;> simp [g,hc]
  obtain ⟨f,hf⟩ := exists_bool_prod_lt_one I K g hp0 hp1 (fun i _ a _ c => hg i a c)
    (by simpa only [hm] using h)
  refine ⟨f, fun i hi => ?_⟩
  by_contra! hmono
  have hone : (∏ a ∈ K i, g i a (f a)) = 1 := prod_eq_one (fun a ha => by simp [g, hmono a ha])
  exact (hf i hi).ne hone

/-- Avoid all-marked sets from the first list, and hit every set on the second. -/
theorem exists_avoid_mono_cylinders {ι κ α : Type*} [DecidableEq α]
    (A : Finset ι) (K : ι → Finset α) (W : Finset κ) (H : κ → Finset α)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : (∑ i ∈ A, p^(K i).card) + (∑ i ∈ W, (1-p)^(H i).card) < 1) :
    ∃ f : α → Bool, (∀ i ∈ A, ∃ a ∈ K i, f a = false) ∧
      ∀ i ∈ W, ∃ a ∈ H i, f a = true := by
  let S : ι ⊕ κ → Finset α := Sum.elim K H
  let B : ι ⊕ κ → α → Bool := Sum.elim (fun _ _ => true) (fun _ _ => false)
  obtain ⟨f,hf⟩ := exists_avoid_bit_patterns (A.disjSum W) S B hp0 hp1 (by simpa [S,B] using h)
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    obtain ⟨a,ha,hn⟩ := hf (.inl i) (inl_mem_disjSum.mpr hi)
    exact ⟨a, ha, Bool.eq_false_of_not_eq_true hn⟩
  · intro i hi
    obtain ⟨a,ha,hn⟩ := hf (.inr i) (inr_mem_disjSum.mpr hi)
    exact ⟨a, ha, Bool.eq_true_of_not_eq_false hn⟩

/-- A cap on the number of *distinct* marked keys on every path, simultaneously
with meeting all large key sets in a second dictionary. The cap uses a union
bound over at most `2^m` subsets per path. -/
theorem exists_sparse_keycap {ι κ α : Type*} [DecidableEq α]
    (P : Finset ι) (K : ι → Finset α) (W : Finset κ) (H : κ → Finset α)
    {m r s : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hkeys : ∀ i ∈ P, (K i).card ≤ m) (hmajor : ∀ i ∈ W, s ≤ (H i).card)
    (hsmall : (P.card:ℚ) * 2^m * p^r + (W.card:ℚ) * (1-p)^s < 1) :
    ∃ f : α → Bool, (∀ i ∈ P, ((K i).filter (fun a => f a = true)).card < r) ∧
      ∀ i ∈ W, ∃ a ∈ H i, f a = true := by
  classical
  let A := P.biUnion (fun i => (K i).powersetCard r)
  have hlen {u : Finset α} (hu : u ∈ A) : u.card = r := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu
    exact (mem_powersetCard.mp hi).2
  have hA : A.card ≤ P.card * 2^m := calc
    _ ≤ ∑ i ∈ P, ((K i).powersetCard r).card := card_biUnion_le
    _ ≤ ∑ _i ∈ P, 2^m := by
      apply sum_le_sum
      intro i hi
      rw [card_powersetCard]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (hkeys i hi))
    _ = _ := by simp
  have hCap : (∑ u ∈ A, p^u.card) ≤ (P.card:ℚ) * 2^m * p^r := calc
    _ = (A.card:ℚ) * p^r := by
      rw [sum_eq_card_nsmul (fun u hu => congrArg (p ^ ·) (hlen hu))]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (pow_nonneg hp0 _)
  have hHit : (∑ i ∈ W, (1-p)^(H i).card) ≤ (W.card:ℚ) * (1-p)^s := calc
    _ ≤ ∑ _i ∈ W, (1-p)^s := sum_le_sum (fun i hi =>
      pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self _ hp0) (hmajor i hi))
    _ = _ := by simp
  obtain ⟨f,hf,hfW⟩ := exists_avoid_mono_cylinders A id W H hp0 hp1
    (lt_of_le_of_lt (add_le_add hCap hHit) hsmall)
  refine ⟨f, ?_, hfW⟩
  intro i hi
  by_contra! hlarge
  obtain ⟨u, hu, hr⟩ := exists_subset_card_eq hlarge
  have huA : u ∈ A := mem_biUnion.mpr ⟨i, hi, mem_powersetCard.mpr
    ⟨hu.trans (filter_subset ..), hr⟩⟩
  obtain ⟨a, ha, ha0⟩ := hf u huA
  have ha1 := (mem_filter.mp (hu ha)).2
  simp [ha0] at ha1

/-- Bounded multiplicity on a word also bounds the number of positions in
*any* subfamily by the multiplicity times its number of distinct keys. -/
theorem card_le_read_mul_card_image {α J : Type*} [Fintype J] [DecidableEq α]
    (T : J → α) {d : ℕ} (hread : ∀ a, (univ.filter (fun j => T j = a)).card ≤ d)
    (S : Finset J) : S.card ≤ d * (S.image T).card := by
  apply card_le_mul_card_image
  intro a _
  exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hread a)

/-- Read-two version, in particular for a majority set of positions. -/
theorem card_le_two_mul_card_image {α J : Type*} [Fintype J] [DecidableEq α]
    (T : J → α) (hread : ∀ a, (univ.filter (fun j => T j = a)).card ≤ 2)
    (S : Finset J) : S.card ≤ 2 * (S.image T).card :=
  card_le_read_mul_card_image T hread S

/-- Sparse read-two table. `P` indexes all paths and `W` is the smaller family
of key sets to hit (for instance the distinct majority-tag words). With
`r = k/512` and `s = k/4` the stated budget gives fewer than `k/256` flipped
positions per path, with the stronger unrounded conclusion `count < 2*r`. -/
theorem exists_sparse_marks {ι κ α : Type*} [DecidableEq α] {k : ℕ}
    (P : Finset ι) (T : ι → Fin k → α) (W : Finset κ) (H : κ → Finset α)
    {r s : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hread : ∀ i ∈ P, ∀ a, (univ.filter (fun j => T i j = a)).card ≤ 2)
    (hmajor : ∀ i ∈ W, s ≤ (H i).card)
    (hsmall : (P.card:ℚ) * 2^k * p^r + (W.card:ℚ) * (1-p)^s < 1) :
    ∃ f : α → Bool, (∀ i ∈ P, (univ.filter (fun j => f (T i j) = true)).card < 2*r) ∧
      ∀ i ∈ W, ∃ a ∈ H i, f a = true := by
  classical
  let K (i : ι) := univ.image (T i)
  have hkeys (i) (_ : i ∈ P) : (K i).card ≤ k := by
    simpa only [card_univ,Fintype.card_fin] using (card_image_le (s := univ) (f := T i))
  obtain ⟨f,hf,hw⟩ := exists_sparse_keycap P K W H hp0 hp1 hkeys hmajor hsmall
  refine ⟨f, ?_, hw⟩
  intro i hi
  let S := univ.filter (fun j => f (T i j) = true)
  have hsub : S.image (T i) ⊆ (K i).filter (fun a => f a = true) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), (mem_filter.mp hj).2⟩
  exact (card_le_two_mul_card_image _ (hread i hi) S).trans_lt
    (Nat.mul_lt_mul_of_pos_left ((card_le_card hsub).trans_lt (hf i hi)) (by decide))

end LogCut
