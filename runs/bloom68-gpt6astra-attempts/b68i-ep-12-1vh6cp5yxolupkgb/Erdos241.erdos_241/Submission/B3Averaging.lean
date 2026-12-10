import FormalConjecturesUtil
import Submission.B3Upper

/-!
# Finite Sidon-style averaging for strict B₃ sets

The hypothesis `B3Upper.StrictB3` is exactly the length-three multiset-sum
uniqueness property in `Erdos241.f`, with repeated summands allowed. This file
does not import `Submission.Spec` or either of its admitted assertions.

For `A ⊆ [1,N]`, write `m = |A|` and `S = A+A` as a set. B₂ inheritance gives
`M = |S| = m(m+1)/2`. For every integer `H ≥ 1`, `averaging` proves

`2 M² H² ≤ (2N+H-2) (m H(H-1) + 2 m³ H)`.

`averaging_polynomial` gives the equivalent denominator-cleared form.

## Counting argument

* `pairs_star`: at a nonzero shift `a-b`, the positive unordered pairs are
  precisely `{a,c}` for `c ∈ A`, so the overlap is `m`.
* `matching_common` and `overlap_matching`: outside `A-A`, distinct positive
  pairs have disjoint supports. Repeated pairs contribute the explicit loop
  correction; they are not discarded.
* We sum over both signs of the shifts. The exceptional ordered differences
  number `m²-m`, and the nonzero loop errors number `mM-m`.
  `sum_difference_fibers_le` counts each error at most `|I|` times for any
  finite smoothing set `I`. This yields `energy_bound`.
* For `I = [1,H]`, Cauchy--Schwarz for finite additive energy is applied on
  `[3,2N+H]`, with exactly `2N+H-2` integer points.

This is an auxiliary finite inequality, not a proof of the conjectured sharp
asymptotic constant one. No assertion about that constant is used here.
-/

namespace B3Averaging

open Finset
open scoped BigOperators

/-- The integer sum of an unordered pair, including a repeated pair. -/
def pairSum (u : Sym2 ℕ) : ℤ := (u.toMultiset.sum : ℤ)

@[simp] theorem pairSum_mk (a b : ℕ) : pairSum s(a, b) = (a : ℤ) + b := by
  simp [pairSum, Sym2.toMultiset]

/-- The pair-sum set, not the multiset of pair sums. -/
def sumset (A : Finset ℕ) : Finset ℤ := A.sym2.image pairSum

private theorem pair_multiset_injective {u v : Sym2 ℕ}
    (h : u.toMultiset = v.toMultiset) : u = v := by
  apply (Sym2.equivMultiset ℕ).injective
  apply Subtype.ext
  have hu : ((Sym2.equivMultiset ℕ) u).val = u.toMultiset := by
    induction u using Sym2.ind
    rfl
  have hv : ((Sym2.equivMultiset ℕ) v).val = v.toMultiset := by
    induction v using Sym2.ind
    rfl
  simpa only [hu, hv] using h

theorem pairSum_injective {A : Finset ℕ} (hB : B3Upper.StrictB3 A) :
    Set.InjOn pairSum A.sym2 := by
  intro u hu v hv heq
  apply pair_multiset_injective
  apply hB.two_sum_injective u.card_toMultiset v.card_toMultiset
  · intro x hx
    exact Finset.mem_sym2_iff.mp hu x (Sym2.mem_toMultiset.mp hx)
  · intro x hx
    exact Finset.mem_sym2_iff.mp hv x (Sym2.mem_toMultiset.mp hx)
  · exact Int.natCast_inj.mp heq

/-- B₂ inheritance counts all unordered pairs, including loops, exactly. -/
theorem twice_card_sumset {A : Finset ℕ} (hB : B3Upper.StrictB3 A) :
    2 * (sumset A).card = A.card * (A.card + 1) := by
  rw [sumset, Finset.card_image_of_injOn (pairSum_injective hB), Finset.card_sym2]
  have h := (Nat.descFactorial_eq_factorial_mul_choose (A.card + 1) 2).symm
  simpa [Nat.descFactorial_succ, Nat.mul_comm] using h

theorem mem_sumset {A : Finset ℕ} {x : ℤ} :
    x ∈ sumset A ↔ ∃ a ∈ A, ∃ b ∈ A, (a : ℤ) + b = x := by
  constructor
  · rintro hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    induction u using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb⟩ := Finset.mk_mem_sym2_iff.mp hu
      exact ⟨a, ha, b, hb, (pairSum_mk a b).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩,
      pairSum_mk a b⟩

/-- Positive unordered pairs in a representation of the difference `d`. -/
def pairs (A : Finset ℕ) (d : ℤ) : Finset (Sym2 ℕ) :=
  A.sym2.filter fun u => pairSum u - d ∈ sumset A

/-- The number of representations of a difference between elements of `S`. -/
def overlap (S : Finset ℤ) (d : ℤ) : ℕ :=
  (S.filter fun x => x - d ∈ S).card

@[simp] theorem overlap_zero (S : Finset ℤ) : overlap S 0 = S.card := by
  simp [overlap]

theorem card_pairs {A : Finset ℕ} (hB : B3Upper.StrictB3 A) (d : ℤ) :
    (pairs A d).card = overlap (sumset A) d := by
  have heq : (pairs A d).image pairSum = (sumset A).filter (fun x => x - d ∈ sumset A) := by
    ext x
    simp only [pairs, sumset, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, hd⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, hd⟩
    · rintro ⟨⟨u, hu, rfl⟩, hd⟩
      exact ⟨u, ⟨hu, hd⟩, rfl⟩
  rw [overlap, ← heq]
  exact (Finset.card_image_of_injOn ((pairSum_injective hB).mono
    (Finset.filter_subset _ _))).symm

/-- At a nonzero `A-A` shift the positive pairs form a star. -/
theorem pairs_star {A : Finset ℕ} (hB : B3Upper.StrictB3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    pairs A ((a : ℤ) - b) = A.image (fun c => s(a, c)) := by
  ext u
  constructor
  · intro hu
    obtain ⟨huA, huS⟩ := Finset.mem_filter.mp hu
    obtain ⟨v, hvA, hv⟩ := Finset.mem_image.mp huS
    have hsum : u.toMultiset.sum + b = v.toMultiset.sum + a := by
      have hv' : pairSum v = pairSum u - ((a : ℤ) - b) := hv
      unfold pairSum at hv'
      omega
    have heq : u.toMultiset + {b} = v.toMultiset + {a} := by
      apply hB
      · simp [u.card_toMultiset]
      · simp [v.card_toMultiset]
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact Finset.mem_sym2_iff.mp huA x (Sym2.mem_toMultiset.mp hx)
        · simpa using (Multiset.mem_singleton.mp hx ▸ hb)
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact Finset.mem_sym2_iff.mp hvA x (Sym2.mem_toMultiset.mp hx)
        · simpa using (Multiset.mem_singleton.mp hx ▸ ha)
      · simpa using hsum
    have hau : a ∈ u := by
      apply Sym2.mem_toMultiset.mp
      have h : a ∈ u.toMultiset + {b} := by rw [heq]; simp
      simpa [hab] using h
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hau
    exact Finset.mem_image.mpr ⟨c, Finset.mem_sym2_iff.mp huA c (by simp), rfl⟩
  · rintro hu
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mk_mem_sym2_iff.mpr ⟨ha, hc⟩, ?_⟩
    apply mem_sumset.mpr
    refine ⟨b, hb, c, hc, ?_⟩
    simp only [pairSum_mk]
    omega

theorem overlap_star {A : Finset ℕ} (hB : B3Upper.StrictB3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    overlap (sumset A) ((a : ℤ) - b) = A.card := by
  rw [← card_pairs hB, pairs_star hB ha hb hab]
  apply Finset.card_image_of_injective
  intro c e h
  exact Sym2.congr_right.mp h

/-- Outside `A-A`, two positive pairs with a common vertex coincide. -/
theorem matching_common {A : Finset ℕ} (hB : B3Upper.StrictB3 A) {d : ℤ}
    (hd : ¬ ∃ a ∈ A, ∃ b ∈ A, (a : ℤ) - b = d)
    {u v : Sym2 ℕ} (hu : u ∈ pairs A d) (hv : v ∈ pairs A d)
    {a : ℕ} (hau : a ∈ u) (hav : a ∈ v) : u = v := by
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hau
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hav
  obtain ⟨huA, huS⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvA, hvS⟩ := Finset.mem_filter.mp hv
  obtain ⟨ha, hb⟩ := Finset.mk_mem_sym2_iff.mp huA
  obtain ⟨_, hc⟩ := Finset.mk_mem_sym2_iff.mp hvA
  obtain ⟨w, hwA, hw⟩ := Finset.mem_image.mp huS
  obtain ⟨z, hzA, hz⟩ := Finset.mem_image.mp hvS
  have hbw : b ∉ w.toMultiset := by
    intro h
    obtain ⟨e, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp h)
    have he := (Finset.mk_mem_sym2_iff.mp hwA).2
    apply hd
    refine ⟨a, ha, e, he, ?_⟩
    simp only [pairSum_mk] at hw
    omega
  have h := hB.two_sub_one_injective w.card_toMultiset z.card_toMultiset
    (fun x hx => Finset.mem_sym2_iff.mp hwA x (Sym2.mem_toMultiset.mp hx))
    (fun x hx => Finset.mem_sym2_iff.mp hzA x (Sym2.mem_toMultiset.mp hx)) hb hc hbw
    (by
      change pairSum w - (b : ℤ) = pairSum z - (c : ℤ)
      simp only [pairSum_mk] at hw hz
      omega)
  rw [h.2]

/-- The loop error at a shift, before deleting the zero-shift terms. -/
def loops (A : Finset ℕ) (d : ℤ) : Finset ℕ :=
  A.filter fun a => 2 * (a : ℤ) - d ∈ sumset A

/-- Repeated positive pairs are counted once, not discarded. -/
theorem card_diagonal_pairs (A : Finset ℕ) (d : ℤ) :
    ((pairs A d).filter Sym2.IsDiag).card = (loops A d).card := by
  have heq : (pairs A d).filter Sym2.IsDiag = (loops A d).image Sym2.diag := by
    ext u
    induction u using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, pairs, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
        Finset.mem_image, loops, pairSum_mk]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hd⟩, rfl⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        simpa only [two_mul] using hd
      · rintro ⟨c, ⟨hc, hd⟩, heq⟩
        have hh : c = a ∧ c = b := by
          have := Sym2.eq_iff.mp heq
          tauto
        obtain ⟨rfl, rfl⟩ := hh
        exact ⟨⟨⟨hc, hc⟩, by simpa only [two_mul] using hd⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ Sym2.diag_injective]

/-- The matching bound, with the necessary correction for repeated summands. -/
theorem overlap_matching {A : Finset ℕ} (hB : B3Upper.StrictB3 A) {d : ℤ}
    (hd : ¬ ∃ a ∈ A, ∃ b ∈ A, (a : ℤ) - b = d) :
    2 * overlap (sumset A) d ≤ A.card + (loops A d).card := by
  have hdisj : (pairs A d : Set (Sym2 ℕ)).PairwiseDisjoint Sym2.toFinset := by
    intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro a hau hav
    exact huv (matching_common hB hd hu hv (Sym2.mem_toFinset.mp hau)
      (Sym2.mem_toFinset.mp hav))
  have hsub : (pairs A d).biUnion Sym2.toFinset ⊆ A := by
    intro a ha
    obtain ⟨u, hu, hau⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_sym2_iff.mp (Finset.mem_filter.mp hu).1 a (Sym2.mem_toFinset.mp hau)
  have hsupport : ∑ u ∈ pairs A d, u.toFinset.card ≤ A.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hcount : 2 * (pairs A d).card =
      (∑ u ∈ pairs A d, u.toFinset.card) + ((pairs A d).filter Sym2.IsDiag).card := by
    rw [Finset.card_eq_sum_ones ((pairs A d).filter _), Finset.sum_filter,
      ← Finset.sum_add_distrib]
    symm
    convert (Finset.sum_const_nat (s := pairs A d) (m := 2) ?_) using 1 <;> try omega
    intro u hu
    rw [Sym2.card_toFinset]
    split_ifs <;> decide
  rw [card_pairs hB, card_diagonal_pairs] at hcount
  omega

/-- The ordered nonzero `A-A` representations used as exceptional shifts. -/
def differenceValue (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

/-- Nonzero loop errors. The excluded entries `(a,2a)` are exactly the zero shift. -/
def loopErrors (A : Finset ℕ) : Finset (ℕ × ℤ) :=
  (A ×ˢ sumset A).filter fun p => 2 * (p.1 : ℤ) ≠ p.2

def loopValue (p : ℕ × ℤ) : ℤ := 2 * (p.1 : ℤ) - p.2

theorem card_loop_fiber (A : Finset ℕ) {d : ℤ} (hd : d ≠ 0) :
    ((loopErrors A).filter fun p => loopValue p = d).card = (loops A d).card := by
  apply Finset.card_nbij' Prod.fst (fun a : ℕ => (a, 2 * (a : ℤ) - d))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, loopErrors, Finset.mem_product] at hp
    obtain ⟨⟨⟨ha, hs⟩, hn⟩, heq⟩ := hp
    change p.1 ∈ loops A d
    apply Finset.mem_filter.mpr
    refine ⟨ha, ?_⟩
    have hh : 2 * (p.1 : ℤ) - d = p.2 := by dsimp [loopValue] at heq; omega
    rwa [hh]
  · intro a ha
    change (a, 2 * (a : ℤ) - d) ∈ (loopErrors A).filter (fun p => loopValue p = d)
    obtain ⟨haA, haS⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨haA, haS⟩, ?_⟩
      change 2 * (a : ℤ) ≠ 2 * (a : ℤ) - d
      omega
    · change 2 * (a : ℤ) - (2 * (a : ℤ) - d) = d
      omega
  · intro p hp
    have heq := (Finset.mem_filter.mp hp).2
    apply Prod.ext
    · rfl
    · change 2 * (p.1 : ℤ) - d = p.2
      dsimp [loopValue] at heq
      omega
  · intro a ha
    rfl

/-- The number of available nonzero loop errors. -/
theorem card_loopErrors (A : Finset ℕ) :
    (loopErrors A).card + A.card = A.card * (sumset A).card := by
  have hdiag : ((A ×ˢ sumset A).filter fun p => 2 * (p.1 : ℤ) = p.2).card = A.card := by
    apply Finset.card_nbij' Prod.fst (fun a : ℕ => (a, 2 * (a : ℤ)))
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro a ha
      change (a, 2 * (a : ℤ)) ∈ (A ×ˢ sumset A).filter (fun p => 2 * (p.1 : ℤ) = p.2)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨ha, ?_⟩, rfl⟩
      exact mem_sumset.mpr ⟨a, ha, a, ha, by omega⟩
    · intro p hp
      exact Prod.ext rfl (Finset.mem_filter.mp hp).2
    · intro a ha
      rfl
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := A ×ˢ sumset A) (p := fun p => 2 * (p.1 : ℤ) = p.2)
  rw [hdiag, Finset.card_product] at hpartition
  dsimp [loopErrors]
  omega

/-- A uniform nonzero-shift estimate, in a form suited to summing both signs.
At a star we use `2m ≤ m + m D(d)`; elsewhere we use the matching bound. -/
theorem overlap_bound {A : Finset ℕ} (hB : B3Upper.StrictB3 A) {d : ℤ} (hd : d ≠ 0) :
    2 * overlap (sumset A) d ≤ A.card +
      A.card * (A.offDiag.filter fun p => differenceValue p = d).card +
      ((loopErrors A).filter fun p => loopValue p = d).card := by
  by_cases hs : ∃ a ∈ A, ∃ b ∈ A, (a : ℤ) - b = d
  · obtain ⟨a, ha, b, hb, rfl⟩ := hs
    have hab : a ≠ b := by intro h; subst b; simp at hd
    rw [overlap_star hB ha hb hab]
    have hpos : 1 ≤ (A.offDiag.filter fun p => differenceValue p = (a : ℤ) - b).card := by
      apply Finset.card_pos.mpr
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩⟩
    nlinarith [Nat.mul_le_mul_left A.card hpos]
  · have h := overlap_matching hB hs
    rw [← card_loop_fiber A hd] at h
    omega

/-- A subtraction-free count of the off-diagonal pairs. -/
theorem card_offDiag_add_card {α : Type*} [DecidableEq α] (T : Finset α) :
    T.offDiag.card + T.card = T.card ^ 2 := by
  have h := Finset.card_union_of_disjoint (Finset.disjoint_diag_offDiag (s := T))
  rw [Finset.diag_union_offDiag, Finset.card_product, Finset.diag_card] at h
  nlinarith

/-- When shifts are sampled from `I-I`, every fixed nonzero error is counted at
most `I.card` times. This double-counting lemma does not require `I` to be an interval. -/
theorem sum_difference_fibers_le {α : Type*} (I : Finset ℤ) (R : Finset α) (f : α → ℤ) :
    (∑ p ∈ I.offDiag, (R.filter fun q => f q = p.2 - p.1).card) ≤ I.card * R.card := by
  classical
  calc
    _ = ∑ q ∈ R, (I.offDiag.filter fun p => f q = p.2 - p.1).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _q ∈ R, I.card := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1
      · intro p hp p' hp' heq
        apply Prod.ext heq
        have h := (Finset.mem_filter.mp hp).2
        have h' := (Finset.mem_filter.mp hp').2
        omega
    _ = I.card * R.card := by simp [Nat.mul_comm]

private theorem card_add_eq_overlap (S : Finset ℤ) (i j : ℤ) :
    ((S ×ˢ S).filter fun p => p.1 + i = p.2 + j).card = overlap S (j - i) := by
  unfold overlap
  apply Finset.card_nbij' Prod.fst (fun x : ℤ => (x, x - (j - i)))
  · intro p hp
    obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨hp1, ?_⟩
    have h : p.1 - (j - i) = p.2 := by omega
    rwa [h]
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, ?_⟩
    change x + i = x - (j - i) + j
    omega
  · intro p hp
    apply Prod.ext
    · rfl
    · have h := (Finset.mem_filter.mp hp).2
      change p.1 - (j - i) = p.2
      omega
  · intro x hx
    rfl

/-- The convolution energy is a sum of pair-sum overlaps. -/
theorem energy_eq_sum_overlap (S I : Finset ℤ) :
    S.addEnergy I = ∑ p ∈ I ×ˢ I, overlap S (p.2 - p.1) := by
  calc
    _ = ∑ p ∈ I ×ˢ I, ((S ×ˢ S).filter fun q => q.1 + p.1 = q.2 + p.2).card := by
      simp only [Finset.addEnergy, Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.sum_product_right]
    _ = _ := Finset.sum_congr rfl (fun p _ => card_add_eq_overlap S p.1 p.2)

/-- Separate the diagonal contribution `|S||I|` from the nonzero shifts. -/
theorem energy_decomposition (S I : Finset ℤ) :
    S.addEnergy I = S.card * I.card + ∑ p ∈ I.offDiag, overlap S (p.2 - p.1) := by
  rw [energy_eq_sum_overlap, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag I), Finset.sum_diag]
  simp [Nat.mul_comm]

/-- The symmetric finite energy bound. No interval hypothesis is needed on the
smoothing set `I`. Its subtraction-free form also covers empty sets. -/
theorem energy_bound {A : Finset ℕ} (hB : B3Upper.StrictB3 A) (I : Finset ℤ) :
    2 * (sumset A).addEnergy I + A.card * I.card ≤
      A.card * I.card ^ 2 + 2 * A.card ^ 3 * I.card := by
  let m := A.card
  let M := (sumset A).card
  let h := I.card
  let D := A.offDiag.card
  let L := (loopErrors A).card
  let O := I.offDiag.card
  let R := ∑ p ∈ I.offDiag, overlap (sumset A) (p.2 - p.1)
  have hsum := Finset.sum_le_sum (s := I.offDiag) (fun p hp => overlap_bound hB
    (show p.2 - p.1 ≠ 0 by
      have hp' := (Finset.mem_offDiag.mp hp).2.2
      omega))
  have hsum' : 2 * R ≤ O * m +
      m * (∑ p ∈ I.offDiag, (A.offDiag.filter fun q => differenceValue q = p.2 - p.1).card) +
      ∑ p ∈ I.offDiag, ((loopErrors A).filter fun q => loopValue q = p.2 - p.1).card := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      smul_eq_mul] using hsum
  have hDsum := sum_difference_fibers_le I A.offDiag differenceValue
  have hLsum := sum_difference_fibers_le I (loopErrors A) loopValue
  have hR : 2 * R ≤ m * O + m * (h * D) + h * L := by
    dsimp [m, h, D, L, O] at *
    nlinarith [Nat.mul_le_mul_left A.card hDsum]
  have hM : 2 * M = m * (m + 1) := twice_card_sumset hB
  have hD : D + m = m ^ 2 := card_offDiag_add_card A
  have hL : L + m = m * M := card_loopErrors A
  have hO : O + h = h ^ 2 := card_offDiag_add_card I
  have hpow : m ^ 2 ≤ m ^ 3 := by
    have hh := Nat.mul_le_mul_left m (Nat.le_self_pow (by decide : 2 ≠ 0) m)
    nlinarith
  have herror : 2 * M + m * D + L ≤ 2 * m ^ 3 := by
    nlinarith [congrArg (fun x : ℕ => m * x) hD, congrArg (fun x : ℕ => m * x) hM]
  have he : (sumset A).addEnergy I = M * h + R := energy_decomposition (sumset A) I
  change 2 * (sumset A).addEnergy I + m * h ≤ m * h ^ 2 + 2 * m ^ 3 * h
  nlinarith [congrArg (fun x : ℕ => m * x) hO, Nat.mul_le_mul_right h herror]

/-- Pair sums lie in the interval `[2,2N]`. -/
theorem sumset_subset_Icc {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    sumset A ⊆ Finset.Icc (2 : ℤ) (2 * (N : ℤ)) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset.mp hx
  have ha' := Finset.mem_Icc.mp (hA ha)
  have hb' := Finset.mem_Icc.mp (hA hb)
  apply Finset.mem_Icc.mpr
  omega

/-- Finite averaging for the actual pair-sum set. The convolution is supported
on `[3,2N+H]`, which has exactly `2N+H-2` integer points. -/
theorem averaging_sumset {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hB : B3Upper.StrictB3 A) {H : ℤ} (hH : 1 ≤ H) :
    2 * ((sumset A).card : ℤ) ^ 2 * H ^ 2 ≤
      (2 * (N : ℤ) + H - 2) *
        ((A.card : ℤ) * H * (H - 1) + 2 * (A.card : ℤ) ^ 3 * H) := by
  by_cases hAe : A = ∅
  · simp [hAe, sumset]
  have hN : 1 ≤ N := by
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
    have ha' := Finset.mem_Icc.mp (hA ha)
    omega
  let I : Finset ℤ := Finset.Icc 1 H
  let T : Finset ℤ := Finset.Icc 3 (2 * (N : ℤ) + H)
  have hI : (I.card : ℤ) = H := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have hT : (T.card : ℤ) = 2 * (N : ℤ) + H - 2 := by
    dsimp [T]
    rw [Int.card_Icc]
    omega
  have hfilter : ((sumset A ×ˢ I).filter fun p => p.1 + p.2 ∈ T) = sumset A ×ˢ I := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    obtain ⟨hs, hi⟩ := Finset.mem_product.mp hp
    have hs' := Finset.mem_Icc.mp (sumset_subset_Icc hA hs)
    have hi' := Finset.mem_Icc.mp hi
    apply Finset.mem_Icc.mpr
    dsimp [T, I] at *
    omega
  have hCnat := Finset.card_sq_le_card_mul_addEnergy (sumset A) I T
  rw [hfilter, Finset.card_product, mul_pow] at hCnat
  have hC : ((sumset A).card : ℤ) ^ 2 * (I.card : ℤ) ^ 2 ≤
      (T.card : ℤ) * ((sumset A).addEnergy I : ℤ) := by exact_mod_cast hCnat
  rw [hI, hT] at hC
  have hE : 2 * ((sumset A).addEnergy I : ℤ) + (A.card : ℤ) * (I.card : ℤ) ≤
      (A.card : ℤ) * (I.card : ℤ) ^ 2 + 2 * (A.card : ℤ) ^ 3 * (I.card : ℤ) := by
    exact_mod_cast energy_bound hB I
  rw [hI] at hE
  have hL : 0 ≤ 2 * (N : ℤ) + H - 2 := by omega
  nlinarith only [hC, mul_le_mul_of_nonneg_left hE hL]

/-- The exact pair-sum cardinality `M=m(m+1)/2`. The division is in `ℕ`. -/
theorem card_sumset {A : Finset ℕ} (hB : B3Upper.StrictB3 A) :
    (sumset A).card = A.card * (A.card + 1) / 2 := by
  have h := twice_card_sumset hB
  omega

/-- The finite Sidon-style averaging inequality for strict B₃ sets, with repeated
summands allowed. `M` is computed in `ℕ` and then cast to `ℤ`; all operations in
the displayed inequality are integer operations. This is an auxiliary finite
bound, not an assertion of the conjectured sharp asymptotic constant. -/
theorem averaging {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hB : B3Upper.StrictB3 A) {H : ℤ} (hH : 1 ≤ H) :
    let m : ℤ := A.card
    let M : ℤ := ((A.card * (A.card + 1) / 2 : ℕ) : ℤ)
    2 * M ^ 2 * H ^ 2 ≤
      (2 * (N : ℤ) + H - 2) * (m * H * (H - 1) + 2 * m ^ 3 * H) := by
  dsimp only
  rw [← card_sumset hB]
  exact averaging_sumset hA hB hH

/-- An equivalent polynomial form with all denominators cleared. -/
theorem averaging_polynomial {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hB : B3Upper.StrictB3 A) {H : ℤ} (hH : 1 ≤ H) :
    let m : ℤ := A.card
    (m * (m + 1)) ^ 2 * H ^ 2 ≤
      2 * (2 * (N : ℤ) + H - 2) * (m * H * (H - 1) + 2 * m ^ 3 * H) := by
  dsimp only
  have hM : 2 * ((sumset A).card : ℤ) = (A.card : ℤ) * ((A.card : ℤ) + 1) := by
    exact_mod_cast twice_card_sumset hB
  calc
    _ = 2 * (2 * ((sumset A).card : ℤ) ^ 2 * H ^ 2) := by rw [← hM]; ring
    _ ≤ 2 * ((2 * (N : ℤ) + H - 2) *
        ((A.card : ℤ) * H * (H - 1) + 2 * (A.card : ℤ) ^ 3 * H)) :=
      mul_le_mul_of_nonneg_left (averaging_sumset hA hB hH) (by norm_num)
    _ = _ := by ring

end B3Averaging
