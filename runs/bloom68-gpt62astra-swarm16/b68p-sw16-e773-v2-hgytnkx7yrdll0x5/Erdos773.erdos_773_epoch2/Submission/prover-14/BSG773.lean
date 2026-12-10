import Submission.Paths773

/-!
# Polynomial Balog--Szemerédi--Gowers extraction

From a lower bound on additive energy, extract a large subset with polynomially small
sum- and difference-sets. This is stated for arbitrary finite subsets of abelian groups, so
applies in particular to derivative graphs in a discretized horizontal--frequency plane.
-/

namespace Erdos773.BSG

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def reps (A : Finset G) (x : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = x)).card

private lemma reps_le (A : Finset G) (x : G) : reps A x ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd hac
    change a = c at hac
    subst c
    have hbd : b = d := add_left_cancel ((mem_filter.mp hab).2.trans (mem_filter.mp hcd).2.symm)
    rw [hbd]

private lemma sum_reps (A : Finset G) : ∑ x ∈ A + A, reps A x = A.card ^ 2 := by
  unfold reps
  rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, card_product, sq]
  intro p hp
  exact add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2

/-- The restricted popular sumset of a set of large additive energy. -/
lemma exists_popular_directions (A : Finset G) (k : ℕ) (_hk : 0 < k) (hA : A.Nonempty)
    (hE : A.card ^ 3 ≤ k * A.addEnergy A) :
    ∃ D : Finset G, D.card ≤ (2*k)*A.card ∧
      A.card ^ 2 ≤ (2*k) * ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card := by
  classical
  let D := (A+A).filter fun x => A.card ≤ (2*k)*reps A x
  have hsum := sum_reps A
  have hED : ∑ x ∈ D, reps A x =
      ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card :=
    sum_card_fiberwise_eq_card_filter _ _ _
  have hsub : D ⊆ A+A := filter_subset _ _
  refine ⟨D, ?_, ?_⟩
  · have hcalc : D.card * A.card ≤ ((2*k)*A.card)*A.card := calc
        D.card * A.card = ∑ _x ∈ D, A.card := by simp
        _ ≤ ∑ x ∈ D, (2*k)*reps A x := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
        _ ≤ ∑ x ∈ A+A, (2*k)*reps A x := sum_le_sum_of_subset_of_nonneg hsub (by simp)
        _ = ((2*k)*A.card)*A.card := by rw [← mul_sum, hsum]; ring
    exact Nat.le_of_mul_le_mul_right hcalc hA.card_pos
  · have hterm (x : G) (hx : x ∈ A+A) :
        (2*k) * (reps A x)^2 ≤ A.card*reps A x +
          (2*k)*A.card*(if x ∈ D then reps A x else 0) := by
      by_cases h : x ∈ D
      · rw [if_pos h]; nlinarith [Nat.mul_le_mul_right (reps A x) (reps_le A x),
          Nat.mul_le_mul_left (2*k) (Nat.mul_le_mul_right (reps A x) (reps_le A x))]
      · have hh : ¬ A.card ≤ (2*k)*reps A x := fun hh => h (mem_filter.mpr ⟨hx,hh⟩)
        rw [if_neg h]; nlinarith [Nat.mul_le_mul_right (reps A x) (le_of_lt (Nat.lt_of_not_ge hh))]
    have hen : A.addEnergy A = ∑ x ∈ A+A, (reps A x)^2 := addEnergy_eq_sum_sq' A A
    have hfil : (A+A).filter (fun x => x ∈ D) = D := filter_mem_eq_inter.trans (inter_eq_right.mpr hsub)
    have hsumE : (2*k)*A.addEnergy A ≤ A.card*A.card^2 + (2*k)*A.card *
        ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card := calc
      _ = ∑ x ∈ A+A, (2*k)*(reps A x)^2 := by rw [hen, mul_sum]
      _ ≤ _ := sum_le_sum hterm
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, hfil, hsum, hED]
    apply Nat.le_of_mul_le_mul_left (c := A.card) _ hA.card_pos
    nlinarith only [hsumE, hE]

private def fourDifference (s : (G × G) × G × G) : G :=
  s.1.1 - s.1.2 + s.2.1 - s.2.2

private lemma path_bound (A D : Finset G) (a b : G) :
    (path4 A A (fun x y => x+y ∈ D) a b).card ≤
      (((D ×ˢ D) ×ˢ D ×ˢ D).filter (fun s => fourDifference s = a-b)).card := by
  classical
  apply card_le_card_of_injOn (fun p => ((a+p.1.1,p.1.2+p.1.1), (p.1.2+p.2,b+p.2)))
  · rintro ⟨⟨y,z⟩,u⟩ hp
    obtain ⟨_,hay,hzy,hzu,hbu⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hay,hzy⟩,
      mem_product.mpr ⟨hzu,hbu⟩⟩, by dsimp [fourDifference]; abel⟩
  · rintro ⟨⟨y,z⟩,u⟩ _ ⟨⟨y',z'⟩,u'⟩ _ heq
    have eqs : (a+y = a+y' ∧ z+y=z'+y') ∧ (z+u=z'+u' ∧ b+u=b+u') := by
      simpa only [Prod.mk.injEq] using heq
    obtain rfl := add_left_cancel eqs.1.1
    obtain rfl := add_right_cancel eqs.1.2
    obtain rfl := add_left_cancel eqs.2.2
    rfl

/-- Polynomial BSG. An energy bound `|A|³ ≤ k E(A)` permits the extraction of a subset of
size at least `|A|/(16k)` and difference doubling at most `2^44 k^17`. The sumset bound is
given in `exists_small_doubling` below. -/
theorem exists_small_difference (A : Finset G) (k : ℕ) (hk : 0 < k) (hA : A.Nonempty)
    (hE : A.card ^ 3 ≤ k * A.addEnergy A) :
    ∃ B ⊆ A, A.card ≤ (16*k)*B.card ∧ (B-B).card ≤ (2^40 * k^16) * A.card := by
  obtain ⟨D,hD,hdense⟩ := exists_popular_directions A k hk hA hE
  obtain ⟨B,hBA,hB,hBpath⟩ := dense_path_kernel A (fun x y => x+y ∈ D) (2*k)
    (by positivity) hA hdense
  refine ⟨B,hBA,by nlinarith only [hB],?_⟩
  let P := (D ×ˢ D) ×ˢ D ×ˢ D
  have hterm : ∀ x ∈ B-B, A.card^3 ≤ 2^24 * (2*k)^12 * (P.filter (fun s => fourDifference s = x)).card := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    exact (hBpath a ha b hb).trans (Nat.mul_le_mul_left _ (path_bound A D a b))
  have hcount : (B-B).card * A.card^3 ≤ (2^40*k^16*A.card)*A.card^3 := calc
    _ = ∑ _x ∈ B-B, A.card^3 := by simp
    _ ≤ _ := sum_le_sum hterm
    _ = 2^24 * (2*k)^12 * (P.filter (fun s => fourDifference s ∈ B-B)).card := by
          rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
    _ ≤ 2^24 * (2*k)^12 * P.card := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
    _ = 2^24 * (2*k)^12 * D.card^4 := by simp only [P, card_product]; ring
    _ ≤ 2^24 * (2*k)^12 * ((2*k)*A.card)^4 := by gcongr
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hcount (pow_pos hA.card_pos 3)

/-- Finite additive Balog--Szemerédi--Gowers lemma with explicit polynomial loss in both
sum and difference doubling. -/
theorem exists_small_doubling (A : Finset G) (k : ℕ) (hk : 0 < k) (hA : A.Nonempty)
    (hE : A.card ^ 3 ≤ k * A.addEnergy A) :
    ∃ B ⊆ A, A.card ≤ (16*k)*B.card ∧
      (B-B).card ≤ (2^44*k^17)*B.card ∧ (B+B).card ≤ (2^88*k^34)*B.card := by
  obtain ⟨B,hBA,hsize,hdif⟩ := exists_small_difference A k hk hA hE
  have hd : (B-B).card ≤ (2^44*k^17)*B.card := calc
    _ ≤ (2^40*k^16)*A.card := hdif
    _ ≤ (2^40*k^16)*((16*k)*B.card) := Nat.mul_le_mul_left _ hsize
    _ = _ := by ring
  refine ⟨B,hBA,hsize,hd,?_⟩
  have hb : 0 < B.card := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.mul_zero] at hsize
    exact hA.card_pos.not_ge hsize
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    (B+B).card*B.card ≤ (B-B).card*(B-B).card := ruzsa_triangle_inequality_add_sub_sub B B B
    _ ≤ ((2^44*k^17)*B.card)*((2^44*k^17)*B.card) := Nat.mul_le_mul hd hd
    _ = _ := by ring

end Erdos773.BSG
