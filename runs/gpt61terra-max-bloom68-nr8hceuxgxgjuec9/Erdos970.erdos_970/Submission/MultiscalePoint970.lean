import Submission.Quasipolynomial970

/-!
# Multiblock pointwise Bonferroni weights

These finite lemmas support an optional multiscale sieve.  They are independent
of the conjectured quadratic bound.
-/

open Finset
open scoped BigOperators
open Erdos970Kanold Erdos970Quasi

namespace Erdos970Multiscale

/-- The even Bonferroni sum is an upper bound for the avoidance indicator. -/
lemma even_bonferroni {α : Type*} [DecidableEq α] (P : Finset α) (q : ℕ)
    (hq : Even q) :
    (if P = ∅ then (1 : ℤ) else 0) ≤
      ∑ S ∈ smallSubsets P q, (-1 : ℤ)^S.card := by
  classical
  by_cases hP : P = ∅
  · subst P
    simp [smallSubsets, Finset.filter_singleton]
  · rw [smallSubsets_alternating]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hP))
    have heq := Int.alternating_sum_range_choose_eq_choose (n := n) (m := q)
    rw [hn] at *
    rw [heq, hq.neg_one_pow]
    simp only [if_neg hP, one_mul]
    positivity

lemma even_bonferroni_real {α : Type*} [DecidableEq α] (P : Finset α) (q : ℕ)
    (hq : Even q) :
    (if P = ∅ then (1 : ℝ) else 0) ≤
      ∑ S ∈ smallSubsets P q, (-1 : ℝ)^S.card := by
  have h := even_bonferroni P q hq
  have hc : ((if P = ∅ then (1 : ℤ) else 0) : ℝ) ≤
      (((∑ S ∈ smallSubsets P q, (-1 : ℤ)^S.card) : ℤ) : ℝ) := by exact_mod_cast h
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ite,
    Int.cast_zero] using hc

/-- Upper Bonferroni polynomial of a block at an integer point. -/
noncomputable def blockPoint (P : Finset ℕ) (r x : ℕ) : ℝ :=
  ∑ S ∈ smallSubsets P r, (-1 : ℝ)^S.card *
    (if subproduct S ∣ x then 1 else 0)

/-- The nonnegative even layer that separates consecutive Bonferroni sums. -/
noncomputable def layerPoint (P : Finset ℕ) (r x : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard r, (if subproduct S ∣ x then 1 else 0 : ℝ)

lemma blockPoint_eq_hits (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (r x : ℕ) :
    blockPoint P r x =
      ∑ S ∈ smallSubsets (P.filter fun p ↦ p ∣ x) r, (-1 : ℝ)^S.card := by
  classical
  have hfilter : (smallSubsets P r).filter (fun S ↦ subproduct S ∣ x) =
      smallSubsets (P.filter fun p ↦ p ∣ x) r := by
    ext S
    simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hdvd⟩
      have hsprime : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (hsub hp)
      have hall := (subproduct_dvd_iff hsprime x).mp hdvd
      refine ⟨?_, hcard⟩
      intro p hp
      exact Finset.mem_filter.mpr ⟨hsub hp, hall p hp⟩
    · rintro ⟨hsub, hcard⟩
      have hsubP : S ⊆ P := fun p hp ↦ (Finset.mem_filter.mp (hsub hp)).1
      have hsprime : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (hsubP hp)
      refine ⟨⟨hsubP, hcard⟩, (subproduct_dvd_iff hsprime x).mpr ?_⟩
      intro p hp
      exact (Finset.mem_filter.mp (hsub hp)).2
  unfold blockPoint
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [hfilter]

/-- An even block polynomial is nonnegative at every point. -/
lemma blockPoint_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r x : ℕ) (hr : Even r) : 0 ≤ blockPoint P r x := by
  rw [blockPoint_eq_hits P hP]
  have h := even_bonferroni_real (P.filter fun p ↦ p ∣ x) r hr
  by_cases he : P.filter (fun p ↦ p ∣ x) = ∅ <;> simp [he] at h ⊢ <;> linarith

lemma layerPoint_nonneg (P : Finset ℕ) (r x : ℕ) : 0 ≤ layerPoint P r x := by
  unfold layerPoint
  apply Finset.sum_nonneg
  intro S hS
  split_ifs <;> norm_num

/-- Successive truncations differ by the even layer. -/
lemma blockPoint_succ (P : Finset ℕ) (q x : ℕ) (hq : Odd q) :
    blockPoint P (q+1) x = blockPoint P q x + layerPoint P (q+1) x := by
  classical
  have hunion : smallSubsets P (q+1) = smallSubsets P q ∪ P.powersetCard (q+1) := by
    ext S
    simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hle⟩
      by_cases hc : S.card ≤ q
      · exact Or.inl ⟨hsub, hc⟩
      · exact Or.inr ⟨hsub, by omega⟩
    · rintro (⟨hsub, hle⟩ | ⟨hsub, heq⟩)
      · exact ⟨hsub, by omega⟩
      · exact ⟨hsub, by omega⟩
  have hdisj : Disjoint (smallSubsets P q) (P.powersetCard (q+1)) := by
    apply Finset.disjoint_left.mpr
    intro S hs ht
    have hle := (Finset.mem_filter.mp hs).2
    have heq := (Finset.mem_powersetCard.mp ht).2
    omega
  unfold blockPoint layerPoint
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  apply Finset.sum_congr rfl
  intro S hs
  rw [(Finset.mem_powersetCard.mp hs).2, hq.add_one.neg_one_pow]
  simp

/-- On a hit in the block the even layer is at least the upper polynomial. -/
lemma blockPoint_le_layer_of_hit (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (q x : ℕ) (hq : Odd q) (hhit : ∃ p ∈ P, p ∣ x) :
    blockPoint P (q+1) x ≤ layerPoint P (q+1) x := by
  have hlow := pointwise_bonferroni P hP q x hq
  have hn : ¬ (∀ p ∈ P, ¬p ∣ x) := by
    intro h
    obtain ⟨p, hp, hd⟩ := hhit
    exact h p hp hd
  simp only [if_neg hn] at hlow
  change blockPoint P q x ≤ 0 at hlow
  rw [blockPoint_succ P q x hq]
  linarith

/-- When a block has no hit, its upper polynomial is one and the layer zero. -/
lemma blockPoint_nohit (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (q x : ℕ) (hq : 0 < q) (hno : ∀ p ∈ P, ¬p ∣ x) :
    blockPoint P q x = 1 ∧ layerPoint P q x = 0 := by
  classical
  have hempty : P.filter (fun p ↦ p ∣ x) = ∅ := Finset.filter_eq_empty_iff.mpr (by
    intro p hp
    exact hno p hp)
  constructor
  · rw [blockPoint_eq_hits P hP, hempty]
    simp [smallSubsets, Finset.filter_singleton]
  · unfold layerPoint
    apply Finset.sum_eq_zero
    intro S hS
    have hsub := (Finset.mem_powersetCard.mp hS).1
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hSn : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hSn
    have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (hsub hp)
    have hndvd : ¬ subproduct S ∣ x := by
      intro hd
      exact hno p (hsub hp) ((subproduct_dvd_iff hSp x).mp hd p hp)
    simp [hndvd]

/-- The multiblock lower polynomial formed from even upper polynomials and
one error layer from each block. -/
noncomputable def multiPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (q x : ℕ) : ℝ :=
  (∏ i, blockPoint (blocks i) (q+1) x) -
    ∑ i, layerPoint (blocks i) (q+1) x *
      ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q+1) x

/-- Pointwise lower sieve: at an uncovered point it equals one; at any hit
it is nonpositive.  Blocks need not be disjoint for this inequality. -/
theorem multiPoint_le_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (hprime : ∀ i p, p ∈ blocks i → p.Prime)
    (q x : ℕ) (hq : Odd q) :
    multiPoint blocks q x ≤ if ∀ i p, p ∈ blocks i → ¬p ∣ x then 1 else 0 := by
  classical
  have hu (i : ι) : 0 ≤ blockPoint (blocks i) (q+1) x :=
    blockPoint_nonneg _ (hprime i) _ _ hq.add_one
  have he (i : ι) : 0 ≤ layerPoint (blocks i) (q+1) x := layerPoint_nonneg _ _ _
  by_cases hno : ∀ i p, p ∈ blocks i → ¬p ∣ x
  · simp only [if_pos hno]
    have hqpos : 0 < q+1 := by omega
    have hs (i : ι) := blockPoint_nohit (blocks i) (hprime i) (q+1) x hqpos (hno i)
    unfold multiPoint
    simp only [fun i ↦ (hs i).1, fun i ↦ (hs i).2, Finset.prod_const_one,
      zero_mul, Finset.sum_const_zero, sub_zero, le_refl]
  · simp only [if_neg hno]
    push Not at hno
    obtain ⟨i, p, hp, hd⟩ := hno
    have hi : blockPoint (blocks i) (q+1) x ≤ layerPoint (blocks i) (q+1) x :=
      blockPoint_le_layer_of_hit _ (hprime i) q x hq ⟨p, hp, hd⟩
    have hprod0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q+1) x :=
      Finset.prod_nonneg (by intro j hj; exact hu j)
    have hle := mul_le_mul_of_nonneg_right hi hprod0
    have hsum : layerPoint (blocks i) (q+1) x *
        (∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q+1) x) ≤
        ∑ i, layerPoint (blocks i) (q+1) x *
          ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q+1) x := by
      apply Finset.single_le_sum (s := Finset.univ) _ (Finset.mem_univ i)
      intro j hj
      exact mul_nonneg (he j) (Finset.prod_nonneg (by intro t ht; exact hu t))
    have hident := Finset.mul_prod_erase Finset.univ
      (fun j ↦ blockPoint (blocks j) (q+1) x) (Finset.mem_univ i)
    unfold multiPoint
    linarith

end Erdos970Multiscale
