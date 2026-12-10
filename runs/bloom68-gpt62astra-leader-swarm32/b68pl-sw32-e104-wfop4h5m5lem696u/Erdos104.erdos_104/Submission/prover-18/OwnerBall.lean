import FormalConjecturesUtil

/-!
# Marked pairs lying in an owner's own collision class

A site can be an owner at several thresholds of several valuations. At each threshold
there is a partition into balls in the second coordinate. We count marked ordered
pairs lying in the same ball with the first site an owner. Only the codegree, the
sum and maximum of the owner counts, and the pairwise collision energy are used.
-/

noncomputable section
namespace Erdos104.OwnerBall

open Finset

variable {I L T : Type*} [Fintype I] [Fintype L] [DecidableEq T]

/-- The class of `i` in the partition tagged by `f`. -/
def block (f : I → T) (i : I) : Finset I := univ.filter (fun j => f j = f i)

/-- The number of *other* sites in the class of `i`. -/
def otherCount (f : I → T) (i : I) : ℕ := (block f i).card - 1

private lemma count_sq_le (f : I → T) (i : I) :
    otherCount f i ^ 2 ≤ ∑ j, otherCount f j := by
  classical
  have he : ∀ j ∈ block f i, otherCount f j = otherCount f i := by
    intro j hj
    have ht : f j = f i := (mem_filter.mp hj).2
    simp only [otherCount, block, ht]
  calc
    _ = otherCount f i * otherCount f i := sq _
    _ ≤ (block f i).card * otherCount f i :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = ∑ j ∈ block f i, otherCount f j := by
      simp_rw [sum_congr rfl he]
      simp
    _ ≤ ∑ j, otherCount f j := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

private lemma row_bound (f : I → T) (i : I) (w : I → ℕ) (K : ℕ)
    (hc : ∀ j, w j ≤ K) (hs : ∀ j, 0 < w j → j ≠ i ∧ f j = f i) :
    ∑ j, w j ≤ K * otherCount f i := by
  classical
  let S := (block f i).erase i
  have hi : i ∈ block f i := by simp [block]
  have hc' : ∀ j : I, w j ≤ (if j ∈ S then K else 0) := by
    intro j
    split_ifs with h
    · exact hc j
    · by_contra! he
      obtain ⟨h₁,h₂⟩ := hs j he
      exact h (by simp [S, block, h₁, h₂])
  calc
    _ ≤ ∑ j, if j ∈ S then K else 0 := sum_le_sum (fun j _ => hc' j)
    _ = K * otherCount f i := by
      rw [← sum_filter]
      have hS : univ.filter (fun j => j ∈ S) = S := by ext; simp
      rw [hS, sum_const, nsmul_eq_mul]
      rw [show S.card = otherCount f i from card_erase_of_mem hi, Nat.mul_comm]; simp

/-- Sharp coarse collision cost. The `weight` can count actual centers, with at
most `K` choices per ordered site pair at each layer. `M` bounds only the number
of owners at one layer; unrelated sites in the same ball can be arbitrarily numerous. -/
theorem concentration (f : L → I → T) (owners : L → Finset I)
    (weight : L → I → I → ℕ) (K M : ℕ) (hM : ∀ l, (owners l).card ≤ M)
    (hcap : ∀ l i j, weight l i j ≤ K)
    (hc : ∀ l i j, 0 < weight l i j → i ∈ owners l ∧ j ≠ i ∧ f l j = f l i) :
    (∑ l, ∑ i, ∑ j, weight l i j) ^ 2 ≤
      K^2 * M * (∑ l, (owners l).card) * ∑ l, ∑ i, otherCount (f l) i := by
  classical
  let D := fun l => univ.sup (otherCount (f l))
  have hD : ∀ l, D l ^ 2 ≤ ∑ i, otherCount (f l) i := by
    intro l
    by_cases he : (univ : Finset I).Nonempty
    · obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup univ he (otherCount (f l))
      simpa only [D, h] using count_sq_le (f l) i
    · have h : (univ : Finset I) = ∅ := not_nonempty_iff_eq_empty.mp he
      simp [h, D]
  have hrow : ∀ l, (∑ i, ∑ j, weight l i j) ≤ K * (owners l).card * D l := by
    intro l
    calc
      _ = ∑ i ∈ owners l, ∑ j, weight l i j := by
        apply (sum_subset (subset_univ _) ?_).symm
        intro i _ hn
        apply sum_eq_zero
        intro j _
        by_contra! hh
        exact hn (hc l i j (Nat.pos_of_ne_zero hh)).1
      _ ≤ ∑ _i ∈ owners l, K * D l := by
        apply sum_le_sum
        intro i hi
        exact (row_bound (f l) i _ K (hcap l i) (fun j h => (hc l i j h).2)).trans
          (Nat.mul_le_mul_left _ (le_sup (f := otherCount (f l)) (mem_univ i)))
      _ = K * (owners l).card * D l := by simp; ring
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset L)
      (f := fun l => (owners l).card) (g := fun l => K^2 * M * ∑ i, otherCount (f l) i)
      (r := fun l => ∑ i, ∑ j, weight l i j) (fun _ _ => Nat.zero_le _)
      (fun _ _ => Nat.zero_le _) (fun l _ => calc
        _ ≤ (K * (owners l).card * D l)^2 := Nat.pow_le_pow_left (hrow l) _
        _ = (owners l).card * (K^2 * (owners l).card * D l^2) := by ring
        _ ≤ (owners l).card * (K^2 * M * ∑ i, otherCount (f l) i) := by
          gcongr <;> first | exact hM l | exact hD l)
  calc
    _ ≤ _ := hcs
    _ = _ := by rw [← mul_sum]; ring

private lemma otherCount_sum (f : I → T) (i : I) [DecidableEq I] :
    otherCount f i = ∑ j, if j ≠ i ∧ f j = f i then 1 else 0 := by
  rw [← card_filter]
  have he : univ.filter (fun j => j ≠ i ∧ f j = f i) = (block f i).erase i := by
    ext
    simp [block]
  have hi : i ∈ block f i := by simp [block]
  rw [he, card_erase_of_mem hi]
  rfl

/-- If each off-diagonal pair agrees for at most `H` layers, the total energy
is at most `n*(n-1)*H`. The layer count itself can be arbitrarily large. -/
theorem agreement_energy [DecidableEq I] (f : L → I → T) (H : ℕ)
    (h : ∀ i j : I, j ≠ i → (univ.filter (fun l => f l j = f l i)).card ≤ H) :
    (∑ l, ∑ i, otherCount (f l) i) ≤ Fintype.card I * (Fintype.card I - 1) * H := by
  classical
  calc
    _ = ∑ i, ∑ j, ∑ l, if j ≠ i ∧ f l j = f l i then 1 else 0 := by
      simp_rw [otherCount_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ ∑ i : I, ∑ j : I, if j ≠ i then H else 0 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases ne : j = i
      · simp [ne]
      · simp only [if_pos ne, and_iff_right ne]; rw [← card_filter]; exact h i j ne
    _ = _ := by
      have hrow (i : I) : (∑ j : I, if j ≠ i then H else 0) = (Fintype.card I-1)*H := by
        rw [← sum_filter]
        have hS : univ.filter (fun j : I => j ≠ i) = univ.erase i := by ext; simp
        rw [hS, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ]
        simp
      simp_rw [hrow]
      simp [mul_assoc]

/-- Two large poles at the same split unit center give two close ordinates: both
are the sum of the center ordinate and an inverse spoke of high valuation. -/
theorem reciprocal_collision {K Γ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ]
    (v : AddValuation K Γ) (t : Γ) {x x' y y' X Y : K}
    (he : (x-X)*(y-Y)=1) (he' : (x'-X)*(y'-Y)=1)
    (hx : t ≤ -v (x-X)) (hx' : t ≤ -v (x'-X)) : t ≤ v (y-y') := by
  have hy : t ≤ v (y-Y) := by rwa [← inv_eq_of_mul_eq_one_right he, v.map_inv]
  have hy' : t ≤ v (y'-Y) := by rwa [← inv_eq_of_mul_eq_one_right he', v.map_inv]
  have hsub : min (v (y-Y)) (v (y'-Y)) ≤ v ((y-Y)-(y'-Y)) :=
    v.toValuation.map_sub _ _
  exact (le_min hy hy').trans (by simpa only [sub_sub_sub_cancel_right] using hsub)

end Erdos104.OwnerBall
