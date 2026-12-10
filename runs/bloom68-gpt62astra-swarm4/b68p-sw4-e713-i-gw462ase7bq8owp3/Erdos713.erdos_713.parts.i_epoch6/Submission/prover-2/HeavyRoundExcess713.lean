import Submission.HeavyRoundSwap713

/-! Common-neighbor averaging for pairs of class rectangles. This proof
charges excess to the full ordered physical first absolute moment, without a
pointwise codegree cap, a regularity assumption or a C₄-removal argument. -/
namespace HeavyTag713.Rounding
open SimpleGraph Finset
open scoped Classical
variable {V C : Type*}

theorem cn_eq_flag_sum [Fintype V] (G : SimpleGraph V) (x z : V) :
    (cn G x z : ℝ) = ∑ w, flag G x w * flag G z w := by
  rw [cn,← Core.sum_bit_mem,Nat.cast_sum]
  simp only [mem_inter,mem_neighborFinset,Core.bit_and,Nat.cast_mul,flag]

/-- Adapter to mathlib's set-valued `commonNeighbors`. -/
theorem cn_eq_ncard [Fintype V] (G : SimpleGraph V) (x z : V) : cn G x z = (G.commonNeighbors x z).ncard := by
  rw [cn,← Set.ncard_coe_finset,coe_inter,G.coe_neighborFinset,G.coe_neighborFinset]; rfl

private theorem both_flags (G : SimpleGraph V) (x z w : V) :
    flag G x w + flag G z w - 1 ≤ flag G x w * flag G z w := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr (flag_le_one G x w)) (sub_nonneg.mpr (flag_le_one G z w))]

private theorem box_first (A B : Finset V) (f : V → ℝ) :
    box A B (fun x _ => f x) = B.card * ∑ x ∈ A, f x := by simp [box,mul_sum]

private theorem box_second (A B : Finset V) (f : V → ℝ) :
    box A B (fun _ z => f z) = A.card * ∑ z ∈ B, f z := by simp [box]

/-- A common class contributes at least `(1-2τ)|A||B||W|` physical
wedges. This is `uv ≥ u+v-1` with all normalizing cardinalities cleared. -/
theorem dense_slice (G : SimpleGraph V) (A B W : Finset V) {τ : ℝ}
    (hA : (1-τ)*A.card*W.card ≤ block G A W) (hB : (1-τ)*B.card*W.card ≤ block G B W) :
    (1-2*τ)*W.card*(A.card*(B.card:ℝ)) ≤
      box A B (fun x z => ∑ w ∈ W, flag G x w * flag G z w) := by
  have eqA : (∑ w ∈ W, ∑ x ∈ A, flag G x w) = block G A W := sum_comm
  have eqB : (∑ w ∈ W, ∑ z ∈ B, flag G z w) = block G B W := sum_comm
  calc
    _ ≤ B.card*block G A W + A.card*block G B W - W.card*(A.card*(B.card:ℝ)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg B.card),
        mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg A.card)]
    _ = ∑ w ∈ W, box A B (fun x z => flag G x w + flag G z w - 1) := by
      simp only [box_sub,box_add,box_first,box_second,mul_one,sum_sub_distrib,sum_add_distrib,
        ← mul_sum,sum_const,nsmul_eq_mul,eqA,eqB]
      ring
    _ ≤ ∑ w ∈ W, box A B (fun x z => flag G x w * flag G z w) :=
      sum_le_sum fun w _ => box_mono A B fun x _ z _ => both_flags G x z w
    _ = _ := (box_sum ..).symm

/-- Summing over the actual common classes; even if there are uncovered
vertices outside the union this gives a lower bound. Works on the diagonal too. -/
theorem common_block_lower [Fintype V] [Fintype C] (G : SimpleGraph V) (P : C → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {τ u : ℝ}
    (hu : ∀ k, u ≤ (1-2*τ)*(P k).card) (i j : C) :
    u*((P i).card*((P j).card:ℝ))*cn (denseQuotient G P τ) i j ≤
      box (P i) (P j) (fun x z => (cn G x z : ℝ)) := by
  let Q := denseQuotient G P τ
  let W := Q.neighborFinset i ∩ Q.neighborFinset j
  let A := P i
  let B := P j
  have cell (k : C) (hk : k ∈ W) :
      u*(A.card*(B.card:ℝ)) ≤ box A B (fun x z => ∑ w ∈ P k, flag G x w * flag G z w) := by
    obtain ⟨hi,hj⟩ := mem_inter.mp hk
    have ei := (Q.mem_neighborFinset _ _).mp hi
    have ej := (Q.mem_neighborFinset _ _).mp hj
    exact (mul_le_mul_of_nonneg_right (hu k) (by positivity)).trans (dense_slice G A B (P k) ei.2 ej.2)
  calc
    _ = ∑ _ ∈ W, u*(A.card*(B.card:ℝ)) := by simp [W,cn,Q,A,B,mul_comm]
    _ ≤ ∑ k ∈ W, box A B (fun x z => ∑ w ∈ P k, flag G x w * flag G z w) := sum_le_sum cell
    _ = box A B (fun x z => ∑ k ∈ W, ∑ w ∈ P k, flag G x w * flag G z w) := (box_sum ..).symm
    _ ≤ _ := by
      apply box_mono A B; intro x _ z _
      rw [cn_eq_flag_sum]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ W) fun k _ _ =>
        sum_nonneg fun w _ => mul_nonneg (flag_nonneg G x w) (flag_nonneg G z w)).trans
          (sum_parts_le P hd _ fun w => mul_nonneg (flag_nonneg G x w) (flag_nonneg G z w))

private theorem excess_cell [Fintype V] (G : SimpleGraph V) (A B : Finset V) {s : ℝ}
    (hs : 0 ≤ s) (ha : s/2 ≤ A.card) (hb : s/2 ≤ B.card) (b : ℕ)
    (hc : (3/4)*s*(A.card*(B.card:ℝ))*b ≤ box A B (fun x z => (cn G x z : ℝ))) :
    s^3/8*((b-1 : ℕ):ℝ) ≤ box A B (fun x z => |(cn G x z : ℝ)-s|) := by
  by_cases small : b ≤ 1
  · rw [Nat.sub_eq_zero_of_le small,Nat.cast_zero,mul_zero]; exact box_nonneg A B fun _ _ => abs_nonneg _
  have big : 2 ≤ (b:ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
  have t := box_mono A B (f := fun x z => (cn G x z:ℝ)-s) (g := fun x z => |(cn G x z:ℝ)-s|)
    (fun _ _ _ _ => le_abs_self _)
  rw [box_sub,box_const] at t
  have cut : s/2*((b:ℝ)-1) ≤ (3/4)*s*b-s := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr big)]
  have area := mul_le_mul ha hb (show 0 ≤ s/2 by positivity) (Nat.cast_nonneg A.card)
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
  calc
    _ = (s/2*(s/2))*(s/2*((b:ℝ)-1)) := by ring
    _ ≤ A.card*(B.card:ℝ)*((3/4)*s*b-s) := mul_le_mul area cut (mul_nonneg (by positivity) (by linarith)) (by positivity)
    _ ≤ _ := by linarith only [hc,t]

/-- The unnormalized `T₁` of the quotient, with **Nat** truncated subtraction
before summing. Both orientations are counted and the diagonal is excluded. -/
noncomputable def offExcess [Fintype C] (Q : SimpleGraph C) : ℕ :=
  ∑ i, ∑ j, if i ≠ j then cn Q i j - 1 else 0

/-- Rows indexed by the erased universe, independent of the equality decider. -/
theorem offExcess_eq_erase [Fintype C] [DecidableEq C] (Q : SimpleGraph C) :
    offExcess Q = ∑ i, ∑ j ∈ univ.erase i, (cn Q i j - 1) := by
  unfold offExcess
  apply sum_congr rfl; intro i _
  let f (j : C) := if i ≠ j then cn Q i j-1 else 0
  calc
    _ = ∑ j, f j := sum_congr rfl fun j _ => by
      by_cases e : i ≠ j
      · simp only [f,if_pos e]
      · simp only [f,if_neg e]
    _ = ∑ j ∈ univ.erase i, f j := (sum_erase (s := univ) (a := i) (f := f) (by simp [f])).symm
    _ = _ := sum_congr rfl fun j hj => if_pos (mem_erase.mp hj).1.symm

theorem offExcess_mono [Fintype C] {Q R : SimpleGraph C} (hle : R ≤ Q) : offExcess R ≤ offExcess Q := by
  apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
  by_cases h : i ≠ j
  · simp only [if_pos h]; apply Nat.sub_le_sub_right; apply card_le_card
    intro w hw; simp only [mem_inter,mem_neighborFinset] at hw ⊢; exact ⟨hle hw.1,hle hw.2⟩
  · simp only [if_neg h,le_refl]

theorem dense_excess_account [Fintype V] [Fintype C] (G : SimpleGraph V) (P : C → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {s τ : ℝ} (hs : 0 ≤ s)
    (ha : ∀ i, s/2 ≤ (P i).card) (hw : ∀ i, (3/4)*s ≤ (1-2*τ)*(P i).card) :
    s^3/8*(offExcess (denseQuotient G P τ):ℝ) ≤ ∑ x, ∑ z, |(cn G x z:ℝ)-s| := by
  let Q := denseQuotient G P τ
  have cell (i j : C) : s^3/8*((if i ≠ j then cn Q i j - 1 else 0 : ℕ):ℝ) ≤
      box (P i) (P j) (fun x z => |(cn G x z:ℝ)-s|) := by
    by_cases hij : i ≠ j
    · rw [if_pos hij]; exact excess_cell G _ _ hs (ha i) (ha j) _ (common_block_lower G P hd hw i j)
    · rw [if_neg hij,Nat.cast_zero,mul_zero]; exact box_nonneg _ _ fun _ _ => abs_nonneg _
  have h := sum_le_sum (s := (univ : Finset C)) fun i _ => sum_le_sum (s := univ) fun j _ => cell i j
  simp only [← mul_sum,← Nat.cast_sum] at h
  exact h.trans (box_parts_le P hd _ fun _ _ => abs_nonneg _)

end HeavyTag713.Rounding
