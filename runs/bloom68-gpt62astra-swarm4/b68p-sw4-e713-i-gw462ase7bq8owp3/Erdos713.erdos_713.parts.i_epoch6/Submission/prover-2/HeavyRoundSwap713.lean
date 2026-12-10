import Submission.HeavyRoundBlocks713

/-! Endpoint swapping with independent choices from each of two finite parts.
We clear the denominators: the left side of `swap_bound` counts an ordered
present flag followed by an independently chosen missing flag. -/
namespace HeavyTag713.Rounding
open Finset SimpleGraph
open scoped Classical symmDiff
variable {V C : Type*}

noncomputable def flip (G : SimpleGraph V) (x z y : V) := |flag G x y - flag G z y|
noncomputable def variation (G : SimpleGraph V) (A B : Finset V) :=
  box A A fun x z => ∑ y ∈ B, flip G x z y

/-- The physical distance does not depend on the deciders used by a client. -/
theorem neighDiff_eq_ncard [DecidableEq V] (G : SimpleGraph V) (x z : V)
    [Fintype (G.neighborSet x)] [Fintype (G.neighborSet z)] :
    (G.neighborFinset x ∆ G.neighborFinset z).card = (G.neighborSet x ∆ G.neighborSet z).ncard := by
  rw [← Set.ncard_coe_finset,coe_symmDiff,G.coe_neighborFinset,G.coe_neighborFinset]

theorem flip_sum [Fintype V] (G : SimpleGraph V) (x z : V) :
    (∑ y, flip G x z y) = ((G.neighborFinset x ∆ G.neighborFinset z).card : ℝ) := by
  rw [← Core.sum_bit_mem, Nat.cast_sum]
  apply sum_congr rfl; intro y _
  by_cases hx : G.Adj x y <;> by_cases hz : G.Adj z y <;>
    simp [flip,flag,Core.bit,mem_symmDiff,mem_neighborFinset,hx,hz]

theorem variation_nonneg (G : SimpleGraph V) (A B : Finset V) : 0 ≤ variation G A B :=
  box_nonneg A A fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

private theorem change_ends (G : SimpleGraph V) (x y z t : V) :
    flag G x y*(1-flag G z t) ≤ flip G x z y + flip G y t z := by
  unfold flip
  rw [flag_comm G y z,flag_comm G t z]
  apply le_trans _ (abs_sub_le (flag G x y) (flag G z y) (flag G z t))
  by_cases h : G.Adj x y <;> by_cases g : G.Adj z t <;> simp [flag,Core.bit,h,g]

private theorem quad_left (G : SimpleGraph V) (A B : Finset V) :
    box A B (fun x y => box A B fun z _ => flip G x z y) = B.card*variation G A B := by
  simp only [box,variation,sum_const,nsmul_eq_mul,← mul_sum]
  congr 1; exact sum_congr rfl fun _ _ => sum_comm

private theorem quad_right (G : SimpleGraph V) (A B : Finset V) :
    box A B (fun _ y => box A B fun z t => flip G y t z) = A.card*variation G B A := by
  simp only [box,variation,sum_const,nsmul_eq_mul]
  congr 1; exact sum_congr rfl fun _ _ => sum_comm

theorem swap_bound (G : SimpleGraph V) (A B : Finset V) :
    block G A B*(A.card*(B.card:ℝ)-block G A B) ≤
      B.card*variation G A B + A.card*variation G B A := calc
  _ = box A B (fun x y => box A B fun z t => flag G x y*(1-flag G z t)) := by
    simp only [box_mul_left,box_sub,box_const,mul_one,box_mul_right,block]
  _ ≤ box A B (fun x y => box A B fun z t => flip G x z y + flip G y t z) :=
    box_mono A B fun x _ y _ => box_mono A B fun z _ t _ => change_ends G x y z t
  _ = _ := by simp only [box_add,quad_left,quad_right]

/-- Loss in one sparse rectangle on the natural `s` scale. -/
theorem sparse_block (G : SimpleGraph V) (A B : Finset V) {s τ : ℝ} (hs : 0 < s) (ht : 0 < τ)
    (ha : s/2 ≤ A.card) (hb : s/2 ≤ B.card) (hA : (A.card:ℝ) ≤ 2*s) (hB : (B.card:ℝ) ≤ 2*s)
    (he : block G A B ≤ (1-τ)*A.card*B.card) :
    block G A B ≤ (8/(τ*s))*(variation G A B + variation G B A) := by
  have low := mul_le_mul ha hb (by positivity) (Nat.cast_nonneg _)
  have gap : τ*(s/2*(s/2)) ≤ A.card*(B.card:ℝ)-block G A B := by
    exact (mul_le_mul_of_nonneg_left low ht.le).trans (by linarith only [he])
  have b := (mul_le_mul_of_nonneg_left gap (block_nonneg G A B)).trans (swap_bound G A B)
  have u := add_le_add (mul_le_mul_of_nonneg_right hB (variation_nonneg G A B))
    (mul_le_mul_of_nonneg_right hA (variation_nonneg G B A))
  have l : τ*s*block G A B ≤ 8*(variation G A B+variation G B A) :=
    (mul_le_mul_iff_of_pos_left hs).mp (by nlinarith only [b.trans u])
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos ht hs)]; linarith only [l]

/-- Fubini for sums of rectangles. -/
theorem box_sum {X Y I : Type*} (A : Finset X) (B : Finset Y) (T : Finset I) (f : I → X → Y → ℝ) :
    box A B (fun x y => ∑ i ∈ T, f i x y) = ∑ i ∈ T, box A B (f i) := by
  unfold box
  conv_lhs => arg 2; intro x; rw [sum_comm]
  exact sum_comm

theorem variation_budget [Fintype V] [Fintype C] (G : SimpleGraph V) (P : C → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hc : ∀ i, ((P i).card : ℝ) ≤ a)
    (hclose : ∀ i, ∀ x ∈ P i, ∀ z ∈ P i, ((G.neighborFinset x ∆ G.neighborFinset z).card:ℝ) ≤ w) :
    (∑ i, ∑ j, variation G (P i) (P j)) ≤ a*w*Fintype.card V := by
  have row (i : C) : (∑ j, variation G (P i) (P j)) ≤ a*w*(P i).card := calc
    _ = box (P i) (P i) (fun x z => ∑ j, ∑ y ∈ P j, flip G x z y) := (box_sum ..).symm
    _ ≤ box (P i) (P i) (fun _ _ => w) := box_mono _ _ fun x hx z hz =>
      (sum_parts_le P hd (flip G x z) (fun _ => abs_nonneg _)).trans ((flip_sum ..).le.trans (hclose i x hx z hz))
    _ ≤ _ := by rw [box_const]; nlinarith only [mul_le_mul_of_nonneg_right (hc i) (mul_nonneg (Nat.cast_nonneg (P i).card) hw)]
  calc
    _ ≤ ∑ i, a*w*(P i).card := sum_le_sum fun i _ => row i
    _ = a*w*(univ.biUnion P).card := by rw [← mul_sum,sum_sizes P hd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ (univ.biUnion P)) (mul_nonneg ha hw)

end HeavyTag713.Rounding
