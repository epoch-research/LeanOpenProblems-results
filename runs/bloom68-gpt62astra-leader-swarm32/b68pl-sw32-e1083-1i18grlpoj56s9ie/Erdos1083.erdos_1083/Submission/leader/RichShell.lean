import Submission.AnchorCount

/-! # Counting a finite set using bisectors of points on a rich shell

If `Y` contains at least twice as many representatives as there are values of a test,
most of the collisions of the test occur off its diagonal. Uniform bounds on the number
of tests agreeing at each pair of distinct representatives therefore bound the entire test set.
The Euclidean and spherical specializations express these agreements using orthogonal
hyperplanes in direction space.
-/

namespace Erdos1083.RichShell

open scoped Finset RealInnerProductSpace
open Finset Classical

variable {X Y C : Type*}

/-- Ordered off-diagonal collisions of a function on a finite set. -/
noncomputable def offCollisions (s : Finset Y) (f : Y → C) : ℕ :=
  #{p ∈ s.offDiag | f p.1 = f p.2}

private lemma collisions_decomp (s : Finset Y) (f : Y → C) :
    AnchorCount.collisions s f = #s + offCollisions s f := by
  classical
  unfold AnchorCount.collisions offCollisions
  rw [← diag_union_offDiag s, filter_union]
  have h : s.diag.filter (fun p => f p.1 = f p.2) = s.diag :=
    filter_true_of_mem (fun _ hp => congrArg f (mem_diag.mp hp).2)
  rw [h, card_union_of_disjoint (s.disjoint_diag_offDiag.mono_right (filter_subset _ _))]
  simp

/-- A tester using at most `#A` labels on at least `2*#A` sites has many off-diagonal collisions. -/
theorem card_sq_le_two_mul_offCollisions {s : Finset Y} {f : Y → C} {A : Finset C}
    (hf : ∀ y ∈ s, f y ∈ A) (hA : 2 * #A ≤ #s) :
    #s ^ 2 ≤ 2 * #A * offCollisions s f := by
  have h := AnchorCount.card_sq_le_mul_collisions hf
  rw [collisions_decomp] at h
  nlinarith [Nat.mul_le_mul_left (#s) hA]

/-- Double count ordered triples consisting of one tester and two *distinct* sites with
coincident labels. The test palette is common to all testers but may be replaced by an
arbitrary larger finite palette. -/
theorem card_le_of_bounded_agreements {T : Finset X} {s : Finset Y} {A : Finset C}
    {f : X → Y → C} {K : ℕ} (hs : s.Nonempty) (hA : 2 * #A ≤ #s)
    (hf : ∀ x ∈ T, ∀ y ∈ s, f x y ∈ A)
    (hag : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → #{x ∈ T | f x y = f x z} ≤ K) :
    #T ≤ 2 * #A * K := by
  classical
  have hu : ∑ x ∈ T, offCollisions s (f x) ≤ #s ^ 2 * K := calc
    _ = ∑ yz ∈ s.offDiag, #{x ∈ T | f x yz.1 = f x yz.2} := by
      simp only [offCollisions, card_filter, Finset.sum_comm (s := T)]
    _ ≤ ∑ _ ∈ s.offDiag, K := Finset.sum_le_sum (fun yz hyz => by
      obtain ⟨hy,hz,hne⟩ := mem_offDiag.mp hyz
      exact hag _ hy _ hz hne)
    _ ≤ #s ^ 2 * K := by simp only [sum_const, nsmul_eq_mul, offDiag_card, sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hd : #T * #s^2 ≤ (2 * #A * K) * #s^2 := calc
    _ = ∑ _ ∈ T, #s ^ 2 := by simp
    _ ≤ ∑ x ∈ T, 2 * #A * offCollisions s (f x) :=
      Finset.sum_le_sum (fun x hx => card_sq_le_two_mul_offCollisions (hf x hx) hA)
    _ = 2 * #A * ∑ x ∈ T, offCollisions s (f x) := (Finset.mul_sum ..).symm
    _ ≤ 2 * #A * (#s ^ 2 * K) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hd (pow_pos (card_pos.mpr hs) 2)

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two Euclidean sites on one distance shell of `p` are equidistant from `x` precisely when
the displacement from `p` to `x` is perpendicular to the difference of the sites. -/
theorem equidistant_iff_inner_eq_zero {p x y z : E} (hp : dist p y = dist p z) :
    dist x y = dist x z ↔ ⟪x - p, y - z⟫ = 0 := by
  have hp' := congrArg (fun r : ℝ => r^2) hp
  simp only [dist_eq_norm, norm_sub_sq_real] at hp'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, norm_sub_sq_real,
    norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right]
  constructor <;> intro h <;> linarith


end Inner
end Erdos1083.RichShell
