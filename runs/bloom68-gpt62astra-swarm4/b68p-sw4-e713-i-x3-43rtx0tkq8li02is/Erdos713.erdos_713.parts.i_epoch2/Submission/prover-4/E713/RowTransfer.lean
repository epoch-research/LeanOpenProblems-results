import Submission.E713.RowAverage

/-! Comparing a pushforward under a nearly bijective column with the uniform law.
The two possible discrepancies are missing outputs and repeated inputs. The same
estimates apply to a decoder (an arbitrary section on the image). -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin.RowRounding
noncomputable section
variable {A D : Type*} [Fintype A] [Fintype D] [Nonempty A] [Nonempty D]

def imSize (f : A → D) : ℝ := (univ.image f).card

def extra (f : A → D) : ℝ := (sz A - imSize f) / sz A

def missing (f : A → D) : ℝ := (sz D - imSize f) / sz D

/-- Comparing a row sample to a uniform output. No flatness assumed on the
uncovered part; pay for repeated inputs at their full cost. -/
theorem sample_upper (f : A → D) (F : D → ℝ) (hn : ∀ y, 0 ≤ F y) (ho : ∀ y, F y ≤ 1)
    (hs : sz D ≤ 2 * sz A) : av (fun a => F (f a)) ≤ 2 * av F + extra f := by
  have hcomp := sum_image_le_of_nonneg (s := univ) (g := f) (f := fun y => 1 - F y)
    (fun y _ => sub_nonneg.mpr (ho y))
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f))
    (f := F) (fun y _ _ => hn y)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, card_univ] at hcomp
  have hsum : ∑ a, F (f a) ≤ (∑ y, F y) + (sz A - imSize f) := by
    unfold imSize sz at *
    linarith only [hcomp, hsub]
  calc
    av (fun a => F (f a)) ≤ ((∑ y, F y) + (sz A - imSize f)) / sz A :=
      div_le_div_of_nonneg_right hsum (sz_pos A).le
    _ = (av F * sz D) / sz A + extra f := by rw [av_times, add_div]; rfl
    _ ≤ 2 * av F + extra f := by
      apply add_le_add_left
      apply (div_le_iff₀ (sz_pos A)).mpr
      linarith only [mul_le_mul_of_nonneg_left hs (av_nonneg hn)]

/-- Comparing a uniform output to a row sample, paying for all missing outputs. -/
theorem sample_lower (f : A → D) (F : D → ℝ) (hn : ∀ y, 0 ≤ F y) (ho : ∀ y, F y ≤ 1)
    (hs : sz A ≤ 2 * sz D) : av F ≤ 2 * av (fun a => F (f a)) + missing f := by
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f))
    (f := fun y => 1 - F y) (fun y _ _ => sub_nonneg.mpr (ho y))
  have hcomp := sum_image_le_of_nonneg (s := univ) (g := f) (f := F) (fun y _ => hn y)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, card_univ] at hsub
  have hsum : ∑ y, F y ≤ (∑ a, F (f a)) + (sz D - imSize f) := by
    unfold imSize sz
    linarith only [hcomp, hsub]
  calc
    av F ≤ ((∑ a, F (f a)) + (sz D - imSize f)) / sz D :=
      div_le_div_of_nonneg_right hsum (sz_pos D).le
    _ = (av (fun a => F (f a)) * sz A) / sz D + missing f := by rw [av_times, add_div]; rfl
    _ ≤ 2 * av (fun a => F (f a)) + missing f := by
      apply add_le_add_left
      apply (div_le_iff₀ (sz_pos D)).mpr
      linarith only [mul_le_mul_of_nonneg_left hs (av_nonneg (fun a => hn (f a)))]

/-- A decoder that chooses any preimage on the image of `f`. -/
def decode (f : A → D) : D → A := Function.invFun f

omit [Fintype D] [Nonempty D] in
theorem decode_eq (f : A → D) {y : D} (h : y ∈ univ.image f) : f (decode f y) = y := by
  obtain ⟨a,_,ha⟩ := mem_image.mp h
  exact Function.invFun_eq ⟨a,ha⟩

omit [Nonempty D] in
theorem decode_fail (f : A → D) : av (fun y => disc y (f (decode f y))) = missing f := by
  have heq : univ.filter (fun y : D => y ≠ f (decode f y)) = (univ.image f)ᶜ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_compl]
    constructor
    · intro hn h; exact hn (decode_eq f h).symm
    · intro hn he; exact hn (mem_image.mpr ⟨_, mem_univ _, he.symm⟩)
  simp only [av, disc, sum_boole, heq, card_compl, Nat.cast_sub (card_le_univ _), imSize,
    missing, sz]

/-- Decoding a uniform output is dominated by a uniform row plus the missing mass. -/
theorem decode_upper (f : A → D) (F : A → ℝ) (hn : ∀ a, 0 ≤ F a) (ho : ∀ a, F a ≤ 1)
    (hs : sz A ≤ 2 * sz D) : av (fun y => F (decode f y)) ≤ 2 * av F + missing f := by
  have hh : imSize f ≤ imSize (decode f) := by
    unfold imSize
    exact_mod_cast card_le_card_of_injOn (s := univ.image f) (t := univ.image (decode f))
      (decode f) (fun y _ => mem_image_of_mem _ (mem_univ y)) (by
        intro y hy z hz he
        exact (decode_eq f hy).symm.trans ((congrArg f he).trans (decode_eq f hz)))
  exact (sample_upper (decode f) F hn ho hs).trans (add_le_add_right
    (div_le_div_of_nonneg_right (sub_le_sub_left hh _) (sz_pos D).le) _)

end
end E713.Latin.RowRounding
