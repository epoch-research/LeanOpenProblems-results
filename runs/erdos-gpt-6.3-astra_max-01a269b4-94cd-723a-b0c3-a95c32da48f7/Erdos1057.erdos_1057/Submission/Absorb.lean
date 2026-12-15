import Submission.Determinant

/-! # Absorbing a label on the first off-diagonal -/

namespace Erdos1057.Dispersion
open Finset

-- `(d,c), r` records two columns and the factor split from the first value.
abbrev Index := Pair × ℤ

def rowMatch (m q : ℤ) (i : Index) (z : Pair) : Prop :=
  m * i.1.1 = q * (i.2 * z.1) + 1 ∧ m * i.1.2 = q * z.2 + 1

instance (m q : ℤ) (i : Index) (z : Pair) : Decidable (rowMatch m q i z) := by
  unfold rowMatch; infer_instance

def firstLag (i : Index) (q : ℤ) := (i.1.2 - i.1.1) / q

def off (i : Index) (q : ℤ) : Prop :=
  i.1.1 ≠ i.1.2 ∧ q ∣ i.1.2 - i.1.1

instance (i : Index) (q : ℤ) : Decidable (off i q) := by unfold off; infer_instance

/-- The key contains `c*r`, not `c`. Except for its residue we no longer
need to condition the inner sum on the value of `r`. -/
def makeKey (i : Index) (q : ℤ) : Key :=
  ((i.1.1, i.1.2 * i.2), firstLag i q, i.2 % (firstLag i q))

lemma firstLag_ne_zero {i : Index} {q : ℤ} (h : off i q) : firstLag i q ≠ 0 := by
  have hd : q * firstLag i q = i.1.2 - i.1.1 := Int.mul_ediv_cancel' h.2
  intro he
  rw [he,mul_zero] at hd
  exact h.1 (sub_eq_zero.mp hd.symm).symm

private lemma remainder_test (x y r f : ℤ) : f ∣ y - r % f * x ↔ f ∣ y - r * x := by
  have h : f ∣ (y - r % f * x) - (y - r * x) := by
    refine ⟨(r / f)*x, ?_⟩
    linear_combination -x * Int.emod_add_mul_ediv r f
  exact dvd_iff_dvd_of_dvd_sub h

lemma rowMatch_iff {i : Index} {q m : ℤ} {z : Pair}
    (hq : q ≠ 0) (hne : i.1.1 ≠ i.1.2) :
    rowMatch m q i z ↔ off i q ∧ incident (makeKey i q) z ∧
      z.2 - i.2 * z.1 = firstLag i q * m := by
  rcases i with ⟨⟨d,c⟩,r⟩
  rcases z with ⟨x,y⟩
  simp only [makeKey,incident,rowMatch,firstLag,off,remainder_test]
  constructor
  · rintro ⟨hd,hc⟩
    have h : c - d = q * (d*y - c*r*x) := by
      linear_combination d * hc - c * hd
    have hf : (c-d)/q = d*y-c*r*x := by rw [h,Int.mul_ediv_cancel_left _ hq]
    have hm : y-r*x = (c-d)/q * m := by
      apply mul_left_cancel₀ hq
      rw [← mul_assoc,Int.mul_ediv_cancel' (show q ∣ c-d from ⟨_,h⟩)]
      linear_combination hd - hc
    exact ⟨⟨hne,⟨_,h⟩⟩,⟨hf.symm,⟨m,hm⟩⟩,hm⟩
  · rintro ⟨⟨_,hd⟩,⟨he,_⟩,hm⟩
    have hf : q * ((c-d)/q) = c-d := Int.mul_ediv_cancel' hd
    have hf0 : (c-d)/q ≠ 0 := by
      intro h
      rw [h,mul_zero] at hf
      exact hne (sub_eq_zero.mp hf.symm).symm
    constructor
    · apply mul_left_cancel₀ hf0
      linear_combination he - d * hm - r*x*hf
    · apply mul_left_cancel₀ hf0
      linear_combination he - c * hm - y*hf

lemma row_elimination (M : Finset ℤ) {i : Index} {q : ℤ} {z : Pair}
    (hq : q ≠ 0) (hne : i.1.1 ≠ i.1.2)
    (hm : ∀ m, rowMatch m q i z → m ∈ M) (b : ℝ) :
    (∑ m ∈ M, if rowMatch m q i z then b else 0) =
      if off i q ∧ incident (makeKey i q) z then b else 0 := by
  by_cases h : off i q ∧ incident (makeKey i q) z
  · obtain ⟨m,he⟩ : firstLag i q ∣ z.2 - i.2*z.1 :=
      (remainder_test z.1 z.2 i.2 (firstLag i q)).mp h.2.2
    have hmatch := (rowMatch_iff hq hne).mpr ⟨h.1,h.2,he⟩
    rw [if_pos h,sum_eq_single_of_mem m (hm m hmatch),if_pos hmatch]
    intro n _ hnm
    exact if_neg fun hn => hnm (mul_left_cancel₀ (firstLag_ne_zero h.1)
      (((rowMatch_iff hq hne).mp hn).2.2.symm.trans he))
  · rw [if_neg h]
    refine sum_eq_zero fun m _ => if_neg fun h' => h ?_
    exact ⟨((rowMatch_iff hq hne).mp h').1,((rowMatch_iff hq hne).mp h').2.1⟩

end Erdos1057.Dispersion
