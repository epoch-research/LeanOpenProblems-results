import Submission.SignalDef
import Submission.ZLiftSample
import Submission.ZLiftMoment

/-! # Lifting the sampled tests to a short list of certificates

Choose the sampler once, before seeing the translation. For each possible
sample modulus `d` keep all `d` possible translations of that sampled test.
`Lift.card_cert` bounds each certificate using the Fourier moment, and
`Lift.sample_hits` finds enough hits in one member of this fixed family.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip
open Real Finset Filter

/-- Even counting repetitions, there are at most `exp(T^13)^2` choices of
sample modulus and translation. -/
private theorem lift_family_card {T : ℝ} (hT : 2 ≤ T) (D : ℕ → ℕ → Finset (ℕ × ℕ)) :
    (((seg (exp (T^13))).biUnion fun d ↦ (range d).image (D d)).card:ℝ) ≤ exp (T^15) := by
  let R := exp (T^13)
  have hR : 0 ≤ R := exp_nonneg _
  have hseg : ((seg R).card:ℝ) ≤ R := by
    rw [seg, Nat.card_Ioc, Nat.sub_zero]
    exact Nat.floor_le hR
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ seg R, R := by
      refine sum_le_sum fun d hd ↦ ?_
      exact (Nat.cast_le.mpr (card_image_le.trans (card_range d).le)).trans (mem_seg.mp hd).2
    _ = ((seg R).card:ℝ) * R := by rw [sum_const, nsmul_eq_mul]
    _ ≤ R * R := mul_le_mul_of_nonneg_right hseg hR
    _ ≤ exp (T^15) := by
      dsimp only [R]
      rw [← exp_add, exp_le_exp, ← mul_two]
      have hT0 : 0 ≤ T := by linarith
      have h2 : 2 ≤ T^2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left h2 (show 0 ≤ T^13 by positivity)).trans_eq
        (pow_add T 13 2).symm

/-- Lifting uses only the three indicated inputs. In particular, neither the
samples nor the list of certificates are chosen in response to `u`. -/
theorem lifting (hs : Sampling) (hf : FDisc) (hm : Moments) : Lifting := by
  intro a k c n _ha heven hn hk
  filter_upwards [eventually_ge_atTop (2:ℝ), hs c (2*a+2), hm c k n heven hn hk]
    with T hT hsample hmoment
  intro P x hP hPT S hS w hw
  have hseg : S ⊆ seg (T^c) := fun _ h ↦ (mem_filter.mp (hS h)).1
  have hsf : ∀ m ∈ S, Squarefree m := fun _ h ↦ (mem_filter.mp (hS h)).2.1
  have hbig : ∀ m ∈ S, k ≤ (big T m).card := fun _ h ↦ (mem_filter.mp (hS h)).2.2
  have hpos : ∀ m ∈ S, 0 < m := fun _ h ↦ (mem_seg.mp (hseg h)).1
  obtain ⟨v, hv, hsamp⟩ := hsample S hseg hsf
  let D := fun d t : ℕ ↦ Lift.cert T P x S w (v d) t
  let F := (seg (exp (T^13))).biUnion fun d ↦ (range d).image (D d)
  refine ⟨F, lift_family_card hT D, ?_, ?_⟩
  · intro E hE
    obtain ⟨d, _, ht⟩ := mem_biUnion.mp hE
    obtain ⟨t, _, rfl⟩ := mem_image.mp ht
    exact Lift.card_cert hf n hT hP hpos hw (hv d).1
      (hmoment P hP hPT S hseg hbig (v d) (hv d).1) x t
  · intro u hu
    obtain ⟨d, hd, hhits⟩ := Lift.sample_hits hf (x := x) hT hP hpos hw hv hsamp u hu
    refine ⟨D d (Lift.res u d), ?_, hhits⟩
    exact mem_biUnion.mpr ⟨d, hd, mem_image.mpr
      ⟨Lift.res u d, mem_range.mpr (Lift.res_lt u (mem_seg.mp hd).1), rfl⟩⟩

end E970.Zip
