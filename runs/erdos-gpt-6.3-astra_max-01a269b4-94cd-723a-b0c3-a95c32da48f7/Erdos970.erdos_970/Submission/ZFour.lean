import Submission.ZFourBound

/-!
# Integer frequencies for progression discrepancies

Choose `ZMod.valMinAbs` as the signed lift of each nonzero frequency. This
uses the interval `(-p/2, p/2]`, so in particular when `p = 2` the one
nonzero class is counted only once. Extend by zero on all other integers
so the summation interval can be chosen uniformly over the prime block.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip
open Finset ZMod

namespace Four

private def reps (p : ℕ) [NeZero p] : Finset ℤ :=
  (univ.erase (0:ZMod p)).image valMinAbs

private def weight (p N m : ℕ) [NeZero p] (r h : ℤ) : ℂ :=
  if h ∈ reps p then wave N m r (h:ZMod p) else 0

private lemma weight_bound (p N m : ℕ) [NeZero p] (r h : ℤ) :
    ‖weight p N m r h‖ ≤ 2 / (h.natAbs:ℝ) := by
  by_cases hh : h ∈ reps p
  · rw [weight, if_pos hh]
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hh
    rw [coe_valMinAbs]
    exact wave_bound N m r (mem_erase.mp ha).1
  · rw [weight, if_neg hh, norm_zero]
    positivity

private lemma reps_subset {p M : ℕ} [NeZero p] (hM : p ≤ M) :
    reps p ⊆ (Icc (-(M:ℤ)) (M:ℤ)).erase 0 := by
  intro h hh
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hh
  refine mem_erase.mpr ⟨mt a.valMinAbs_eq_zero.mp (mem_erase.mp ha).1, mem_Icc.mpr ?_⟩
  have := a.natAbs_valMinAbs_le
  omega

private lemma sum_weight {p M : ℕ} [NeZero p] (hM : p ≤ M) (N m : ℕ) (r : ℤ) (b : ℕ) :
    (∑ a ∈ univ.erase (0:ZMod p), wave N m r a * stdAddChar (a * (m:ZMod p)⁻¹ * (b:ZMod p))) =
      ∑ h ∈ (Icc (-(M:ℤ)) (M:ℤ)).erase 0, weight p N m r h * ph p b (m,h) := by
  calc
    _ = ∑ h ∈ reps p, weight p N m r h * ph p b (m,h) := by
      rw [reps, sum_image injective_valMinAbs.injOn]
      refine sum_congr rfl fun a ha ↦ ?_
      have hh : a.valMinAbs ∈ reps p := mem_image_of_mem valMinAbs ha
      simp only [weight, if_pos hh, ph, dif_neg (NeZero.ne p), coe_valMinAbs]
    _ = _ := by
      refine sum_subset (reps_subset hM) fun h _ hh ↦ ?_
      rw [weight, if_neg hh, zero_mul]

end Four

open Four

/-- The pointwise discrepancy bound and the uniform Fourier expansion. -/
theorem fdisc : FDisc := by
  intro x u m p hp hm hc
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun _ hb ↦ disc_bound x u hm hc hb, ?_⟩
  intro P hP
  have hM : p ≤ ⌊2*P⌋₊ := Nat.le_floor (mem_pr.mp hP).2.2
  refine ⟨weight p (len x u m) m (rem u m), weight_bound _ _ _ _, ?_⟩
  intro b hb
  exact (disc_inv x u hm hc hb).trans (sum_weight hM _ _ _ _)

end E970.Zip
