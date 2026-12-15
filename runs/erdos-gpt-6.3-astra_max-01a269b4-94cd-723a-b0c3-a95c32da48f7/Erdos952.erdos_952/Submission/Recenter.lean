import Submission.Estimate
import Submission.InvData
/-! Replacing the tests by translated, height-truncated tests on a smaller block. -/
set_option autoImplicit false
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j b c l u m : ℕ} {I : Finset SP} {z : Path} {M N : Mask} {D : Pref} {δ η B W : ℝ}

theorem regular_mono (hM : regular I l M l) (hm : m ≤ l) : regular I l M m := by
  intro v hv t ht s hs
  refine le_trans ?_ (hM v hv t ht s hs)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)

/-- Use the bound on the smaller blocks to get a bound for the original gap.
M is the mask in the input, N is the mask on the comparison level u. -/
theorem recenter (hi : I.Nonempty) (hu : u ≤ l)
    (w : Walk K (2^l) z) (av : Avoid (2^j) (2^l) z)
    (f : Tests b) (hM : sparse I l M δ) (hs : sparse I l N η) (hm : regular I l N u)
    (hw : (𝔼 i ∈ I, 𝔼 t ∈ times l, waste c (f i) (predict l z M D i t)) ≤ W)
    (bound : ∀ (z' : Path) (N' : Mask), Walk K (2^u) z' → Avoid (2^j) (2^u) z' →
      sparse I u N' η → regular I u N' u → ∀ f' : Tests c, mass I f' ≤ score I u z' f' N' + B) :
    mass I f ≤ R I l u z f (predict l z M D) N + B + W + δ := by
  refine (predict_mass hi hM D z f).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (add_le_add le_rfl hw)
  -- Average the gap after subtracting the cropping loss, with the anchor outermost.
  unfold R
  simp_rw [expect_comm I (times l)]
  rw [← sub_le_iff_le_add, ← expect_sub_distrib, ← expect_const (times_ne l) B,
    ← expect_add_distrib]
  refine expect_le_expect fun t ht ↦ ?_
  let z' : Path := fun s ↦ z (start u t + s)
  let N' : Mask := fun i s ↦ N i (start u t + s)
  have hsub := start_le hu ht
  have hs' : sparse I u N' η := fun s hx ↦ hs _ (blk_times hu ht (in_blk_shift hx t))
  have hm' : regular I u N' u := by
    intro v hv x hx s hsx
    exact hm v (hv.trans hu) _ (blk_times hu ht (in_blk_shift hx t)) _
      ((mem_blk_shift hv t x s).mpr hsx)
  have hg (i : SP) := predict_good l z M D i t ht
  let f' : Tests c := fun i ↦ crop c (f i) (predict l z M D i t) (hg i).1 (hg i).2
  calc
    _ = mass I f' := by
      rw [← expect_sub_distrib, mass]
      exact expect_congr rfl fun i _ ↦ (crop_mean c (f i) _ (hg i).1 (hg i).2).symm
    _ ≤ score I u z' f' N' + B := bound z' N' (w.sub hsub) (av.sub hsub) hs' hm' f'
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      unfold score
      refine expect_le_expect fun i _ ↦ ?_
      rw [avg_blk_shift]
      refine expect_le_expect fun s _ ↦ ?_
      dsimp only [N']
      split
      · exact le_rfl
      · exact min_le_left _ _
end Moat
