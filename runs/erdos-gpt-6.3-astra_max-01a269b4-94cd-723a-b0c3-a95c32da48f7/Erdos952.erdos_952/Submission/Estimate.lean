import Submission.Harness
/-! Allowing masked sites, and accumulating small changes of anchor. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {l u v b : ℕ} {I : Finset SP} {z : Path} {M : Mask} {g : Pred} {δ : ℝ}

theorem mass_le (hi : I.Nonempty) (f : Tests b) : mass I f ≤ 1 :=
  expect_le hi (fun _ _ ↦ Test.mean_hi _)

theorem score_nn (I : Finset SP) (l : ℕ) (z : Path) (f : Tests b) (M : Mask) :
    0 ≤ score I l z f M := by
  refine expect_nonneg fun i _ ↦ expect_nonneg fun _ _ ↦ ?_
  split
  · exact le_rfl
  · exact (f i).lo _

/-- The expected predicted mass only misses what is masked. -/
theorem predict_mass (hi : I.Nonempty) (hM : sparse I l M δ) (D : Pref) (z : Path) (f : Tests b) :
    mass I f ≤ (𝔼 i ∈ I, 𝔼 t ∈ times l, (∑ a, predict l z M D i t a) * (f i).mean) + δ := by
  have haux (i : SP) : (𝔼 t ∈ times l, (∑ a, predict l z M D i t a) * (f i).mean) =
      𝔼 t ∈ times l, if M i t then 0 else (f i).mean := by
    unfold predict
    simp_rw [shift_sum, sum_mul]
    exact raw_sum l z M (D i) i (fun _ ↦ (f i).mean)
  simp_rw [haux]
  rw [expect_comm]
  calc
    mass I f = 𝔼 _t ∈ times l, mass I f := (expect_const (times_ne _) _).symm
    _ ≤ 𝔼 t ∈ times l, ((𝔼 i ∈ I, if M i t then 0 else (f i).mean) + δ) := by
      refine expect_le_expect fun t ht ↦ ?_
      have hs : (𝔼 i ∈ I, if M i t then (1:ℝ) else 0) ≤ δ := by
        rw [avg_le_sum hi, sum_boole]; exact hM t ht
      refine le_trans ?_ (add_le_add le_rfl hs)
      rw [← expect_add_distrib]
      refine expect_le_expect fun i _ ↦ ?_
      split <;> simp [Test.mean_hi]
    _ = _ := by rw [expect_add_distrib, expect_const (times_ne _)]

theorem sqrt_compare (hi : I.Nonempty) (hu : u ≤ v) (hv : v ≤ l)
    (hg : Good l g) (z : Path) (f : Tests b) (M : Mask) {T : ℝ}
    (hT : ∀ i ∈ I, ∀ t ∈ times l, ∀ x : F i,
      (𝔼 s ∈ blk u t, if M i s then 0 else f i (x + pos z i s)) ≤ T)
    (hδ : 0 ≤ δ) (hc : T * (𝔼 i ∈ I, cost l v g i) ≤ δ^2) :
    Real.sqrt (R I l v z f g M) ≤ Real.sqrt (R I l u z f g M) + δ := by
  have hs := (R_compare hi hu hv hg z f M hT).trans hc
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans ((sq_le_sq.mp hs).trans (abs_of_nonneg hδ).le))

theorem sqrt_estimate {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hs : Real.sqrt y ≤ Real.sqrt x + δ) : y ≤ x + 4 * δ := by
  have hh := (Real.sqrt_le_iff.mp hs).2
  have hu : Real.sqrt x ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa⟩
  nlinarith only [Real.sq_sqrt hx,hh,hδ,mul_le_mul_of_nonneg_right hu hδ,
    mul_le_mul_of_nonneg_left hδ' hδ]

end Moat
