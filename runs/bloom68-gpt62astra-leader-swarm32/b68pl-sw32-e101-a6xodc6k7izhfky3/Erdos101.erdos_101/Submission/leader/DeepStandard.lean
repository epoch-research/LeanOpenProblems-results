import Submission.FFProjection9
import Submission.DeepPlace

/-! DeepStandard. -/

namespace Erdos101.DeepStandard
open TauCeti AlgebraicGeometry CurvePlace9 Finset Matrix
open scoped BigOperators Classical Matrix WithZero

variable {k F A I : Type*} [Field k] [Field F] [Algebra k F]

section Coordinates
variable [Fintype I] [Nonempty I]

theorem content_coeff (hF : IsFunctionField k F) (x : A → I → F) (p : Place k F) (z : A) :
    (content hF (x z)).coeff p = -(DeepBall.box p.valuation (x z)).log := by
  rw [coeff_content]
  change ordBox p (x z) = -(vht p (x z)).log
  rw [log_vht, neg_neg]

theorem depth_eq_contact (p : Place k F) (u v : I → F) :
    depth p u v = DeepBall.contact p.valuation u v := by
  change ordBox p (HeightContact9.wedge u v) - ordBox p u - ordBox p v =
    (vht p u).log + (vht p v).log - (vht p (HeightContact9.wedge u v)).log
  simp only [log_vht]
  abel

theorem vop_one [DecidableEq I] (p : Place k F) : vop p (1 : Matrix I I F) = 1 := by
  let i : I := Classical.choice ‹Nonempty I›
  unfold vop vht
  apply le_antisymm
  · apply sup'_le
    intro ij _
    change p.valuation ((1 : Matrix I I F) ij.1 ij.2) ≤ 1
    by_cases h : ij.1 = ij.2 <;> simp [Matrix.one_apply, h]
  · apply le_trans ?_ (le_sup' _ (mem_univ (i, i)))
    change 1 ≤ p.valuation ((1 : Matrix I I F) i i)
    simp

theorem int_cost_eq_depth (x : A → I → F) (p : Place k F) {q a : A} (hne : q ≠ a)
    (hw : HeightContact9.wedge (x q) (x a) ≠ 0) :
    (DeepBall.cost x p.valuation q a : ℤ) = depth p (x q) (x a) := by
  rw [DeepBall.cost, if_neg hne, ← depth_eq_contact, Int.toNat_of_nonneg (depth_nonneg p hw)]

theorem cost_pair_cap (hF : IsFunctionField k F) (x : A → I → F)
    (hw : ∀ q a, q ≠ a → HeightContact9.wedge (x q) (x a) ≠ 0)
    (H : ℕ) (hH : ∀ z, height hF (x z) ≤ (H : ℤ)) (P : Finset (Place k F)) (q a : A) :
    ∑ p ∈ P, p.degree * DeepBall.cost x p.valuation q a ≤ 2 * H := by
  by_cases hne : q = a
  · subst a; simp [DeepBall.cost]
  · apply Int.ofNat_le.mp
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, int_cost_eq_depth x _ hne (hw q a hne)]
    have h := pair_cap hF P (x q) (x a) (hw q a hne)
    have hq := hH q
    have ha := hH a
    omega

end Coordinates

section Frame
variable {d : ℕ} [Nonempty (Fin d)]

theorem frameCost_one [DecidableEq A] (x : A → Fin d → F) (q : A) (p : Place k F) (a : A) :
    frameCost x (fun _ ↦ 1) q p a = DeepBall.cost x p.valuation q a := by
  by_cases h : a = q
  · subst a; simp [frameCost, DeepBall.cost]
  · simp [frameCost, DeepBall.cost, h, Ne.symm h, depth_eq_contact]

theorem frameErr_one (p : Place k F) : frameErr (d := d) (fun _ ↦ 1) (fun _ ↦ 1) p = 0 := by
  simp [frameErr, vop_one]

theorem frameCost_one_pair_cap [DecidableEq A] (hF : IsFunctionField k F) (x : A → Fin d → F)
    (hw : ∀ q a, q ≠ a → HeightContact9.wedge (x q) (x a) ≠ 0)
    (H : ℕ) (hH : ∀ z, height hF (x z) ≤ (H : ℤ)) (P : Finset (Place k F)) (q a : A) :
    ∑ p ∈ P, p.degree * frameCost x (fun _ ↦ 1) q p a ≤ 2 * H := by
  simpa only [frameCost_one] using cost_pair_cap hF x hw H hH P q a

end Frame
end Erdos101.DeepStandard
