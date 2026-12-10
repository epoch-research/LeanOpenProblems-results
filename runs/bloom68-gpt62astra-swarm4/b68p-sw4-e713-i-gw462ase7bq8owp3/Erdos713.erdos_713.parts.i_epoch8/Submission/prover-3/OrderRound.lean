import Submission.OrderAPI
import Submission.OrderRoundGroup

/-! # The order of a rounded permutation table is close to a power of two -/

namespace Cap713
open Equiv Finset
open scoped Classical

namespace OrderRound

/-- More than three quarters of the elements are self-inverse only if they
all are. Intersect two translates of the set where both `y` and `x*y` are
self-inverse: the four excluded sets together cannot cover the group. -/
theorem card_pow_two_of_many_self_inv {G : Type*} [Fintype G] [Group G]
    (h : 3 * Fintype.card G < 4 * cnt (fun x : G => x⁻¹ = x)) :
    ∃ k : ℕ, Fintype.card G = 2^k := by
  let bad (x : G) := x⁻¹ ≠ x
  have hb : 4 * cnt bad < Fintype.card G := by
    have ht := cnt_add_not (fun x : G => x⁻¹ = x)
    change _ + cnt bad = _ at ht
    omega
  have common (x g : G) : ∃ y : G,
      (y⁻¹ = y ∧ (x*y)⁻¹ = x*y) ∧ ((g*y)⁻¹ = g*y ∧ (x*(g*y))⁻¹ = x*(g*y)) := by
    let p (y : G) := bad y ∨ bad (x*y)
    have hc : cnt (fun y => bad (x*y)) = cnt bad := cnt_perm (Equiv.mulLeft x) bad
    have hp : cnt p ≤ cnt bad + cnt (fun y => bad (x*y)) := cnt_or _ _
    have hc' : cnt (fun y => p (g*y)) = cnt p := cnt_perm (Equiv.mulLeft g) p
    have hu := cnt_or p (fun y => p (g*y))
    obtain ⟨y, hy⟩ := exists_not_of_cnt_lt (p := fun y => p y ∨ p (g*y)) (by omega)
    exact ⟨y, by simpa only [p, bad, not_or, not_not] using hy⟩
  have commute_of {x y : G} (hx : x⁻¹ = x) (hy : y⁻¹ = y) (hxy : (x*y)⁻¹ = x*y) :
      x*y = y*x := by simpa only [mul_inv_rev, hx, hy] using hxy.symm
  have central {x : G} (hx : x⁻¹ = x) (g : G) : x*g = g*x := by
    obtain ⟨y, ⟨hy, hxy⟩, ⟨hgy, hxgy⟩⟩ := common x g
    exact mul_right_cancel (calc
      (x*g)*y = x*(g*y) := mul_assoc ..
      _ = (g*y)*x := commute_of hx hgy hxgy
      _ = g*(x*y) := by rw [mul_assoc, commute_of hx hy hxy]
      _ = (g*x)*y := (mul_assoc ..).symm)
  have all_self (g : G) : g⁻¹ = g := by
    obtain ⟨y, ⟨hy, _⟩, ⟨hgy, _⟩⟩ := common 1 g
    exact mul_left_cancel (calc
      y*g⁻¹ = (g*y)⁻¹ := by rw [mul_inv_rev, hy]
      _ = g*y := hgy
      _ = y*g := (central hy g).symm)
  have hp : IsPGroup 2 G := by
    intro g
    refine ⟨1, ?_⟩
    simpa only [pow_one, pow_two, all_self g] using inv_mul_cancel g
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  exact ⟨k, by simpa only [Nat.card_eq_fintype_card] using hk⟩

end OrderRound

open OrderRound in
/-- The integer rounding hypotheses force the order to be within two percent
of a power of two. -/
theorem order_of_roundData {w : ℕ} (hw : 0 < w) (D : RoundData w) :
    ∃ k : ℕ, 98*w ≤ 100*2^k ∧ 100*2^k ≤ 102*w := by
  have hB := D.big
  have hI := card_B_le_invol hw D
  have hK := card_K_upper hw D
  have hIK : cnt (fun x : K hw D => x⁻¹ = x) ≤ Fintype.card (K hw D) := card_le_univ _
  obtain ⟨k, hk⟩ := card_pow_two_of_many_self_inv (G := K hw D) (by omega)
  exact ⟨k, by omega, by omega⟩

end Cap713
