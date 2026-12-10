import Submission.PinnedDot3

/-! # Transfer of the planar partition incidence inequality to pinned spherical dot products -/

namespace Erdos1083.PinnedDot3
open Finset

/-- Coordinate version of the one-shot planar partition incidence estimate. -/
def DyadicLineBound : Prop := ∀ (P : Finset (Fin 2 → ℝ)) (L : Finset Pt) (r : ℕ),
    ∑ l ∈ L, (P.filter (fun p => p 1 = l.1 * p 0 + l.2)).card ≤
    P.card + (24*2^r+1)*L.card + P.card*(P.card/(2^r)^2)

private def coord (p : Pt) : Fin 2 → ℝ := ![p.1,p.2]
private lemma coord_inj : Function.Injective coord := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

private lemma graphCount_eq (P L : Finset Pt) : graphCount P L =
    ∑ l∈L, ((P.image coord).filter (fun p => p 1 = l.1 * p 0 + l.2)).card := by
  classical
  rw [graphCount,card_filter,sum_product,sum_comm]
  apply sum_congr rfl; intro l _
  rw [card_filter,sum_image coord_inj.injOn]
  rfl

/-- Integer tuning at the cube-root balancing scale. -/
theorem planarBound_of_dyadic (hst : DyadicLineBound) {m : ℕ} (hm : m ≠ 0) :
    ∃ B ≥ m, PlanarBound m B ∧ B^3 ≤ 34^3 * m^4 := by
  classical
  let r := Nat.log 8 m
  let R := 2^r
  have hpow : R^3 = 8^r := by
    change (2^r)^3 = 8^r
    rw [← pow_mul, mul_comm r 3, pow_mul]; rfl
  have hpowL : R^3 ≤ m := hpow ▸ Nat.pow_log_le_self 8 hm
  have hpowU := Nat.lt_pow_succ_log_self (by decide : 1 < 8) m
  change m < 8^(r+1) at hpowU
  rw [pow_succ, ← hpow] at hpowU
  have hR : 0 < R := Nat.two_pow_pos _
  have hv : m / R^2 ≤ 8*R := Nat.div_le_of_le_mul (by nlinarith [hpowU])
  refine ⟨34*m*R, by nlinarith, ?_, ?_⟩
  · intro P L hp hl
    have h := hst (P.image coord) L r
    rw [← graphCount_eq,card_image_of_injOn coord_inj.injOn] at h
    change graphCount P L ≤ P.card + (24*R+1)*L.card + P.card*(P.card/R^2) at h
    have h' : P.card/R^2 ≤ 8*R := (Nat.div_le_div_right hp).trans hv
    calc graphCount P L ≤ _ := h
         _ ≤ m+(24*R+1)*m + m*(8*R) := by gcongr
         _ ≤ _ := by nlinarith
  · calc (34*m*R)^3 = 34^3 * m^3 * R^3 := by ring
         _ ≤ 34^3 * m^3 * m := Nat.mul_le_mul_left _ hpowL
         _ = _ := by ring

/-- Ω(n^(2/3)) pinned dot products on the unit 2-sphere, assuming only the planar
partition inequality `DyadicLineBound`. -/
theorem pinned_of_dyadicLineBound (hst : DyadicLineBound) {W : Finset Vec}
    (hW : W.Nonempty) (unit : ∀x∈W, dot x x = 1) :
    ∃ w∈W, W.card^2 ≤ 1061208 * (W.image (dot w)).card^3 := by
  obtain ⟨B, h1, h2,h3⟩ := planarBound_of_dyadic hst (card_ne_zero.mpr hW)
  exact exists_pin_cube hW unit h2 h1 h3

end Erdos1083.PinnedDot3
