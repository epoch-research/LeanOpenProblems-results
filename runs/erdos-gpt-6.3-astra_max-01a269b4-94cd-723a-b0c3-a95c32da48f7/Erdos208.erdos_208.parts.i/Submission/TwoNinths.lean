import Submission.Bands

/-! # A bound for squarefree gaps from the spacing estimates -/

namespace Erdos208
open Finset Filter Asymptotics

/-- Use blocks short compared with the large square bases and the cofactors. -/
theorem interval_two_ninths {T X : ℕ} (ht : 6553600000 ≤ T) (hx : X ≤ T^9) :
    ∃ y ∈ Ioc X (X+6553600000*T^2), Squarefree y := by
  by_contra! hg
  let D := 100000*T^2
  let A := largePairs X (6553600000*T^2)
  let f (y : ℕ) := (y-(X+1))/D
  have t0 : 0 < T := by omega
  have d0 : 0 < D := by unfold D; positivity
  have hd : 6553600000*T^2 = 65536*D := by unfold D; ring
  have h9 : 65536*D ≤ T^9 := calc
    _ = 6553600000*T^2 := hd.symm
    _ ≤ T*T^2 := by gcongr
    _ = T^3 := by ring
    _ ≤ T^9 := Nat.pow_le_pow_right t0 (by decide)
  have hf : ∀ y ∈ A, f y ∈ range 65536 := by
    intro y hy
    obtain ⟨hy1,hy2,_⟩ := mem_largePairs.mp hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul d0).mpr (by omega))
  have hb : #(range 65536) * (12000*T^2+1) ≤ #A := by
    have ha : 6553600000*T^2 ≤ 8*#A := le_largePairs hg
    have h : 0 < T^2 := by positivity
    rw [card_range]; omega
  obtain ⟨j,hj,hj'⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    ⟨0,mem_range.mpr (by decide)⟩ hb
  replace hj := mem_range.mp hj
  let Y := X+j*D
  have hjd : j*D ≤ 65536*D := Nat.mul_le_mul_right D hj.le
  have hY : Y ≤ 2*T^9 := by unfold Y; omega
  have hY' : Y+D ≤ 3*T^9 := by omega
  apply Nat.not_succ_le_self (12000*T^2)
  refine le_trans hj' (Spacing.count_values d0 t0 hY hY' _ ?_ ?_)
  · intro y hy
    obtain ⟨h,he⟩ := mem_filter.mp hy
    have hy1 := (mem_largePairs.mp h).1
    have hy2 : j*D + (y-(X+1))%D = y-(X+1) := by
      rw [← he]; exact Nat.div_add_mod' _ _
    have hy3 := Nat.mod_lt (y-(X+1)) d0
    rw [mem_Ioc]; unfold Y; omega
  · intro y hy
    obtain ⟨_,_,p,m,_,hp,hm,ey⟩ := mem_largePairs.mp (mem_filter.mp hy).1
    exact ⟨p,m,by omega,by omega,ey⟩

theorem two_ninths_bound :
    (fun n => (Nat.nth Squarefree (n + 1) - Nat.nth Squarefree n : ℝ))
      =O[atTop] (fun n => (Nat.nth Squarefree n : ℝ) ^ (2 / 9 : ℝ)) := by
  apply IsBigO.of_bound 26214400000
  have hmono := Nat.nth_strictMono infinite_squarefree
  filter_upwards [hmono.tendsto_atTop.eventually (eventually_gt_atTop ((6553600000:ℕ)^9))] with n hn
  let X := Nat.nth (Squarefree : ℕ → Prop) n
  have hx : 6553600000^9 < X := hn
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  let T := ⌈(X:ℝ) ^ (1/9 : ℝ)⌉₊
  have hX : X ≤ T^9 := by
    have h' : (X:ℝ) ≤ (T:ℝ)^9 := calc
      _ = (X:ℝ)^((1/9:ℝ)*(9:ℕ)) := by norm_num
      _ = ((X:ℝ)^(1/9:ℝ))^9 := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 9
    exact_mod_cast h'
  have hT : 6553600000 ≤ T := by
    by_contra! hlt
    exact hx.not_ge (hX.trans (Nat.pow_le_pow_left hlt.le 9))
  obtain ⟨y,hy,hs⟩ := interval_two_ninths hT hX
  have hnext : Nat.nth Squarefree (n+1) ≤ X + 6553600000*T^2 := by
    refine le_trans (le_of_not_gt fun hylt => ?_) (mem_Ioc.mp hy).2
    exact (mem_Ioc.mp hy).1.not_ge (Nat.le_nth_of_lt_nth_succ hylt hs)
  have hl : (X:ℝ) ≤ Nat.nth Squarefree (n+1) := by
    exact_mod_cast (hmono (Nat.lt_succ_self n)).le
  have hr : (Nat.nth Squarefree (n+1):ℝ) ≤ (X:ℝ) + 6553600000*(T:ℝ)^2 := by
    exact_mod_cast hnext
  have hc : (T:ℝ) ≤ 2 * (X:ℝ) ^ (1/9:ℝ) := by
    have h1 := Real.one_le_rpow hx' (show (0:ℝ) ≤ 1/9 by norm_num)
    have h2 : (T:ℝ) < (X:ℝ)^(1/9:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine (sub_le_iff_le_add'.mpr hr).trans ?_
  change _ ≤ 26214400000 * (X:ℝ)^(2/9:ℝ)
  rw [show (2/9:ℝ) = 1/9*(2:ℕ) by norm_num, Real.rpow_mul_natCast (by positivity)]
  calc
    _ ≤ 6553600000 * (2 * (X:ℝ)^(1/9:ℝ))^2 := by gcongr
    _ = _ := by ring

end Erdos208
