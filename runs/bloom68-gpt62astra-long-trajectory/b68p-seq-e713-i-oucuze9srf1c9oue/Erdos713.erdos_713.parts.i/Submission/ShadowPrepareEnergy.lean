import Submission.ShadowPrepareTrim
import Submission.ShadowPrepareWalk

/-! A stability version of the three-walk inequality. With endpoint degrees
normalized by `k`, `xy + 1/x + 1/y ≥ 3`. If the first degree is at least
`(1+ε)k` there is a uniform strict gap, independent of any upper degree cap. -/

namespace Shadow713.Prepare
open Finset SimpleGraph Support
noncomputable section
variable {V : Type*} [Fintype V]

def gap (ε : ℝ) := (1 - (Real.sqrt (1+ε))⁻¹)^2

theorem gap_pos {ε : ℝ} (hε : 0 < ε) : 0 < gap ε := by
  have h : 1 < Real.sqrt (1+ε) := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (show 1 < 1+ε by linarith)
  exact sq_pos_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))

private theorem scalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    3 + (1-(Real.sqrt x)⁻¹)^2 ≤ x*y + 1/x + 1/y := by
  let u := Real.sqrt x
  have hu : 0 < u := Real.sqrt_pos.mpr hx
  have hu2 : u^2 = x := Real.sq_sqrt hx.le
  have h₁ : 2*u ≤ u^2*y + 1/y := by
    apply le_of_mul_le_mul_right (a := y) _ hy
    field_simp; nlinarith only [sq_nonneg (u*y-1)]
  have h₂ : 3 + (1-u⁻¹)^2 ≤ 2*u + 1/u^2 := by
    field_simp; nlinarith only [mul_nonneg hu.le (sq_nonneg (u-1))]
  rw [hu2] at h₁ h₂; change 3 + (1-u⁻¹)^2 ≤ _; linarith only [h₁,h₂]

private theorem per_dart {d e k ε : ℝ} (hd : 0 < d) (he : 0 < e) (hk : 0 < k) (hε : 0 < ε) :
    3 + (if (1+ε)*k < d then gap ε else 0) ≤ d*e/k^2 + k/d + k/e := by
  have hx : 0 < d/k := div_pos hd hk
  have hy : 0 < e/k := div_pos he hk
  have h := scalar hx hy
  rw [one_div_div,one_div_div,div_mul_div_comm,← sq] at h
  refine le_trans (add_le_add (le_refl (3:ℝ)) ?_) h
  split_ifs with hh
  · have h' : 1 < Real.sqrt (1+ε) := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (show 1 < 1+ε by linarith)
    apply pow_le_pow_left₀ (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h').le)
    apply sub_le_sub_left
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr (by linarith : 0 < 1+ε))).mpr
      (Real.sqrt_le_sqrt ((lt_div_iff₀ hk).mpr hh).le)
  · exact sq_nonneg _

/-- A tangent inequality with a bonus for darts whose source is above the
requested cap. Even a graph with very small positive degrees needs no pruning. -/
theorem walk_energy (G : SimpleGraph V) {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    3*mass G + gap ε * (∑ i ∈ heavy G ((1+ε)*k), (deg G i : ℝ)) ≤
      walkMass G / k^2 + 2*(Fintype.card V : ℝ)*k := by
  classical
  let f (i : V) := if (1+ε)*k < (deg G i : ℝ) then gap ε else 0
  have db {i j : V} (h : G.Adj i j) : (0:ℝ) < deg G i :=
    Nat.cast_pos.mpr (card_pos.mpr (show (nb G i).Nonempty from ⟨j,mem_nb.mpr h⟩))
  have per (e : V × V) (he : e ∈ darts G) : 3 + f e.1 ≤ (deg G e.1 : ℝ)*deg G e.2/k^2 + k/deg G e.1 + k/deg G e.2 :=
    per_dart (db (mem_darts.mp he)) (db (mem_darts.mp he).symm) hk hε
  have h := sum_le_sum per
  simp only [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul] at h
  have hfirst : ∑ e ∈ darts G, k/(deg G e.1 : ℝ) ≤ Fintype.card V*k :=
    (sum_source G (fun i ↦ k/deg G i)).le.trans (reciprocal_le G hk.le)
  have hsecond : ∑ e ∈ darts G, k/(deg G e.2 : ℝ) ≤ Fintype.card V*k :=
    (sum_target G (fun i ↦ k/deg G i)).le.trans (reciprocal_le G hk.le)
  have hbonus : ∑ e ∈ darts G, f e.1 = gap ε * (∑ i ∈ heavy G ((1+ε)*k), (deg G i : ℝ)) := by
    rw [sum_source,heavy,sum_filter,mul_sum]; apply sum_congr rfl
    intro i _; unfold f; split_ifs <;> ring
  rw [hbonus,← mass_darts] at h
  dsimp only [walkMass]; linarith only [h,hfirst,hsecond]

/-- In particular the number of three-walks is at least `n*d³` if the
average degree is at least `d`. -/
theorem walk_lower (G : SimpleGraph V) {d : ℝ} (hd : 0 < d) (hm : Fintype.card V*d ≤ mass G) :
    (Fintype.card V : ℝ)*d^3 ≤ walkMass G := by
  have h := walk_energy G hd (by norm_num : (0:ℝ) < 1)
  have hb : 0 ≤ gap 1 * (∑ i ∈ heavy G ((1+1)*d), (deg G i : ℝ)) := by unfold gap; positivity
  have h₀ := (le_add_of_nonneg_right hb).trans h
  have hr : (Fintype.card V : ℝ)*d ≤ walkMass G / d^2 := by linarith only [h₀,hm]
  linarith only [(le_div_iff₀ (sq_pos_of_pos hd)).mp hr]

end
end Shadow713.Prepare
