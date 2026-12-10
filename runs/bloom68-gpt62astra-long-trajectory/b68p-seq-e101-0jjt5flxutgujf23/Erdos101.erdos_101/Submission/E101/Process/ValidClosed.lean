import Submission.E101.Process.ValidBasic

/-! # Validity is closed in the code topology

Boolean coordinates are locally constant. Once the finitely many bits in a
clause are fixed, its metric tests are closed equalities or weak inequalities.
In particular the four negative bits of the shield may be fixed simultaneously.
-/

namespace E101.Process
open Filter Topology

namespace Code

@[fun_prop] theorem continuous_live (p : Cell) : Continuous (fun x : Code ↦ x.live p) := by
  unfold live; fun_prop

@[fun_prop] theorem continuous_same (i j : Flag) : Continuous (fun x : Code ↦ x.same i j) := by
  unfold same; fun_prop

@[fun_prop] theorem continuous_pos (p : Cell) : Continuous (fun x : Code ↦ x.pos p) := by
  unfold pos loc; fun_prop

@[fun_prop] theorem continuous_vel (i : Flag) : Continuous (fun x : Code ↦ x.vel i) := by
  unfold vel; fun_prop

@[fun_prop] theorem continuous_off (i : Flag) : Continuous (fun x : Code ↦ x.off i) := by
  unfold off; fun_prop

@[fun_prop] theorem continuous_residual (p : Cell) (i : Flag) : Continuous (fun x : Code ↦ x.residual p i) := by
  unfold residual; fun_prop

theorem eventually_live_eq (x : Code) (p : Cell) : ∀ᶠ y in 𝓝 x, y.live p = x.live p := by
  simpa only [ContinuousAt, nhds_discrete Bool, tendsto_pure] using (continuous_live p).continuousAt (x := x)

theorem eventually_same_eq (x : Code) (i j : Flag) : ∀ᶠ y in 𝓝 x, y.same i j = x.same i j := by
  simpa only [ContinuousAt, nhds_discrete Bool, tendsto_pure] using (continuous_same i j).continuousAt (x := x)

end Code

open Code in
theorem isClosed_valid (gap : ℝ) : IsClosed {x : Code | Valid gap x} := by
  refine isClosed_iff_frequently.2 fun x hx ↦ ?_
  have see {P : Code → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) : ∃ y, Valid gap y ∧ P y :=
    (hx.and_eventually hp).exists
  have pass {P : Code → Prop} (hc : IsClosed {y | P y})
      (hp : ∀ᶠ y in 𝓝 x, Valid gap y → P y) : P x := isClosed_iff_frequently.1 hc x (hx.mp hp)
  constructor
  · intro i
    obtain ⟨y, hy, hs, hl⟩ := see ((eventually_same_eq x i i).and (eventually_live_eq x i.1))
    simpa only [hs, hl] using hy.refl_iff i
  · intro i j
    obtain ⟨y, hy, hij, hji⟩ := see ((eventually_same_eq x i j).and (eventually_same_eq x j i))
    simpa only [hij, hji] using hy.symm i j
  · intro i j k hij hjk
    obtain ⟨y, hy, eij, ejk, eik⟩ := see ((eventually_same_eq x i j).and
      ((eventually_same_eq x j k).and (eventually_same_eq x i k)))
    exact eik ▸ hy.trans (eij.trans hij) (ejk.trans hjk)
  · intro i j hij
    refine pass (IsClosed.and (isClosed_eq (continuous_live i.1) continuous_const) <|
      IsClosed.and (isClosed_eq (continuous_live j.1) continuous_const) <|
      IsClosed.and (isClosed_eq (continuous_vel i) (continuous_vel j)) (isClosed_eq (continuous_off i) (continuous_off j))) ?_
    filter_upwards [eventually_same_eq x i j] with y e hy
    exact hy.same_data (e.trans hij)
  · intro p hp k l
    obtain ⟨y, hy, hs, hl⟩ := see ((eventually_same_eq x (p,k) (p,l)).and (eventually_live_eq x p))
    exact hs ▸ hy.same_at_live p (hl.trans hp) k l
  · intro i j hi hj ord
    refine pass (isClosed_le ((continuous_vel i).add continuous_const) (continuous_vel j)) ?_
    filter_upwards [eventually_live_eq x i.1, eventually_live_eq x j.1] with y ei ej hy
    exact hy.cross_vel (ei.trans hi) (ej.trans hj) ord
  · intro p q hp hq ne
    refine pass (isClosed_le continuous_const ((continuous_pos p).dist (continuous_pos q))) ?_
    filter_upwards [eventually_live_eq x p, eventually_live_eq x q] with y ep eq hy
    exact hy.separated (ep.trans hp) (eq.trans hq) ne
  · intro p i hp hi other
    change 1 ≤ |x.residual p i|
    refine pass (isClosed_le continuous_const (continuous_residual p i).abs) ?_
    have neg : ∀ᶠ y in 𝓝 x, ∀ k : Role, y.same (p,k) i = false :=
      eventually_all.2 fun k ↦ (eventually_same_eq x (p,k) i).mono fun _ e ↦ e.trans (other k)
    filter_upwards [eventually_live_eq x p, eventually_live_eq x i.1, neg] with y ep ei en hy
    exact hy.nonwitness (ep.trans hp) (ei.trans hi) en

end E101.Process
