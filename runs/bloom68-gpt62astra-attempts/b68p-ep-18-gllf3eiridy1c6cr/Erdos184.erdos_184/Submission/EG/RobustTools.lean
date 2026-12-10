import Submission.EG.Toolbox
import Submission.EG.ColorBounds
import Submission.EG.Routing

/-! Deriving unrestricted routability from robust cuts, and basic monotonicity. -/
namespace EG
open Finset

theorem lg_mono : Monotone lg := by intro a b h; simpa [lg, Nat.log2_eq_log_two] using Nat.succ_le_succ (Nat.log_mono_right (b := 2) h)

theorem cross_mono {E F : Ed} {A B C D : Vs} (h : E ⊆ F) (ha : A ⊆ C) (hb : B ⊆ D) :
    cross E A B ⊆ cross F C D := by
  rintro e he; obtain ⟨he,x,hx,y,hy,hxy⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h he,x,ha hx,y,hb hy,hxy⟩

theorem Robust.mono {V : Vs} {E F : Ed} {b b' s s' : ℕ} (hr : Robust V E b s) (he : E ⊆ F)
    (hb : b ≤ b') (hs : s' ≤ s) : Robust V F b' s' := by
  intro S hS hk hm Z hZ hz
  exact (Nat.mul_le_mul_right S.card hs).trans ((hr _ hS hk hm _ hZ
    ((Nat.mul_le_mul_right Z.card hb).trans_lt hz)).trans (card_le_card (cross_mono he Subset.rfl Subset.rfl)))

theorem Robust.routable {V : Vs} {E : Ed} {n b s d : ℕ} (hr : Robust V E b s)
    (hb : 0 < b) (hn : V.card ≤ n) (hd : d ≤ n) (hw : 1024*(d+1)*b*(lg n)^2 ≤ s) :
    Routable V E d := by
  have hk : 1 ≤ lg n := by simp [lg]
  have hT : lg (2*lg n) ≤ 2*lg n + 1 := by exact Nat.succ_le_succ (Nat.log2_le_self _)
  obtain ⟨L,hu,hdis,hrob⟩ := Color.exists_robust_lanes_lg V E (M := 2*lg n)
    (w := 128*d*b*lg n) hr hb (by omega) (by nlinarith only [hw, Nat.zero_le (b*(lg n)^2)]) (by
      have hh : 1 + lg (2*lg n) + 4*lg V.card ≤ 8*lg n := by have := lg_mono hn; omega
      calc
        _ ≤ 32*(2*lg n)*(8*lg n) := Nat.mul_le_mul_left _ hh
        _ ≤ 1024*(d+1)*b*(lg n)^2 := by
          have hb' : 1 ≤ (d+1)*b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
          nlinarith only [Nat.mul_le_mul_right ((lg n)^2) hb']
        _ ≤ s := hw)
  intro ι I x y hxy hload
  exact Routing.routes_of_lane_partition L hu hdis hrob hb hn hd le_rfl le_rfl I x y hxy hload
end EG
