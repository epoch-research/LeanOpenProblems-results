import Submission.Patterns
import Submission.Regularize
import Submission.CycleBound
import Submission.Resample
import Submission.LightPaths
import Submission.Lift

/-! The upper-bound transfer for the full two-apex augmentation. -/

namespace Erdos571
open SimpleGraph

/-- Transport both the apex edges and the subdivided edges along an injective homomorphism. -/
theorem HubIn.mono {F : Pat} {k : ℕ} {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y}
    (hh : HubIn F k H) (hHG : H ⊑ G) : HubIn F k G := by
  obtain ⟨g⟩ := hHG
  obtain ⟨f, hf, ha, hp⟩ := hh
  exact ⟨g.toHom ∘ f, g.injective.comp hf, fun v => g.toHom.map_adj (ha v),
    fun e j hj => g.toHom.map_adj (hp e j hj)⟩

/-- A high top moment gives the hub directly. At length one the moment is always low. -/
private theorem hub_or_top_moment (F : Pat) (k : ℕ) (he : Nonempty F.E) :
    ∃ C : ℕ, ∀ (X : Type) [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] (Δ : ℕ),
      G.IsBipartite → (∀ v, G.degree v ≤ Δ) →
      HubIn F k G ∨ moment G (k+1) ≤ C * Fintype.card X * Δ^(k+1) := by
  cases k with
  | zero =>
    refine ⟨1, ?_⟩
    intro X _ G _ Δ _ hdeg
    classical
    right
    calc
      moment G (0+1) = ∑ v, G.degree v := by
        simp only [Nat.zero_add, CycleEstimate.moment_eq_sum_local, CycleEstimate.localMoment_one]
      _ ≤ ∑ _ : X, Δ := Finset.sum_le_sum fun v _ => hdeg v
      _ = _ := by simp
  | succ k =>
    obtain ⟨B, hB, hres⟩ := resample_hub F (k+1) (Nat.succ_pos _) he
    obtain ⟨C, hcyc⟩ := exists_cycle_bound (k+1) (Nat.succ_pos _) B hB
    refine ⟨C, ?_⟩
    intro X _ G _ Δ hb hdeg
    rcases le_or_gt (moment G (k+1+1)) (C * Fintype.card X * Δ^(k+1+1)) with h | h
    · exact Or.inr h
    · exact Or.inl (hres X G (hcyc X G Δ hb hdeg h))

/-- With `q = k+2-x`, raising the degree bound to `q` pays for the loss `A*n`
from endpoint averaging as well as the coefficient `L` required for lifting. -/
private theorem good_count_gt {k d n A S : ℕ} {x L D : ℝ}
    (hd : 0 < (d : ℝ)) (hn : 0 < (n : ℝ)) (hq : 1 < (k : ℝ) + 2 - x)
    (hD : 1 ≤ D) (hAL : (A : ℝ) * L < D)
    (hsize : D * (n : ℝ) ^ (1 / ((k : ℝ) + 2 - x)) ≤ d)
    (hcount : d^(k+3) ≤ A * n * S) : L * (d : ℝ) ^ (1+x) < S := by
  let q : ℝ := (k : ℝ) + 2 - x
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hgap : (A : ℝ) * L * n < (d : ℝ) ^ q := calc
    _ < D * n := mul_lt_mul_of_pos_right hAL hn
    _ ≤ D ^ q * n := mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hD hq.le) hn.le
    _ = (D * (n : ℝ) ^ (1/q)) ^ q := by
      rw [Real.mul_rpow hD0 (Real.rpow_nonneg hn.le _), one_div, Real.rpow_inv_rpow hn.le hq0.ne']
    _ ≤ (d : ℝ) ^ q := Real.rpow_le_rpow (mul_nonneg hD0 (Real.rpow_nonneg hn.le _)) hsize hq0.le
  apply lt_of_mul_lt_mul_left (a := (A : ℝ) * n) _ (by positivity)
  calc
    _ = ((A : ℝ) * L * n) * (d : ℝ) ^ (1+x) := by ring
    _ < (d : ℝ) ^ q * (d : ℝ) ^ (1+x) := mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hd _)
    _ = (d : ℝ) ^ (k+3) := by
      have hsum : q + (1+x) = ((k+3 : ℕ) : ℝ) := by dsimp [q]; push_cast; ring
      rw [← Real.rpow_add hd, hsum, Real.rpow_natCast]
    _ ≤ _ := by exact_mod_cast hcount

/-- Transfer `F.Upper x` to the full hub with `k` interiors per edge. -/
theorem hub_transfer : HubTransfer := by
  classical
  intro F k x he ha hs hx hx1 hu
  let y : ℝ := 1 / ((k : ℝ) + 2 - x)
  have hq : 1 < (k : ℝ) + 2 - x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hq0 := zero_lt_one.trans hq
  have hy : 0 < y := one_div_pos.mpr hq0
  have hy1 : y < 1 := (div_lt_iff₀ hq0).2 (by simpa using hq)
  obtain ⟨K, hK, hregular⟩ := regularize y hy hy1
  obtain ⟨C, hmoment⟩ := hub_or_top_moment F k he
  have hC : 0 < max C 1 := Nat.zero_lt_one.trans_le (le_max_right C 1)
  obtain ⟨M, A, hA, hpaths⟩ := light_paths k K (max C 1) hK hC
  obtain ⟨L, hL, hlift⟩ := lift_good F ha hs k M K x hx hu
  let D : ℝ := max ((2 * (k+4) : ℕ) : ℝ) (2 + (A : ℝ) * L)
  have hstart : ((2 * (k+4) : ℕ) : ℝ) ≤ D := le_max_left ..
  have hAD : 2 + (A : ℝ) * L ≤ D := le_max_right ..
  have hD : 1 ≤ D := by linarith only [hAD, mul_pos (Nat.cast_pos.mpr hA) hL]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨U, hU, hreg⟩ := hregular D hD0
  refine (hub_upper_iff F k y).2 ⟨U, hU, ?_⟩
  intro X _ G hG
  obtain ⟨Y, iY, neY, H, iH, hHG, hb, d, hsize, hdeg⟩ := hreg X G hG
  refine HubIn.mono ?_ hHG
  have hmax := fun v => (hdeg v).2
  rcases hmoment Y H (K*d) hb hmax with hh | ht
  · exact hh
  · have hn : 1 ≤ (Fintype.card Y : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card Y from Fintype.card_pos)
    have hDd : D ≤ d := calc
      D = D * 1 := (mul_one D).symm
      _ ≤ D * (Fintype.card Y : ℝ) ^ y :=
        mul_le_mul_of_nonneg_left (Real.one_le_rpow hn hy.le) hD0.le
      _ ≤ _ := hsize
    have hd : 2 * (k+4) ≤ d := by exact_mod_cast hstart.trans hDd
    obtain ⟨col, a, b, hcount⟩ := hpaths Y H d hd hdeg (fun j _ hj => moment_le_of_top_le H ht hj)
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact hlift Y H d col a b hmax (good_count_gt hd0 (zero_lt_one.trans_le hn) hq hD
      (by linarith only [hAD]) hsize hcount)

end Erdos571
