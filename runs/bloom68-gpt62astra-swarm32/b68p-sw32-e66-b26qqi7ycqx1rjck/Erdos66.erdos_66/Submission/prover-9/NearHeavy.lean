import Submission.HeavyKeys
import Submission.TileData
import Submission.PhysFixed
import Submission.ChartPeriods
import Submission.NearRows
import Submission.FrozenMean

/-! # From physical caps to the heavy part of the near graph -/

namespace Erdos66.Roll.HeavyKeys
open Finset ChartRows NearRows

/-- The raw parameter of a label in the whole guarded physical slot (unpack two guards). -/
def tileRaw (tiles : ℕ → Tile) (j L : ℕ) : ℕ :=
  (tiles j).raw (L / (tiles j).s / (tiles j).s)

theorem localCaps_of_tiles {c : Chart} (tiles : ℕ → Tile) {err : ℕ → ℝ}
    (hg : ∀ j, (tiles j).Good (err j)) (hslot : ∀ j, c.slot j = (tiles j).toSlot) :
    LocalCaps c (tileRaw tiles) := by
  intro j L R z
  rw [hslot j]
  let t := tiles j
  exact PhysFixed.wholeLabel_int_caps t.ppos t.hs z t.tag t.raw t.refineSet t.rawSet
    (fun x l hx => by simp [Tile.refineSet, hx])
    (fun x l hx => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [hx]⟩,
      by simp [Tile.rawAt, hx]⟩)
    (hg j).rawRoots (hg j).lightRoots L R

/-- The ordered edge cap on the entire near vertex set. -/
theorem W_cap {c : Chart} {raw : ℕ → ℕ → ℕ} (hcap : LocalCaps c raw)
    (k n : ℕ) (u v : Key) : W c k n u v ≤ 2 ^ (c.active u.i ∩ c.active v.i).card :=
  edge_le_two_pow_common hcap _ (filter_subset _ (antidiagonal n)) _ _

theorem W_uniform {c : Chart} {raw : ℕ → ℕ → ℕ} (hcap : LocalCaps c raw)
    {k n d : ℕ} (hlo : (c.active (k-1)).card ≤ d) (hhi : (c.active k).card ≤ d)
    {u v : Key} (hu : u ∈ V c k) : W c k n u v ≤ 2 ^ d := by
  have hst := mem_V_stage hu
  have hst' : u.i = k-1 ∨ u.i = k := by omega
  apply (W_cap hcap ..).trans (Nat.pow_le_pow_right (by decide) _)
  apply (card_le_card inter_subset_left).trans
  rcases hst' with hh|hh <;> rwa [hh]

/-- The upper-triangular score on edges with ordered multiplicity larger than one. -/
noncomputable def heavyCost (c : Chart) (k n : ℕ) (p : Key → ℝ) : ℝ :=
  ∑ e ∈ (upper (V c k)).filter (fun e => 1 < W c k n e.1 e.2),
    2 * (W c k n e.1 e.2 : ℝ) * p e.1 * p e.2

lemma value_eq_marginal (c : Chart) (p : Key → ℝ) (a : ℕ) :
    Mask.value p (c.key a) = Frozen.marginal c p a := by
  unfold Frozen.marginal
  cases c.key a <;> rfl

/-- Total fake mean of the near chart in the periodic-row normalization. -/
theorem baseline_eq_fakeMean (c : Chart) (p : Key → ℝ) (n : ℕ) :
    baseline c (c.stage n) n p = Frozen.fakeMean c p (fun _ _ => 1) n := by
  rw [baseline,sum_D_eq_Ico]
  simp [Frozen.fakeMean,Frozen.lower,Glue.window,value_eq_marginal]

/-- Indicator may for example be the physical `ChartMean.heavyFlag`; the only necessary
condition (on the given `n`) is equality with the indicator of clashing parameter digits. -/
theorem heavyCost_le_fakeMean {c : Chart} {raw : ℕ → ℕ → ℕ} (hcap : LocalCaps c raw)
    (p : Key → ℝ) (hp : ∀ u, 0 ≤ p u) (n : ℕ) :
    heavyCost c (c.stage n) n p ≤ Frozen.fakeMean c p (ChartMean.heavyFlag c raw) n := by
  classical
  let k := c.stage n
  let H (ab : ℕ × ℕ) := ChartMean.heavyKey c raw (c.keyAt (c.stage ab.1) ab.1)
    (c.keyAt (c.stage ab.2) ab.2)
  let T := (D c k n).filter H
  have hc (ab) (hm : ab ∈ D c k n) (u v) (hu : c.key ab.1 = some u) (hv : c.key ab.2 = some v)
      (hw : 1 < W c k n u v) : ab ∈ T := by
    apply mem_filter.mpr ⟨hm, ?_⟩
    apply (ChartMean.heavyKey_keyAt c raw _ _ _ _).2
    exact edge_gt_one_implies_mark hcap _ (filter_subset _ (antidiagonal n)) hw hu hv
  refine (heavyScore_le (k:=k) (c.lt_place_succ_stage n) T (filter_subset ..) hc p hp).trans_eq ?_
  dsimp only [T]
  rw [sum_filter,sum_D_eq_Ico]
  unfold Frozen.fakeMean Glue.window Frozen.lower
  apply sum_congr rfl; intro a _
  simp only [ChartMean.heavyFlag,H,value_eq_marginal,mul_ite,mul_one,mul_zero]

end Erdos66.Roll.HeavyKeys
