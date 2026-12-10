import Submission.TileBudget

/-! # Cumulative budgets for a slowly varying rolling window

An arbitrary nondecreasing width cap `D` is allowed. A local entropy request is
paid for over the *whole* near window at once. Structural costs which do not
depend on the prime scale can instead be paid for by increasing a level delay.
-/

namespace Erdos66.Roll.Budget

open Finset

/-- The `l+2` allowance tolerates a two-level drop at a window boundary. -/
noncomputable def rate (D : ℕ → ℕ) (l : ℕ) : ℝ :=
  1 / (((D (l+2) : ℝ)+1) * ((l : ℝ)+3) * 2)

lemma rate_pos (D : ℕ → ℕ) (l : ℕ) : 0 < rate D l := by unfold rate; positivity

/-- Make the future structural multiplicities affordable by delaying a level, even
when its guards and palette are larger than any recursive bounds in the level. -/
def pastMax (cost : ℕ → ℕ) (r : ℕ) := max 1 ((range (r+1)).sup cost)

def structuralDelay (D cost : ℕ → ℕ) (r : ℕ) : ℕ :=
  (pastMax cost r)^(D r*(r+1))

private lemma pastMax_ge {cost : ℕ → ℕ} {j r : ℕ} (h : j ≤ r) : cost j ≤ pastMax cost r :=
  (Finset.le_sup (f := cost) (mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_max_right ..)

/-- This bound also applies to a list of repeated factors after indexing the factors
by their positions. Only their number, not the maximum index, is charged. -/
theorem prod_le_root {α : Type*} (I : Finset α) {D cost : ℕ → ℕ}
    {level value : α → ℕ} {r : ℕ} {L : ℝ}
    (hd : I.card ≤ D r) (hlev : ∀ j ∈ I, level j ≤ r)
    (hval : ∀ j ∈ I, value j ≤ cost (level j))
    (hL : (structuralDelay D cost r : ℝ) ≤ L) :
    ((∏ j ∈ I, value j : ℕ) : ℝ) ≤ L ^ (((r:ℝ)+1)⁻¹) := by
  have hM : 1 ≤ pastMax cost r := le_max_left ..
  have hb := I.prod_le_pow_card value (pastMax cost r) (fun j hj =>
    (hval j hj).trans (pastMax_ge (hlev j hj)))
  have hpow := pow_le_pow_left' (hb.trans (pow_le_pow_right₀ hM hd)) (r+1)
  rw [← pow_mul] at hpow
  have hreal : ((∏ j ∈ I, value j : ℕ) : ℝ)^(r+1) ≤ L := by
    apply le_trans _ hL
    exact_mod_cast hpow
  have hL₀ : 0 ≤ L := (Nat.cast_nonneg _).trans hL
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) hL₀ (by positivity)).2
  simpa only [← Nat.cast_add_one (R := ℝ) r, Real.rpow_natCast] using hreal

/-- Sum any expenditure controlled at local `rate`. Applies separately to target
codes or label costs, even if some associated palette has size zero. -/
theorem sum_window {α : Type*} (I : Finset α) {D : ℕ → ℕ} (hD : Monotone D)
    {level : α → ℕ} {w cost : α → ℝ} {r : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (hd : I.card ≤ D r) (hlev : ∀ j ∈ I, r ≤ level j+2)
    (hw : ∀ j ∈ I, w j ≤ W) (hc : ∀ j ∈ I, cost j ≤ rate D (level j)*w j) :
    ∑ j ∈ I, cost j ≤ W / (2*((r:ℝ)+1)) := by
  let den : ℝ := 2*((r:ℝ)+1)
  have hden : 0 < den := by dsimp [den]; positivity
  have hr (j : α) (hj : j∈I) : rate D (level j) ≤ 1 / (((D r:ℝ)+1)*den) := by
    unfold rate
    apply one_div_le_one_div_of_le (by positivity)
    have hD' : (D r:ℝ)+1 ≤ (D (level j+2):ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (hD (hlev j hj))
    have hR' : (r:ℝ)+1 ≤ (level j:ℝ)+3 := by exact_mod_cast Nat.succ_le_succ (hlev j hj)
    calc
      _ = (((D r:ℝ)+1)*((r:ℝ)+1))*2 := by dsimp [den]; ring
      _ ≤ _ := by gcongr
  calc
    ∑ j ∈ I, cost j ≤ ∑ _j ∈ I, (1/(((D r:ℝ)+1)*den))*W := by
      apply sum_le_sum; intro j hj
      exact (hc j hj).trans ((mul_le_mul_of_nonneg_left (hw j hj) (rate_pos _ _).le).trans
        (mul_le_mul_of_nonneg_right (hr j hj) hW))
    _ = ((I.card:ℝ) / ((D r:ℝ)+1)) * (W/den) := by simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ W / den := by
      apply mul_le_of_le_one_left (div_nonneg hW hden.le)
      exact (div_le_one (by positivity)).mpr ((Nat.cast_le.mpr hd).trans (by linarith))

/-- `w/2` in particular, as required by the coarse graph counting. -/
theorem sum_window_half {α : Type*} (I : Finset α) {D : ℕ → ℕ} (hD : Monotone D)
    {level : α → ℕ} {w cost : α → ℝ} {r : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (hd : I.card ≤ D r) (hlev : ∀ j ∈ I, r ≤ level j+2)
    (hw : ∀ j ∈ I, w j ≤ W) (hc : ∀ j ∈ I, cost j ≤ rate D (level j)*w j) :
    ∑ j ∈ I, cost j ≤ W / 2 :=
  (sum_window I hD hW hd hlev hw hc).trans (div_le_div_of_nonneg_left hW (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) r]))

/-- Slot-level data with the costs of the upcoming chart consumers already exposed.
The same raw cap is used when subsequently inflating the delay. -/
structure SuppliedAt (D Kcap guard : ℕ → ℕ) (err : ℕ → ℝ) (l : ℕ) (w : ℝ) (t : Tile) : Prop where
  guard_eq : t.s = guard l
  cap : t.K ≤ Kcap l
  prime : w ≤ Real.log t.p ∧ Real.log t.p ≤ 10*w
  radix : w ≤ Real.log t.radix ∧ Real.log t.radix ≤ 22*w
  labels : Real.log t.labelCost ≤ rate D l * w
  desc : Real.log t.descriptorCost ≤ rate D l * w
  good : t.Good (err l)

/-- Gives the simultaneous level thresholds before a particular dyadic schedule is
chosen. `extra` may depend on the *entire* resulting cap function: this is what
allows the far-endpoint, loop, and concentration delays to be added afterwards. -/
theorem exists_level_supply (supply : FixedRawSupply)
    (D guard : ℕ → ℕ) (err : ℕ → ℝ) (hg : ∀ l, 2 ≤ guard l) (he : ∀ l, 0 < err l)
    (extra : (ℕ → ℕ) → ℕ → ℝ) :
    ∃ Kcap : ℕ → ℕ, ∃ T : ℕ → ℝ, (∀ l, 1 ≤ T l) ∧ (∀ l, extra Kcap l ≤ T l) ∧
      ∀ l w, T l ≤ w → ∃ t : Tile, SuppliedAt D Kcap guard err l w t := by
  classical
  choose Kcap hcaps using (fun l : ℕ => supply.budgeted (err l) (he l) (guard l) (hg l))
  choose U hU h using (fun l => hcaps l (rate D l) (rate_pos D l))
  let T (l : ℕ) : ℝ := max (U l) (max (extra Kcap l) (Real.log (guard l)))
  refine ⟨Kcap,T,fun l => (hU l).trans (le_max_left ..),
    fun _ => (le_max_left ..).trans (le_max_right ..),fun l w hw => ?_⟩
  obtain ⟨t, hs, hK, hp1, hp2, hc, hl, ht⟩ := h l w ((le_max_left ..).trans hw)
  have hlog : Real.log t.radix = 2*(Real.log t.p + Real.log t.s) := by
    simp only [Tile.radix, Nat.cast_pow, Nat.cast_mul, Real.log_pow, Nat.cast_ofNat,
      Real.log_mul (ne_of_gt (Nat.cast_pos.mpr t.ppos : (0:ℝ)<_))
        (ne_of_gt (Nat.cast_pos.mpr t.spos : (0:ℝ)<_))]
  have hs1 : Real.log t.s ≤ w := hs ▸ (le_max_right ..).trans ((le_max_right ..).trans hw)
  refine ⟨t, ⟨hs,hK,⟨hp1,hp2⟩,?_,hl,hc,ht⟩⟩
  rw [hlog]; constructor <;> linarith [Real.log_natCast_nonneg t.s,Real.log_natCast_nonneg t.p]

/-- Whole-window handoff for coarse and fine descriptors. `I` can be an active
window of either adjacent stage, or a subset such as the active-band intersection. -/
theorem supplied_window (I : Finset ℕ) {D Kcap guard : ℕ → ℕ} {err : ℕ → ℝ}
    {level : ℕ → ℕ} {w : ℕ → ℝ} {tile : ℕ → Tile} {r : ℕ} {W : ℝ}
    (hD : Monotone D) (hW : 0 ≤ W) (hd : I.card ≤ D r)
    (hlev : ∀ j ∈ I, r ≤ level j + 2) (hw : ∀ j ∈ I, w j ≤ W)
    (h : ∀ j ∈ I, SuppliedAt D Kcap guard err (level j) (w j) (tile j)) :
    (∑ j ∈ I, Real.log (tile j).labelCost) ≤ W/2 ∧
    (∑ j ∈ I, Real.log (tile j).descriptorCost) ≤ W/(2*((r:ℝ)+1)) :=
  ⟨sum_window_half I hD hW hd hlev hw (fun j hj => (h j hj).labels),
   sum_window I hD hW hd hlev hw (fun j hj => (h j hj).desc)⟩

end Erdos66.Roll.Budget
