import Submission.ChartPalette

/-! # Two logarithmic scales in the coarse chart graph -/
namespace Erdos66.Roll.Chart
open Finset Real Filter
open scoped Classical Topology
variable (c : Chart)

/-- The actual canonical coarse stage partition. No stability of `lo` or `hi` is
assumed in taking this minimum and maximum. -/
def sides (k : ℕ) : Finset ℕ := {k-1,k}
def coarseLow29 (k : ℕ) := min (c.lo (k-1)) (c.lo k)
def coarseHigh29 (k : ℕ) := max (c.hi (k-1)) (c.hi k)
def supN (k : ℕ) := c.place (k+1)

lemma coarseLow29_le {k i : ℕ} (h : i∈sides k) : c.coarseLow29 k ≤ c.lo i := by
  simp only [sides, mem_insert, mem_singleton] at h; rcases h with rfl|rfl <;> simp [coarseLow29]
lemma le_coarseHigh29 {k i : ℕ} (h : i∈sides k) : c.hi i ≤ c.coarseHigh29 k := by
  simp only [sides, mem_insert, mem_singleton] at h; rcases h with rfl|rfl <;> simp [coarseHigh29]
lemma coarseHigh29_le (k : ℕ) : c.coarseHigh29 k ≤ k := max_le ((c.hhi _).trans (Nat.sub_le _ _)) (c.hhi _)
lemma card_sides_le (k : ℕ) : (sides k).card ≤ 2 := by
  exact (card_insert_le _ _).trans_eq (by simp)

/-- Real width `w` of a slot block, high mismatch bound `gap*w`, gross high suffix
bound `roof*w`. Includes both sides of a stage crossing; no smooth prime law is used.
Purely scalar inputs from the scheduling lemmas; the #keys/#ctx/Δ outputs count the
actual finite objects used in the independent graph concentration. -/
structure CutBudget (B : ℕ→Finset ℕ) (k : ℕ) (w roof gap : ℝ) : Prop where
  unit : 1 ≤ w
  low : ∀ i∈sides k, log (c.place (c.lo i)) ≤ w
  suffix : log (c.supN k) - log (c.place (c.coarseHigh29 k)) ≤ roof*w
  mismatch : ∀ i∈sides k, log (c.place (c.coarseHigh29 k)) - log (c.place (c.hi i)) ≤ gap*w
  labels : ∀ i∈sides k, log (c.labelCost B i) ≤ w

private lemma val_le_exp {m : ℕ} {a : ℝ} (h : log m ≤ a) : (m:ℝ) ≤ exp a := by
  by_cases hz : m = 0
  · subst m; exact_mod_cast (exp_pos a).le
  · have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    exact (le_of_eq (exp_log hm).symm).trans (exp_le_exp.mpr h)

private lemma quotient_le_exp {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {a : ℝ}
    (h : log m-log n ≤ a) : ((m/n : ℕ) : ℝ) ≤ exp a := by
  calc ((m/n : ℕ) : ℝ) ≤ (m:ℝ)/n := Nat.cast_div_le
       _ = exp (log m-log n) := by rw [exp_sub, exp_log (Nat.cast_pos.mpr hm), exp_log (Nat.cast_pos.mpr hn)]
       _ ≤ _ := exp_le_exp.mpr h

def degMax (B : ℕ→Finset ℕ) (k : ℕ) : ℕ :=
  4 * ∑ i∈sides k, c.extraCost B i (c.coarseLow29 k) (c.coarseHigh29 k)
def ctxSize (k : ℕ) := Fintype.card (c.Context (c.coarseLow29 k) (c.coarseHigh29 k) (c.supN k))
noncomputable def vertSize (k : ℕ) := (c.keysIn (sides k) (c.supN k)).card

theorem CutBudget.exp_bounds {B : ℕ→Finset ℕ} {k : ℕ} {w roof gap : ℝ} (hb : c.CutBudget B k w roof gap)
    (hB : c.Covers B) :
    (c.ctxSize k : ℝ) ≤ exp ((roof+2)*w) ∧ (c.degMax B k : ℝ) ≤ exp ((gap+5)*w) ∧
    (c.ctxSize k : ℝ) * c.vertSize k ≤ exp ((2*roof+gap+7)*w) := by
  let l := c.coarseLow29 k
  let h := c.coarseHigh29 k
  let N := c.supN k
  let I := sides k
  let X := ∑ i∈I, c.extraCost B i l h
  have hw := hb.unit
  have two : 2 ≤ exp w := by linarith [Real.add_one_le_exp w]
  have four : 4 ≤ exp (2*w) := by
    rw [two_mul,exp_add]; nlinarith [mul_self_le_mul_self (show (0:ℝ)≤2 by norm_num) two]
  have hN : c.place h ≤ N := c.strictMono_place.monotone ((c.coarseHigh29_le k).trans k.le_succ)
  have ehi := quotient_le_exp (c.place_pos _) (c.place_pos _) hb.suffix
  change ((N / c.place h : ℕ) : ℝ) ≤ exp (roof*w) at ehi
  have hOneNat : 1 ≤ N / c.place h := Nat.div_pos hN (c.place_pos _)
  have hOne : 1 ≤ exp (roof*w) := (show (1:ℝ) ≤ (N/c.place h:ℕ) by exact_mod_cast hOneNat).trans ehi
  have ebot : (c.place l:ℝ) ≤ exp w := by
    have hk : k∈sides k := by simp [sides]
    refine val_le_exp ((log_le_log (Nat.cast_pos.mpr (c.place_pos l)) ?_).trans (hb.low k hk))
    exact_mod_cast c.strictMono_place.monotone (c.coarseLow29_le hk)
  have ef : (c.ctxSize k : ℝ) ≤ exp ((roof+2)*w) := by
    rw [ctxSize, card_context, Nat.cast_mul, Nat.cast_add_one]
    have hp : (N/c.place h : ℕ) + (1:ℝ) ≤ 2*exp (roof*w) := by linarith
    calc (c.place l:ℝ) * ((N/c.place h:ℕ)+1:ℝ) ≤ exp w * (2*exp (roof*w)) := by gcongr
         _ ≤ exp w * (exp w * exp (roof*w)) := by gcongr
         _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring
  have per (i) (hi : i∈I) : (c.extraCost B i l h : ℝ) ≤ exp ((gap+2)*w) := by
    have hb₁ : ((c.place (c.lo i)/c.place l:ℕ):ℝ) ≤ exp w :=
      (show ((c.place (c.lo i)/c.place l:ℕ):ℝ) ≤ c.place (c.lo i) by exact_mod_cast (Nat.div_le_self (c.place (c.lo i)) (c.place l))).trans (val_le_exp (hb.low i hi))
    have hb₂ : ((c.place h / c.place (c.hi i):ℕ):ℝ) ≤ exp (gap*w) :=
      quotient_le_exp (c.place_pos _) (c.place_pos _) (hb.mismatch i hi)
    rw [extraCost, Nat.cast_mul, Nat.cast_mul]
    calc _ ≤ (exp w * exp (gap*w)) * exp w := by have := val_le_exp (hb.labels i hi); gcongr
         _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring
  have hX : (X:ℝ) ≤ exp ((gap+3)*w) := by
    simp only [X,Nat.cast_sum]
    calc ∑ i ∈ I, (c.extraCost B i l h:ℝ) ≤ ∑ _i∈I, exp ((gap+2)*w) := sum_le_sum per
         _ = (I.card:ℝ)*exp ((gap+2)*w) := by simp
         _ ≤ exp w * exp ((gap+2)*w) := by gcongr; exact (show (I.card:ℝ) ≤ 2 by exact_mod_cast card_sides_le k).trans two
         _ = _ := by rw [← exp_add]; congr 1; ring
  have ed : (c.degMax B k:ℝ) ≤ exp ((gap+5)*w) := by
    change ((4*X:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc (4:ℝ)*X ≤ exp (2*w)*exp ((gap+3)*w) := by gcongr
         _ = _ := by rw [← exp_add]; congr 1; ring
  let z := c.ctx l h N 0
  let v : Roll.Key := ⟨0,0,0,0⟩
  have hgeom := (c.keysIn_and_neighbors_le hB I l h N (fun _ hi => c.coarseLow29_le hi)
    (fun _ hi => c.le_coarseHigh29 hi) z v).1
  have eV : (c.vertSize k : ℝ) ≤ (c.ctxSize k : ℝ) * X := by
    change ((c.keysIn I N).card:ℝ) ≤ _
    rw [ctxSize,card_context, ← Nat.cast_mul]
    exact_mod_cast hgeom
  refine ⟨ef,ed,?_⟩
  calc (c.ctxSize k:ℝ)*c.vertSize k ≤ (exp ((roof+2)*w)) * (exp ((roof+2)*w)*exp ((gap+3)*w)) := by
         apply mul_le_mul ef (eV.trans (mul_le_mul ef hX (by positivity) (exp_pos _).le)) (by positivity) (exp_pos _).le
       _ = _ := by rw [←exp_add,←exp_add]; congr 1; ring

end Erdos66.Roll.Chart
