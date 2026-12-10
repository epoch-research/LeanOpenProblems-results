import Submission.ChartCyclic
import Submission.FrozenMean

/-! # Periodic-rows certificate for the physical chart's near expectations -/

namespace Erdos66.ChartMean
open Finset Roll

variable (c : Chart) (raw : ℕ → ℕ → ℕ)

def side (k : ℕ) (b : Bool) : ℕ := if b then k-1 else k

def span (k : ℕ) := max (c.hi (k-1)) (c.hi k)

@[simp] theorem place_span (n : ℕ) : c.place (span c (c.stage n)) = Frozen.periodBound c n :=
  c.strictMono_place.monotone.map_max ..

theorem side_le_span (k : ℕ) (b : Bool) : c.hi (side k b) ≤ span c k := by
  cases b
  · exact le_max_right ..
  · exact le_max_left ..

omit c raw in
private theorem piece_mem {n m p : ℕ} (hp : 0 < p) (u v : Bool) (a : ℕ) :
    a ∈ Glue.piece n m p u v ↔ m ≤ a ∧ a ≤ n ∧ m ≤ n-a ∧ decide (a < p) = u ∧ decide (n-a < p) = v := by
  cases u <;> cases v <;> simp [Glue.piece,Glue.start,Glue.stop] <;> omega

omit raw in
private theorem stage_side {n a : ℕ} (hm : Frozen.lower c n ≤ a) (han : a ≤ n) :
    c.stage a = side (c.stage n) (decide (a < Frozen.pivot c n)) := by
  have hpos : 0 < a := (c.place_pos _).trans_le hm
  by_cases hb : a < Frozen.pivot c n
  · simp only [hb, decide_true,side,if_true]
    have hk : c.stage n ≠ 0 := by
      intro e; simp only [Frozen.pivot,e,c.place_zero] at hb; omega
    exact (c.stage_eq_iff hpos).2 ⟨hm,by rwa [show c.stage n-1+1 = c.stage n by omega]⟩
  · simp only [hb, decide_false,side,Bool.false_eq_true,if_false]
    exact (c.stage_eq_iff hpos).2 ⟨le_of_not_gt hb,han.trans_lt (c.lt_place_succ_stage n)⟩

theorem piece_stages {n a : ℕ} {u v : Bool} (h : a ∈ Glue.piece n (Frozen.lower c n) (Frozen.pivot c n) u v) :
    a ≤ n ∧ 0 < a ∧ 0 < n-a ∧ c.stage a = side (c.stage n) u ∧ c.stage (n-a) = side (c.stage n) v := by
  obtain ⟨h1,h2,h3,rfl,rfl⟩ := (piece_mem (c.place_pos _) u v a).mp h
  exact ⟨h2,(c.place_pos _).trans_le h1,(c.place_pos _).trans_le h3,
    stage_side c h1 h2,stage_side c h3 (Nat.sub_le n a)⟩

open scoped Classical in
noncomputable def heavyFlag (n a : ℕ) : ℝ :=
  if heavyKey c raw (c.keyAt (c.stage a) a) (c.keyAt (c.stage (n-a)) (n-a)) then 1 else 0

theorem heavyFlag_nonneg (n a : ℕ) : 0 ≤ heavyFlag c raw n a := by unfold heavyFlag; split_ifs <;> norm_num

theorem heavyFlag_eq (n a : ℕ) : heavyFlag c raw n a =
    @ite _ (∃ t ∈ c.active (c.stage a) ∩ c.active (c.stage (n-a)), agrees c raw t (c.digit a t) (c.digit (n-a) t))
      (Classical.propDecidable _) 1 0 := by
  classical
  by_cases h : heavyKey c raw (c.keyAt (c.stage a) a) (c.keyAt (c.stage (n-a)) (n-a))
  · rw [heavyFlag, if_pos h, if_pos ((heavyKey_keyAt c raw ..).mp h)]
  · rw [heavyFlag, if_neg h, if_neg (fun hh => h ((heavyKey_keyAt c raw ..).mpr hh))]

omit raw in
private theorem normalized_eq (D : ℕ → ℝ) (hD : ∀ i, (D i)⁻¹ = normAt c i) (a : ℕ) (ha : 0 < a) :
    Frozen.normalized c D a = valueAt c (c.stage a) a := by
  classical
  unfold Frozen.normalized valueAt Chart.support
  by_cases h : c.validAt (c.stage a) a <;> simp [ha,h,hD]

theorem piece_row_eq (D : ℕ → ℝ) (hD : ∀ i, (D i)⁻¹ = normAt c i) (m : Bool) {n a : ℕ} {u v : Bool}
    (h : a ∈ Glue.piece n (Frozen.lower c n) (Frozen.pivot c n) u v) :
    Frozen.row c D (if m then heavyFlag c raw else fun _ _ => 1) n a =
    cycFn c raw (side (c.stage n) u) (side (c.stage n) v) (span c (c.stage n)) n m a := by
  classical
  obtain ⟨han,ha,hb,hu,hv⟩ := piece_stages c h
  rw [cycFn_eq c raw _ _ _ _ _ _ han (side_le_span c _ u) (side_le_span c _ v), ←hu, ←hv,
    Frozen.row, normalized_eq c D hD a ha, normalized_eq c D hD (n-a) hb]
  cases m <;> simp only [realPair, Bool.false_eq_true,if_true,if_false,false_and,true_and,mul_one]
  unfold heavyFlag
  split_ifs <;> simp_all

/-- The scalar input is simply the four unweighted full-period means, all sharing
one single period `c.place (span c (c.stage n))`. -/
theorem periods {D : ℕ → ℝ} (hD : ∀ i, (D i)⁻¹ = normAt c i) {n : ℕ} (mark : Bool) {σ E : ℝ}
    (havg : ∀ u v, |avg c raw (side (c.stage n) u) (side (c.stage n) v) (span c (c.stage n)) n mark - σ| ≤ E) :
    Frozen.Periods n (Frozen.lower c n) (Frozen.pivot c n) (Frozen.periodBound c n)
      (Frozen.row c D (if mark then heavyFlag c raw else fun _ _ => 1) n) σ E := by
  intro u v
  exact ⟨_, c.place_pos _, (place_span c n).le, _, cycFn_periodic c raw _ _ _ n mark,
    cycFn_nonneg c raw _ _ _ n mark, fun _ ha => piece_row_eq c raw D hD mark ha, havg u v⟩

theorem Laws.periods_total {D ε θ : ℕ → ℝ} {n : ℕ} {E : ℝ} (H : Laws c raw ε θ)
    (hD : ∀ i, (D i)⁻¹ = normAt c i) (he : ∀ t, ε t ∈ Set.Icc 0 1) (ht : ∀ t, 0 ≤ θ t)
    (hc : ∀ u v, let I := common c (side (c.stage n) u) (side (c.stage n) v)
      1-E ≤ ∏ t ∈ I, (1-ε t) ∧ (∏ t ∈ I, (1+ε t)) ≤ 1+E) :
    Frozen.Periods n (Frozen.lower c n) (Frozen.pivot c n) (Frozen.periodBound c n)
      (Frozen.row c D (fun _ _ => 1) n) 1 E := by
  apply periods c raw hD false; intro u v
  have ⟨L,U⟩ := H.avg_bounds c raw he ht _ (side (c.stage n) v) _ n (side_le_span c (c.stage n) u)
  have ⟨A,B⟩ := hc u v
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Laws.periods_marked {D ε θ : ℕ → ℝ} {n : ℕ} {E : ℝ} (H : Laws c raw ε θ)
    (hD : ∀ i, (D i)⁻¹ = normAt c i) (he : ∀ t, 0 ≤ ε t) (ht : ∀ t, 0 ≤ θ t)
    (hc : ∀ u v, let I := common c (side (c.stage n) u) (side (c.stage n) v)
      (∑ t ∈ I, θ t) * (∏ t ∈ I, (1+ε t)) ≤ E) :
    Frozen.Periods n (Frozen.lower c n) (Frozen.pivot c n) (Frozen.periodBound c n)
      (Frozen.row c D (heavyFlag c raw) n) 0 E := by
  apply periods c raw hD true; intro u v
  have h := H.avg_marked c raw he ht _ (side (c.stage n) v) _ n (side_le_span c (c.stage n) u)
  rw [sub_zero, abs_of_nonneg]
  · exact h.trans (hc u v)
  · exact div_nonneg (sum_nonneg fun _ _ => cycFn_nonneg ..) (Nat.cast_nonneg _)

end Erdos66.ChartMean
