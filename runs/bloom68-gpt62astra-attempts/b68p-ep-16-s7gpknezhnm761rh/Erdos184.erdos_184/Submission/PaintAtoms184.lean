import Submission.SmoothMass184
import Submission.PaintLaw184

/-! The active-left and inventory tests for a smoothed key. A special port is
omitted from the tested support, so no influence bound at that port is needed. -/
namespace EG184.Painting

noncomputable section
open Finset Label184 Smoothing
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} (J : Scene V t) (B : Smooth J) (k : Key V)

/-- `none` checks the active-left cap; `some g` checks the inventory on side `g`. -/
def KeyGood (kind : Option Bool) (col : V → Fin 5) : Prop := match kind with
  | none => 10^10 * J.mass ((J.atoms B.Z B.H k).filter (fun a => a.1 ∈ active J B.Z col)) ≤ J.W B.Z B.H k
  | some g => J.W B.Z B.H k ≤ 500 * J.mass (offers J B.Z B.H col k g)

private def support (kind : Option Bool) (a : Tri V) : Finset V := match kind with
  | none => {a.1}
  | some _ => if ordinary k.2 then {a.1, a.2.1, a.2.2} else {a.1, a.2.1}

private def sought : Option Bool → Fin 5 | none => 0 | some g => Mcol g

private def box (kind : Option Bool) : (V → Fin 5) → ℝ :=
  weightedCount (J.atoms B.Z B.H k) J.wt
    (fun a col => ∀ v ∈ support k kind a, col v = sought kind)

private theorem support_card (kind : Option Bool) (a : Tri V) : (support k kind a).card ≤ 3 := by
  cases kind with
  | none => simp [support]
  | some g =>
    by_cases h : ordinary k.2
    · simpa only [support, if_pos h] using (card_le_three (a := a.1) (b := a.2.1) (c := a.2.2))
    · exact (show (support k (some g) a).card ≤ 2 by simpa only [support, if_neg h] using
        (card_le_two (a := a.1) (b := a.2.1))).trans (by decide)

private theorem point_incident (A : Finset (Tri V)) (f : Tri V → V) (v : V) :
    incident A J.wt (fun a => {f a}) v = J.mass (A.filter fun a => f a = v) := by
  rw [incident_of_nonneg _ _ _ _ (fun a _ => wt_nonneg J a)]
  apply sum_congr _ (fun _ _ => rfl)
  ext a; simp [eq_comm]

private theorem incident_insert {A : Type*} (s : Finset A) (w : A → ℝ) (f : A → V)
    (tail : A → Finset V) (v : V) :
    incident s w (fun a => insert (f a) (tail a)) v ≤
      incident s w (fun a => {f a}) v + incident s w tail v := by
  simp only [incident, sum_filter, mem_insert, mem_singleton, ← sum_add_distrib]
  apply sum_le_sum; intro a _
  by_cases he : v = f a <;> by_cases hv : v ∈ tail a <;> simp [he, hv] <;> positivity

/-- Sum the smooth fiber bounds only at coordinates actually queried. -/
private theorem load_bound (ht : 0 < t) (hk : k ∈ J.keys B.H) (kind : Option Bool) (v : V) :
    incident (J.atoms B.Z B.H k) J.wt (support k kind) v ≤ 3 * (J.W B.Z B.H k / (t : ℝ)^200) := by
  let A := J.atoms B.Z B.H k
  let W := J.W B.Z B.H k
  let d := (t : ℝ)^200
  let I (s : Tri V → Finset V) := incident A J.wt s v
  have hd : 0 < d := pow_pos (Nat.cast_pos.mpr ht) _
  have hw : 0 ≤ W/d := div_nonneg (mass_nonneg J A) hd.le
  have point (f : Tri V → V) (h : d * J.mass (A.filter fun a => f a = v) ≤ W) :
      I (fun a => {f a}) ≤ W/d := by
    apply (le_div_iff₀ hd).mpr
    simpa only [I, point_incident, mul_comm _ d] using h
  have hl := point (fun a => a.1) (B.left k hk v)
  have hm := point (fun a => a.2.1) (B.middle k hk v)
  cases kind with
  | none => exact hl.trans (by linarith only [hw])
  | some g =>
    change incident A J.wt (fun a => if ordinary k.2 then {a.1,a.2.1,a.2.2} else {a.1,a.2.1}) v ≤ 3*(W/d)
    by_cases ho : ordinary k.2
    · have hr := point (fun a => a.2.2) (B.last k hk ho v)
      have hmr := (incident_insert A J.wt (fun a => a.2.1) (fun a => {a.2.2}) v).trans (add_le_add hm hr)
      simp only [if_pos ho]
      exact (incident_insert A J.wt (fun a => a.1) (fun a => {a.2.1,a.2.2}) v).trans
        ((add_le_add hl hmr).trans (by linarith))
    · simp only [if_neg ho]
      exact (incident_insert A J.wt (fun a => a.1) (fun a => {a.2.1}) v).trans
        ((add_le_add hl hm).trans (by change W/d + W/d ≤ 3*(W/d); linarith only [hw]))

private theorem mean_box [Fintype V] (kind : Option Bool) :
    (paintLaw V).mean (box J B k kind) = ∑ a ∈ J.atoms B.Z B.H k,
      J.wt a * colors.mass (sought kind) ^ (support k kind a).card := by
  unfold box
  rw [mean_weightedBoxes (fun _ : V => colors) _ _ (support k kind) (fun _ _ i => i = sought kind)]
  simp only [Law.prob_eq_mass, prod_const]

private theorem mean_left [Fintype V] : (paintLaw V).mean (box J B k none) = J.W B.Z B.H k * bias := by
  simp [mean_box, support, sought, mass_zero, Scene.W, Scene.mass, sum_mul]

/-- Since all constraints request the *same* color, at most three distinct
constraints give a lower bound by its cubed probability (also for a hub). -/
private theorem mean_offer [Fintype V] (g : Bool) :
    J.W B.Z B.H k * ((249 : ℝ)/1000)^3 ≤ (paintLaw V).mean (box J B k (some g)) := by
  have hc : sought (some g) ≠ 0 := by cases g <;> decide
  rw [mean_box, Scene.W, Scene.mass, sum_mul]
  apply sum_le_sum; intro a _
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg J a)
  rw [mass_other hc]
  exact (show ((249 : ℝ)/1000)^3 ≤ ((1-bias)/4)^3 by norm_num [bias]).trans
    (pow_le_pow_of_le_one (by norm_num [bias]) (by norm_num [bias]) (support_card k (some g) a))

private theorem left_le_box (col : V → Fin 5) :
    J.mass ((J.atoms B.Z B.H k).filter (fun a => a.1 ∈ active J B.Z col)) ≤ box J B k none col := by
  have he : box J B k none col = J.mass ((J.atoms B.Z B.H k).filter fun a => col a.1 = 0) := by
    simp [box, weightedCount, support, sought, Scene.mass, sum_filter]
  rw [he]; apply mass_mono J
  intro a ha; obtain ⟨ha, hx⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, (mem_filter.mp hx).2⟩

private theorem box_offers (g : Bool) (col : V → Fin 5) :
    box J B k (some g) col = J.mass (offers J B.Z B.H col k g) := by
  by_cases ho : ordinary k.2 <;>
    simp [box, weightedCount, support, sought, Scene.mass, offers, sum_filter, ho]

private theorem good_of_close [Fintype V] (kind : Option Bool) (col : V → Fin 5)
    (h : |box J B k kind col - (paintLaw V).mean (box J B k kind)| < bias * J.W B.Z B.H k) :
    KeyGood J B k kind col := by
  have hw := mass_nonneg J (J.atoms B.Z B.H k)
  change 0 ≤ J.W B.Z B.H k at hw
  cases kind with
  | none =>
    have h' := (abs_lt.mp h).2
    rw [mean_left] at h'
    dsimp only [bias] at h'
    unfold KeyGood
    linarith only [h', left_le_box J B k col, hw]
  | some g =>
    have h' := (abs_lt.mp h).1
    rw [box_offers J B k g col] at h'
    dsimp only [bias] at h'
    unfold KeyGood
    linarith only [h', mean_offer J B k g, hw]

private theorem good_of_zero (hz : J.W B.Z B.H k = 0) (kind : Option Bool) (col : V → Fin 5) :
    KeyGood J B k kind col := by
  cases kind with
  | none =>
    have h : J.mass ((J.atoms B.Z B.H k).filter (fun a => a.1 ∈ active J B.Z col)) ≤ J.W B.Z B.H k :=
      mass_mono J (filter_subset ..)
    unfold KeyGood; rw [hz] at h ⊢; linarith only [h]
  | some g =>
    unfold KeyGood; rw [hz]; exact mul_nonneg (by norm_num) (mass_nonneg J _)

/-- Uniform two-sided estimate for either key test. Zero-mass classes pass
identically; for positive mass the relative deviation cancels the class mass. -/
theorem key_tail [Fintype V] (ht : 0 < t) (hk : k ∈ J.keys B.H) (kind : Option Bool) :
    (paintLaw V).prob (fun col => ¬ KeyGood J B k kind col) ≤ 2 * decay t := by
  let W := J.W B.Z B.H k
  let d := (t : ℝ)^200
  have hd : 0 < d := pow_pos (Nat.cast_pos.mpr ht) _
  have hw : 0 ≤ W := mass_nonneg J _
  rcases hw.eq_or_lt with hz | hpos
  · simp only [good_of_zero J B k hz.symm kind, not_true_eq_false, Law.prob, if_false, Law.mean_const]
    exact mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hloc (a : Tri V) : DependsOn (fun col : V → Fin 5 => ∀ v ∈ support k kind a, col v = sought kind)
      (support k kind a) := by
    intro x y hxy
    apply propext; exact ⟨fun h v hv => (hxy v hv).symm.trans (h v hv),
      fun h v hv => (hxy v hv).trans (h v hv)⟩
  have h := weightedCount_tail (fun _ : V => colors) (J.atoms B.Z B.H k) J.wt (support k kind) _
    (fun a _ => hloc a) (k := 3) (m := 3*(W/d)) (ε := bias*W) (by positivity)
    (fun a _ => support_card k kind a) (load_bound J B k ht hk kind) (by dsimp [bias]; positivity)
  rw [sum_congr rfl (fun a _ => abs_of_nonneg (wt_nonneg J a))] at h
  change (paintLaw V).prob (fun x => bias*W ≤ |box J B k kind x - (paintLaw V).mean (box J B k kind)|) ≤
    2 * Real.exp (-2*(bias*W)^2 / (3*(3*(W/d))*W)) at h
  apply (prob_mono _ (fun x hbad => le_of_not_gt (fun hc => hbad (good_of_close J B k kind x hc)))).trans
    (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
  change -2*(bias*W)^2 / (3*(3*(W/d))*W) ≤ -(d / 10^26)
  calc
    _ = -(2*bias^2/9*d) := by field_simp [hpos.ne', hd.ne']; ring
    _ ≤ _ := by dsimp only [bias]; linarith only [hd.le]

end
end EG184.Painting
