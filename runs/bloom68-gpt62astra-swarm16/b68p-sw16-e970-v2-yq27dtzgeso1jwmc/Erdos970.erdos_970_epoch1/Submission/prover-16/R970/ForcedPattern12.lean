import Submission.R970.PrimeRect12
import Submission.R970.MeshScales12

/-! # Forced-pattern probability in the (unaltered) rising-prime flow

`mark` is only a predicate on words of the ordinary, fully normalized kernel.
All request parameters are evaluated at the **initial height of the block**;
the admissibility and normalizers use the changing physical state instead.
-/
namespace Forced12
open Finset Real Filter Flow6 LowerFlow12
open scoped Classical
noncomputable section

def mark {C : ℝ} (s : ℕ) (η : ℝ) (x : Reg C) (w : List Pair) := w ∈ pattern s η x.Y

/-- Physical log-prime updates, also meaningful at starts below the tilt threshold. -/
def Physical : ℝ → ℝ → List Pair → Prop
  | _,_,[] => True
  | y,t,e::w => e ∈ choices y t ∧ Physical (y+ell e.1+ell e.2) (ell e.2) w

/-- Each suffix of a requested rectangle passes the cube test at its changing state.
No first Mertens, stochastic normalization, or lower bound on the old t is needed here. -/
theorem rect_physical {s : ℕ} {η Y : ℝ} (hη : 0 < η) (hY : 0 < Y) (n i : ℕ)
    (y t : ℝ) (hcur : Y ≤ y) (ht : 0 < n → t < bot s i * Y) (hslots : i+2*n ≤ s+3)
    {w : List Pair} (hw : w ∈ rect (axis s η Y) n i) : Physical y t w := by
  induction n generalizing i y t w with
  | zero => simp only [rect,mem_singleton] at hw; subst w; trivial
  | succ n ih =>
    cases w with
    | nil => simp [rect] at hw
    | cons e w =>
      simp only [rect,cons_mem_consUnion,mem_product] at hw
      obtain ⟨⟨hp,hq⟩,hw⟩ := hw
      obtain ⟨hp',hpl,hpu⟩ := axis_log hη hp
      obtain ⟨hq',hql,hqu⟩ := axis_log hη hq
      have hi : i+1 < s+3 := by omega
      have hb := mul_le_mul_of_nonneg_right (span (s:=s) (i:=i) (by omega)).1 hY.le
      have hc := mul_le_mul_of_nonneg_right (span hi).2 hY.le
      have hbc := mul_lt_mul_of_pos_right (slot_gap (show i < i+1 by omega) hi) hY
      have hprev := ht (by omega)
      have had : e ∈ choices y t := mem_choices.mpr ⟨mem_band.mpr ⟨hp',hprev.trans_le hpl,
        by linarith only [hcur,hpu,hbc,hql,hqu,hc,hY]⟩,mem_band.mpr ⟨hq',hpu.trans (hbc.trans_le hql),
        by linarith only [hb,hpl,hqu,hc,hcur,hY]⟩⟩
      refine ⟨had,ih (i+2) _ _ ?_ ?_ (by omega) hw⟩
      · linarith only [hcur,hb,hpl,hpu,hbc,hql,hY]
      · intro hn
        exact hqu.trans (mul_lt_mul_of_pos_right (slot_gap (show i+1 < i+2 by omega) (by omega)) hY)

theorem pattern_physical {s : ℕ} (hs : Odd s) {η Y t : ℝ} (hη : 0 < η) (hy : 0 < Y)
    (ht : 3*t ≤ Y) {w : List Pair} (hw : w ∈ pattern s η Y) : Physical Y t w := by
  apply rect_physical hη hy (steps s) 0 Y t le_rfl _ (by rw [twice_steps hs]; omega) hw
  intro _; have hbot := mul_le_mul_of_nonneg_right (span (s:=s) (i:=0) (by omega)).1 hy.le
  linarith only [ht,hy,hbot]

lemma valid_iff_physical {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) (x : Reg C) (w : List Pair) :
    (primeFlow hC hM).Valid x w ↔ Physical x.Y x.t w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    change (e ∈ choices x.Y x.t ∧ (primeFlow hC hM).Valid (next x e) w) ↔ _
    by_cases he : e ∈ choices x.Y x.t <;> simp [Physical,he,ih]

theorem pattern_valid {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {η : ℝ} (hη : 0 < η) (x : Reg C) {w : List Pair} (hw : mark s η x w) :
    (primeFlow hC hM).Valid x w := (valid_iff_physical ..).2
  (pattern_physical hs hη ((primeFlow hC hM).Y_pos x) x.regular hw)

theorem filter_words_eq {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {η : ℝ} (hη : 0 < η) (x : Reg C) :
    ((primeFlow hC hM).words (steps s) x).filter (mark s η x) = pattern s η x.Y := by
  ext w; rw [mem_filter]; constructor
  · exact And.right
  · intro hw
    have hl := ((mem_rect (axis s η x.Y) (steps s) 0 w).1 hw).1
    exact ⟨((primeFlow hC hM).mem_words ..).2 ⟨hl,pattern_valid hC hM hs hη x hw⟩,hw⟩

/-- On true admissible edges, record all four inequalities/updates needed for replay. -/
theorem true_step {C : ℝ} {x : Reg C} {e : Pair} (he : e ∈ choices x.Y x.t) :
    x.t < ell e.1 ∧ ell e.1 < ell e.2 ∧ 2*ell e.2 ≤ x.Y+ell e.1 ∧
    (next x e).Y = x.Y+ell e.1+ell e.2 ∧ (next x e).t = ell e.2 := by
  obtain ⟨hp,hq⟩ := mem_choices.mp he
  exact ⟨(mem_band.mp hp).2.1,(mem_band.mp hq).2.1,by linarith only [(mem_band.mp hq).2.2],next_Y he,next_t he⟩

theorem pattern_sorted {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {η : ℝ} (hη : 0 < η) (x : Reg C) {w : List Pair} (hw : mark s η x w) :
    (∀ p ∈ Pairs.primes w, p.Prime ∧ x.t < ell p) ∧ (Pairs.primes w).Pairwise (· < ·) :=
  (primeLabels hC hM).valid_primes x (pattern_valid hC hM hs hη x hw)

/-- This regular-state lower bound even holds without a rectangle restriction. -/
theorem endpoint_tilt {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) (x : Reg C) {w : List Pair}
    (hw : (primeFlow hC hM).Valid x w) : x.Y/2 ≤ (primeFlow hC hM).phi ((primeFlow hC hM).last x w) := by
  induction w generalizing x with
  | nil =>
    have ht : 0 < x.t := (primeFlow hC hM).t_pos x
    have hy : 0 < x.Y := (primeFlow hC hM).Y_pos x
    have hl : x.Y ≤ phi x.Y x.t := (le_div_iff₀ ht).mpr (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr x.regular) hy.le,sq_nonneg x.t])
    exact (div_le_div_of_nonneg_right hl (by norm_num)).trans (tilted_pair_control hC hM x.ht x.regular).2.1
  | cons e w ih =>
    obtain ⟨he,hw⟩ := hw
    apply le_trans _ (ih _ hw)
    have h := (primeFlow hC hM).advance x e he
    change x.Y+1 ≤ (next x e).Y at h
    change x.Y/2 ≤ (next x e).Y/2; linarith only [h]

/-- Exact rectangle mass as an integration interface; pay `2^m` only on these m steps. -/
theorem reciprocal_to_prob {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {η : ℝ} (hη : 0 < η) (x : Reg C) :
    let D := primeFlow hC hM
    (∑ w ∈ pattern s η x.Y, D.raw w)*(x.Y/2) ≤ (2^steps s * D.phi x)*D.q (steps s) (mark s η) x := by
  let D := primeFlow hC hM
  have hf := filter_words_eq hC hM hs hη x
  have h := D.local_tilt_sum (primeFlow_K_le hC hM) (steps s) (mark s η) x
  change (D.words (steps s) x).filter (mark s η x) = _ at hf
  rw [hf] at h
  refine le_trans ?_ h
  rw [sum_mul]; apply sum_le_sum; intro w hw
  have hn : 0 ≤ D.raw w := by
    rw [(primeLabels hC hM).raw_recip]; positivity
  exact mul_le_mul_of_nonneg_left (endpoint_tilt hC hM x (pattern_valid hC hM hs hη x hw)) hn

/-- Finite forced-pattern probability, with only explicit scale inequalities as parameters. -/
theorem success {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {η : ℝ} (x : Reg C) (h : Ready C (width s) η x.Y) :
    successFloor s*x.t/x.Y ≤ (primeFlow hC hM).q (steps s) (mark s η) x := by
  let D := primeFlow hC hM
  let Q := D.q (steps s) (mark s η) x
  have hQ : 0 ≤ Q := by dsimp [Q]; rw [D.q_eq_sum]; exact sum_nonneg fun _ _ => D.prob_nn ..
  have hy : 0 < x.Y := D.Y_pos x
  have ht : 0 < x.t := D.t_pos x
  have hp : 0 < (2:ℝ)^steps s := by positivity
  have hraw := mul_le_mul_of_nonneg_right (pattern_raw hC hM hs h) (show 0 ≤ x.Y/2 by positivity)
  have hbound := hraw.trans (reciprocal_to_prob hC hM hs h.meshpos x)
  have hphi : D.phi x ≤ x.Y^2/x.t := D.phi_cap x
  have hend := hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi hp.le) hQ)
  calc successFloor s*x.t/x.Y = (rawFloor s*(x.Y/2))/(2^steps s*(x.Y^2/x.t)) := by
          dsimp [successFloor]; field_simp
       _ ≤ Q := (div_le_iff₀ (by positivity)).mpr (by linarith only [hend])

/-- Direct local input for p12's m-step occupation theorem. Uniform in the regular start. -/
theorem eventually_success {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {Cg : ℝ} (hg : 0 ≤ Cg) : ∀ᶠ L : ℝ in atTop, ∀ x : Reg C, floorY L ≤ x.Y → x.Y ≤ ceilY L →
    successFloor s*x.t/x.Y ≤ ∑ w ∈ ((primeFlow hC hM).words (steps s) x).filter (mark s (mesh Cg L) x),
      (primeFlow hC hM).prob x w := by
  filter_upwards [eventually_ready C (width_pos s) hg] with L h x hl hu
  simpa only [Flow.q_eq_sum] using success hC hM hs x (h x.Y hl hu)

end
end Forced12
