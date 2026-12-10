import Submission.R970.LowerFlow12

/-! # Finite first-success hazard, charged against the preceding completed batch -/
namespace LowerFlow12
open Finset Real
open scoped Classical
noncomputable section
variable {S C : Type*}
namespace Flow
variable (D : Flow S C)

def B (m : ℕ) : ℝ := 3^m
def rate (m : ℕ) (c : ℝ) := c / (2 * m * B m)
lemma B_pos (m : ℕ) : 0 < B m := by unfold B; positivity
lemma B_one (m : ℕ) : 1 ≤ B m := by unfold B; exact one_le_pow₀ (by norm_num)
lemma rate_pos {m : ℕ} {c : ℝ} (hm : 0 < m) (hc : 0 < c) : 0 < rate m c := by
  unfold rate; have := B_pos m; positivity

/-- Geometry at the endpoint of an arbitrary batch of actual edges. -/
lemma word_geom (m : ℕ) (x : S) {w : List C} (hw : w ∈ D.words m x) :
    D.Y x + m ≤ D.Y (D.last x w) ∧ D.Y (D.last x w) ≤ B m * D.Y x ∧
    D.Y (D.last x w) - D.Y x ≤ 2*m*D.t (D.last x w) ∧ D.t x ≤ D.t (D.last x w) := by
  induction m generalizing x w with
  | zero => simp [words] at hw; subst w; simp [last,B]
  | succ n ih =>
    cases w with
    | nil => simp [words] at hw
    | cons a w =>
      obtain ⟨ha, hw⟩ := (cons_mem_consUnion ..).1 hw
      obtain ⟨h1,h2,h3,h4⟩ := ih (D.next x a) hw
      have ha1 := D.advance x a ha; have ha2 := D.triple x a ha
      have ha3 := D.inc x a ha; have ha4 := D.mono_t x a ha
      refine ⟨?_,?_,?_,ha4.trans h4⟩
      · simp only [last,Nat.cast_succ]; linarith
      · apply h2.trans
        simpa only [B,pow_succ,mul_assoc] using mul_le_mul_of_nonneg_left ha2 (B_pos n).le
      · simp only [last,Nat.cast_succ]; linarith

lemma log_growth (m : ℕ) (x : S) {w : List C} (hw : w ∈ D.words m x) :
    log (D.Y (D.last x w)) - log (D.Y x) ≤ log (B m) := by
  have h := Real.log_le_log (D.Y_pos _) (D.word_geom m x hw).2.1
  rw [Real.log_mul (B_pos _).ne' (D.Y_pos _).ne'] at h; linarith

/-- The charge is at the ARRIVAL, not the departure. -/
lemma prev_charge {m : ℕ} {c : ℝ} (hm : 0 < m) (hc : 0 < c) (x : S) {w : List C}
    (hw : w ∈ D.words m x) :
    rate m c * (log (D.Y (D.last x w)) - log (D.Y x)) ≤ c * D.t (D.last x w) / D.Y (D.last x w) := by
  let z := D.last x w
  obtain ⟨_,hB,hinc,_⟩ := D.word_geom m x hw
  have hlog := Real.log_le_sub_one_of_pos (div_pos (D.Y_pos z) (D.Y_pos x))
  rw [Real.log_div (D.Y_pos _).ne' (D.Y_pos _).ne'] at hlog
  have hA : log (D.Y z) - log (D.Y x) ≤ (D.Y z - D.Y x)/D.Y x := by
    simpa [sub_div,(D.Y_pos _).ne'] using hlog
  have hnum : (D.Y z - D.Y x)/D.Y x ≤ (2*m*D.t z)/D.Y x := div_le_div_of_nonneg_right hinc (D.Y_pos _).le
  have hden : (2*m*D.t z)/D.Y x ≤ (2*m*B m*D.t z)/D.Y z := by
    apply (div_le_div_iff₀ (D.Y_pos _) (D.Y_pos _)).2
    have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*m*D.t z by have := D.t_pos z; positivity)
    dsimp only [z] at *; linarith only [h]
  calc _ ≤ rate m c * ((2*m*B m*D.t z)/D.Y z) :=
          mul_le_mul_of_nonneg_left ((hA.trans hnum).trans hden) (rate_pos hm hc).le
       _ = _ := by have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
                   dsimp only [z,rate]; field_simp [(B_pos m).ne',hm']

/-- Failure probability; no pattern histories continue only at nonoverlapping batch boundaries.
The zero-fuel clause is conservative. The main estimate proves fuel cannot truncate an attempt. -/
def fail (D : Flow S C) (m : ℕ) (mark : S → List C → Prop) (H : ℝ) : ℕ → S → ℝ
  | 0,_ => 1
  | n+1,x => if H ≤ D.Y x then 1 else
      D.E m x fun w => if mark x w then 0 else D.fail m mark H n (D.last x w)

lemma fail_bounds (m : ℕ) (mark : S → List C → Prop) (H : ℝ) (n : ℕ) (x : S) :
    0 ≤ D.fail m mark H n x ∧ D.fail m mark H n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp [fail]
  | succ n ih =>
    rw [fail]; split_ifs with h
    · norm_num
    · constructor
      · apply D.E_nonneg; intro w _; split_ifs <;> first | exact le_rfl | exact (ih _).1
      · apply (D.E_mono m x (g:=fun _ => 1) ?_).trans_eq (D.E_const ..)
        intro w _; split_ifs
        · exact zero_le_one
        · exact (ih _).2
lemma fail_exit (m : ℕ) (mark : S → List C → Prop) {H : ℝ} (n : ℕ) (x : S) (h : H ≤ D.Y x) :
    D.fail m mark H n x = 1 := by cases n <;> simp [fail,h]

def budget (m : ℕ) (c H y : ℝ) := 1 + rate m c * (log H - log y - log (B m))

/-- Disjoint first-success charging, in backward-induction form. At an unmatched child the incoming
log charge is paid out of *that child's* `q`; its remaining budget costs at most `1-q`. Matched
children contribute zero to failure. One possible crossing batch costs at most `log (3^m)`. -/
theorem failure_charge {m : ℕ} {c lo H : ℝ} (hm : 0 < m) (hc : 0 < c) (mark : S → List C → Prop)
    (hq : ∀ z, lo ≤ D.Y z → D.Y z < H → c*D.t z/D.Y z ≤ D.q m mark z)
    (n : ℕ) (x : S) (hlo : lo ≤ D.Y x) (hH : D.Y x < H) (hfuel : H ≤ D.Y x+n) :
    D.fail m mark H n x * budget m c H (D.Y x) ≤ 1 - D.q m mark x := by
  induction n generalizing x with
  | zero => simp at hfuel; exact False.elim (not_lt.mpr hfuel hH)
  | succ n ih =>
    have hchild (w : List C) (hw : w ∈ D.words m x) :
        D.fail m mark H n (D.last x w) * budget m c H (D.Y x) ≤ 1 := by
      let z := D.last x w
      have hadv : D.Y x + m ≤ D.Y z := (D.word_geom m x hw).1
      have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      by_cases hend : H ≤ D.Y z
      · rw [D.fail_exit m mark n _ hend,one_mul]
        have hlog := (Real.log_le_log ((D.Y_pos _).trans hH) hend)
        have hcap := D.log_growth m x hw
        change log (D.Y z) - log (D.Y x) ≤ _ at hcap
        unfold budget; have hd : log H - log (D.Y x) - log (B m) ≤ 0 := by linarith
        linarith only [mul_nonpos_of_nonneg_of_nonpos (rate_pos hm hc).le hd]
      · have hY : D.Y x ≤ D.Y z := by linarith
        have hnext := ih z (hlo.trans hY) (lt_of_not_ge hend) (by push_cast at hfuel; linarith)
        have hqz := (D.prev_charge hm hc x hw).trans (hq z (hlo.trans hY) (lt_of_not_ge hend))
        have hd : 0 ≤ rate m c * (log (D.Y z)-log (D.Y x)) :=
          mul_nonneg (rate_pos hm hc).le (sub_nonneg.mpr (Real.log_le_log (D.Y_pos _) hY))
        have heq : budget m c H (D.Y x) = budget m c H (D.Y z) + rate m c * (log (D.Y z)-log (D.Y x)) := by unfold budget; ring
        rw [heq,mul_add]; change _ + D.fail m mark H n z * _ ≤ 1
        change rate m c * (log (D.Y z)-log (D.Y x)) ≤ _ at hqz
        have hf := mul_le_mul_of_nonneg_right (D.fail_bounds m mark H n z).2 hd
        linarith only [hnext,hf,hqz]
    rw [fail,if_neg (not_le.mpr hH),D.E_mul]
    change _ ≤ 1 - D.E m x (fun w => if mark x w then 1 else 0)
    rw [←D.E_compl]; apply D.E_mono; intro w hw; split_ifs <;> simp_all only [zero_mul,sub_self,sub_zero,le_refl]

lemma fail_half {m : ℕ} {c lo H : ℝ} (hm : 0 < m) (hc : 0 < c) (mark : S → List C → Prop)
    (hq : ∀ z, lo ≤ D.Y z → D.Y z < H → c*D.t z/D.Y z ≤ D.q m mark z)
    (n : ℕ) (x : S) (hlo : lo ≤ D.Y x) (hH : D.Y x < H) (hfuel : H ≤ D.Y x+n)
    (hbudget : 2 ≤ budget m c H (D.Y x)) : D.fail m mark H n x ≤ 1/2 := by
  have h := D.failure_charge hm hc mark hq n x hlo hH hfuel
  have hqnn : 0 ≤ D.q m mark x := D.E_nonneg m x (fun w _ => by split_ifs <;> norm_num)
  have h' := mul_le_mul_of_nonneg_left hbudget (D.fail_bounds m mark H n x).1
  linarith

/-- The sum of reach-while-unmarked mass times the next success probability. -/
def spend (D : Flow S C) (m : ℕ) (mark : S → List C → Prop) (H : ℝ) : ℕ → S → ℝ
  | 0,_ => 0
  | n+1,x => if H ≤ D.Y x then 0 else D.q m mark x +
      D.E m x fun w => if mark x w then 0 else D.spend m mark H n (D.last x w)

/-- No double counting across attempts: each successful path pays at its FIRST success. -/
theorem spend_eq (m : ℕ) (mark : S → List C → Prop) (H : ℝ) (n : ℕ) (x : S) :
    D.spend m mark H n x = 1 - D.fail m mark H n x := by
  induction n generalizing x with
  | zero => simp [spend,fail]
  | succ n ih =>
    rw [spend,fail]; split_ifs with h
    · ring
    · rw [←D.E_compl]; unfold q E
      rw [←sum_add_distrib]; apply sum_congr rfl; intro w _; by_cases h : mark x w <;> simp [h,ih]

/-- Complete failed traces with the actual ordered words, and a stop at the first batch-boundary
crossing of the testing cutoff. In the full policy this cutoff is buffered by one batch. -/
inductive Failed (D : Flow S C) (m : ℕ) (mark : S → List C → Prop) (H : ℝ) : S → List (List C) → Prop
  | exit {x} (high : H ≤ D.Y x) : Failed D m mark H x []
  | step {x w ws} (low : D.Y x < H) (allowed : w ∈ D.words m x) (miss : ¬ mark x w)
      (tail : Failed D m mark H (D.last x w) ws) : Failed D m mark H x (w :: ws)

def hazardSum (D : Flow S C) (m : ℕ) (mark : S → List C → Prop) (x : S) : List (List C) → ℝ
  | [] => 0
  | w::ws => D.q m mark x + D.hazardSum m mark (D.last x w) ws

lemma q_nonneg (m : ℕ) (mark : S → List C → Prop) (x : S) : 0 ≤ D.q m mark x :=
  D.E_nonneg m x (fun _ _ => by split_ifs <;> norm_num)
lemma hazardSum_nn (m : ℕ) (mark : S → List C → Prop) (x : S) (ws : List (List C)) :
    0 ≤ D.hazardSum m mark x ws := by
  induction ws generalizing x with
  | nil => exact le_rfl
  | cons w ws ih => exact add_nonneg (D.q_nonneg m mark x) (ih _)

/-- A deterministic certificate on EVERY complete failed trace. Apart from endpoint batches, each
log increment is charged to the next attempt at the arrival state. No independence assertion. -/
theorem failed_trace_hazard {m : ℕ} {c lo H : ℝ} (hm : 0 < m) (hc : 0 < c) (mark : S → List C → Prop)
    (hq : ∀ z, lo ≤ D.Y z → D.Y z < H → c*D.t z/D.Y z ≤ D.q m mark z)
    {x : S} {ws : List (List C)} (ht : D.Failed m mark H x ws) (hlo : lo ≤ D.Y x) (hin : D.Y x < H) :
    D.q m mark x + rate m c*(log H - log (D.Y x) - log (B m)) ≤ D.hazardSum m mark x ws := by
  induction ht with
  | exit high => exact (not_lt.mpr high hin).elim
  | @step x w ws low allowed miss tail ih =>
    let z := D.last x w
    have hy := (D.word_geom m x allowed).1
    have hlo' : lo ≤ D.Y z := by dsimp only [z]; linarith only [hy,hlo,Nat.cast_nonneg m (α:=ℝ)]
    change D.q m mark x + _ ≤ D.q m mark x + D.hazardSum m mark z ws
    apply add_le_add_right
    by_cases h : D.Y z < H
    · have hh := ih hlo' h
      have hq' := (D.prev_charge hm hc x allowed).trans (hq z hlo' h)
      change rate m c * (log (D.Y z)-_) ≤ _ at hq'
      change D.q m mark z + rate m c*(log H-log (D.Y z)-log (B m)) ≤ _ at hh
      linarith only [hh,hq']
    · have hl := Real.log_le_log ((D.Y_pos x).trans hin) (le_of_not_gt h)
      have hcap := D.log_growth m x allowed
      change log (D.Y z) - _ ≤ _ at hcap
      exact (mul_nonpos_of_nonneg_of_nonpos (rate_pos hm hc).le (by linarith)).trans (D.hazardSum_nn ..)

end Flow
end
end LowerFlow12
