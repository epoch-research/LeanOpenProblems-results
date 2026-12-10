import Submission.R970.LowerFlow12

/-! # Ordinary first crossings and a macroscopic reward on every complete path -/
namespace LowerFlow12
open Finset Real
open scoped Classical
noncomputable section
variable {S C : Type*}
namespace Flow
variable (D : Flow S C)

/-- Pathwise lower bound: every branch to a stop collects at least `r` in node rewards. -/
def allPay (D : Flow S C) (x : S) : Tree C → ℝ → Prop
  | .stop b,r => r ≤ if b then (D.phi x)⁻¹ else 0
  | .fork b go,r => ∀ a ∈ D.children x,
      D.allPay (D.next x a) (go a) (r - if b then (D.phi x)⁻¹ else 0)
lemma allPay_mono (T : Tree C) (x : S) {r v : ℝ} (h : D.allPay x T r) (hv : v ≤ r) : D.allPay x T v := by
  induction T generalizing x r v with
  | stop b => exact hv.trans h
  | fork b go ih => intro a ha; exact ih a _ (h a ha) (sub_le_sub_right hv _)
lemma allPay_zero (T : Tree C) (x : S) : D.allPay x T 0 := by
  induction T generalizing x with
  | stop b => cases b <;> simp [allPay,(D.phi_pos _).le]
  | fork b go ih =>
    intro a ha; apply D.allPay_mono _ _ (ih a _)
    cases b <;> simp [(D.phi_pos _).le]
lemma le_gain (T : Tree C) (x : S) {r : ℝ} (h : D.allPay x T r) : r ≤ D.gain x T := by
  induction T generalizing x r with
  | stop b => exact h
  | fork b go ih =>
    let v := if b then (D.phi x)⁻¹ else 0
    have hb := sum_le_sum (s:=D.children x) (f:=fun a => D.edge x a * (r-v))
      (fun a ha => mul_le_mul_of_nonneg_left (ih a _ (h a ha)) (D.edge_nn ..))
    rw [←sum_mul,D.sum_edge,one_mul] at hb
    change r ≤ v + _; linarith

/-- Ordinary steps stop at the FIRST state at or above cut. A missed cut on fuel exhaustion earns
nothing. The progress and fuel hypotheses below exclude that case on every reachable branch. -/
def seek (D : Flow S C) (cut : ℝ) (k : S → Tree C) : ℕ → S → Tree C
  | 0,x => if cut ≤ D.Y x then k x else .stop false
  | n+1,x => if cut ≤ D.Y x then k x else .fork false fun a => D.seek cut k n (D.next x a)

lemma allPay_seek (cut : ℝ) (k : S → Tree C) (r : ℝ)
    (hk : ∀ z, cut ≤ D.Y z → D.Y z ≤ 3*cut → D.allPay z (k z) r)
    (n : ℕ) (x : S) (hx : D.Y x ≤ 3*cut) (hf : cut ≤ D.Y x+n) : D.allPay x (D.seek cut k n x) r := by
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero,add_zero] at hf; simpa [seek,hf] using hk x hf hx
  | succ n ih =>
    rw [seek]; split_ifs with h
    · exact hk x h hx
    · intro a ha; simp only [Bool.false_eq_true,if_false,sub_zero]
      apply ih
      · linarith only [D.triple x a ha,lt_of_not_ge h]
      · push_cast at hf; linarith only [D.advance x a ha,hf]

lemma gain_seek (cut : ℝ) (k : S → Tree C) (r : ℝ)
    (hk : ∀ z, cut ≤ D.Y z → D.Y z ≤ 3*cut → r ≤ D.gain z (k z))
    (n : ℕ) (x : S) (hx : D.Y x ≤ 3*cut) (hf : cut ≤ D.Y x+n) : r ≤ D.gain x (D.seek cut k n x) := by
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero,add_zero] at hf; simpa [seek,hf] using hk x hf hx
  | succ n ih =>
    rw [seek]; split_ifs with h
    · exact hk x h hx
    · simp only [gain,Bool.false_eq_true,if_false,zero_add]
      calc r = (∑ a ∈ D.children x, D.edge x a) * r := by rw [D.sum_edge,one_mul]
           _ ≤ _ := by
             rw [sum_mul]; apply sum_le_sum; intro a ha; apply mul_le_mul_of_nonneg_left _ (D.edge_nn ..)
             apply ih
             · linarith only [D.triple x a ha,lt_of_not_ge h]
             · push_cast at hf; linarith only [D.advance x a ha,hf]

/-- Code extraction at a first crossing. `pre` is the actual ordinary code up to the cut; all
strict prefix states are below it. This holds even without a fuel hypothesis. -/
lemma mem_seek (cut : ℝ) (k : S → Tree C) (n : ℕ) (x : S) {w : List C}
    (h : w ∈ D.codes x (D.seek cut k n x)) :
    ∃ pre post, w = pre ++ post ∧ D.Valid x pre ∧ cut ≤ D.Y (D.last x pre) ∧
      (∀ u v, pre = u ++ v → v ≠ [] → D.Y (D.last x u) < cut) ∧
      post ∈ D.codes (D.last x pre) (k (D.last x pre)) := by
  have done' (hc : cut ≤ D.Y x) (hw : w ∈ D.codes x (k x)) : ∃ pre post, w = pre ++ post ∧ D.Valid x pre ∧ cut ≤ D.Y (D.last x pre) ∧
      (∀ u v, pre = u ++ v → v ≠ [] → D.Y (D.last x u) < cut) ∧ post ∈ D.codes (D.last x pre) (k (D.last x pre)) := by
    refine ⟨[],w,rfl,trivial,hc,?_,hw⟩
    intro u v huv hv; simp_all
  induction n generalizing x w with
  | zero => rw [seek] at h; split_ifs at h with hcut
            · exact done' hcut h
            · simp [codes] at h
  | succ n ih =>
    rw [seek] at h; split_ifs at h with hcut
    · exact done' hcut h
    · cases w with
      | nil => simp [codes] at h
      | cons a w =>
        simp only [codes,Bool.false_eq_true,if_false,empty_union,cons_mem_consUnion] at h
        obtain ⟨pre,post,he,hok,hy,hpre,hpost⟩ := ih _ h.2 (by
          intro hc hw; refine ⟨[],w,rfl,trivial,hc,?_,hw⟩; intro u v huv hv; simp_all)
        refine ⟨a::pre,post,by simp [he],⟨h.1,hok⟩,hy,?_,hpost⟩
        intro u v huv hv
        cases u with
        | nil => exact lt_of_not_ge hcut
        | cons b u => simp only [List.cons_append,List.cons.injEq] at huv; obtain ⟨rfl,hu⟩ := huv; exact hpre u v hu hv

/-- On the paid segment include precisely the nodes in the closed macro band. No decisions after
the first upper crossing; in particular an overshooting child never receives a reward. -/
def inMacro (L : ℝ) (x : S) := L/100 ≤ D.Y x ∧ D.Y x ≤ L/10
def occupy (D : Flow S C) (L : ℝ) : ℕ → S → Tree C
  | 0,x => .stop (decide (D.inMacro L x))
  | n+1,x => if L/10 ≤ D.Y x then .stop (decide (D.inMacro L x)) else
      .fork (decide (D.inMacro L x)) fun a => D.occupy L n (D.next x a)

lemma mem_occupy (L : ℝ) (n : ℕ) (x : S) {w : List C} (h : w ∈ D.codes x (D.occupy L n x)) : D.inMacro L (D.last x w) := by
  induction n generalizing x w with
  | zero => by_cases he : D.inMacro L x <;> simp_all [occupy,codes,last]
  | succ n ih =>
    rw [occupy] at h; split_ifs at h
    · by_cases he : D.inMacro L x <;> simp_all [codes,last]
    · cases w with
      | nil => by_cases he : D.inMacro L x; exact he; simp [codes,he] at h
      | cons a w =>
        have hw : a∈D.children x ∧ w∈D.codes (D.next x a) (D.occupy L n (D.next x a)) := by
          by_cases he : D.inMacro L x <;> simpa [codes,he] using h
        exact ih (D.next x a) hw.2

lemma occupy_current (L : ℝ) (n : ℕ) (x : S) (hx : D.inMacro L x) : D.allPay x (D.occupy L n x) (D.phi x)⁻¹ := by
  cases n with
  | zero => simp [occupy,hx,allPay]
  | succ n => rw [occupy]; split_ifs <;> simp [allPay,hx,D.allPay_zero]

lemma t_pay (x : S) {v : ℝ} (hv : D.Y x ≤ v) : D.t x / v^2 ≤ (D.phi x)⁻¹ := by
  have h := (le_div_iff₀ (D.t_pos x)).1 (D.phi_cap x)
  have hy := pow_le_pow_left₀ (D.Y_pos x).le hv 2
  rw [←one_div]; apply (div_le_div_iff₀ (sq_pos_of_pos ((D.Y_pos x).trans_le hv)) (D.phi_pos x)).2
  linarith

def ramp (L : ℝ) (x : S) := (2*D.t x + L/30 - D.Y x) / (2*(L/10)^2)
private lemma ramp_late {L : ℝ} (hL : 0<L) (n : ℕ) (x : S) (hx : D.inMacro L x) (h : L/30 ≤ D.Y x) :
    D.allPay x (D.occupy L n x) (D.ramp L x) := by
  apply D.allPay_mono _ _ (D.occupy_current L n x hx)
  have hp := D.t_pay x hx.2; apply le_trans _ hp
  unfold ramp; apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg (L/10)); linarith

/-- The `2t' ≥ Y'-Y` telescope on EACH path. At its first crossing of L/30 the path is still at
most L/10; the crossing child's reward is included. Thus we need no payment outside the band. -/
lemma occupy_ramp {L : ℝ} (hL : 0<L) (n : ℕ) (x : S) (hx : D.inMacro L x) (hf : L/30 ≤ D.Y x+n) :
    D.allPay x (D.occupy L n x) (D.ramp L x) := by
  induction n generalizing x with
  | zero => apply D.ramp_late hL _ _ hx; simpa using hf
  | succ n ih =>
    by_cases h : L/30 ≤ D.Y x
    · exact D.ramp_late hL _ _ hx h
    have hstop : ¬ L/10 ≤ D.Y x := by linarith [lt_of_not_ge h]
    rw [occupy,if_neg hstop]; intro a ha
    simp only [decide_eq_true_eq,if_pos hx]
    have hg := D.advance x a ha; have hj := D.triple x a ha; have hd := D.inc x a ha
    have hy : D.inMacro L (D.next x a) := ⟨by linarith [hx.1],by linarith [lt_of_not_ge h]⟩
    apply D.allPay_mono _ _ (ih _ hy (by push_cast at hf; linarith))
    have hden : 0 < 2*(L/10)^2 := by positivity
    have hp := (div_le_iff₀ (by positivity : 0 < (L/10)^2)).1 (D.t_pay x hx.2)
    unfold ramp; rw [sub_le_iff_le_add]; apply (div_le_iff₀ hden).2
    rw [add_mul,div_mul_cancel₀ _ hden.ne']; linarith

/-- Ordinary steps both before and throughout the macro range. -/
def post (L : ℝ) (n : ℕ) (x : S) := D.seek (L/100) (D.occupy L n) n x
lemma post_pathwise {L : ℝ} (hL : 0 < L) (n : ℕ) (hn : L ≤ n) (x : S) (hx : D.Y x ≤ 3*(L/100)) :
    D.allPay x (D.post L n x) (1/(6*L)) := by
  apply D.allPay_seek _ _ _ ?_ n _ hx (by linarith [D.Y_pos x])
  intro z hz hz'
  apply D.allPay_mono _ _ (D.occupy_ramp hL n z ⟨hz,by linarith⟩ (by linarith [D.Y_pos z]))
  unfold ramp; apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_le_mul_of_nonneg_right hz' hL.le
  have ht := mul_nonneg (D.t_pos z).le hL.le
  linarith

end Flow
end
end LowerFlow12
