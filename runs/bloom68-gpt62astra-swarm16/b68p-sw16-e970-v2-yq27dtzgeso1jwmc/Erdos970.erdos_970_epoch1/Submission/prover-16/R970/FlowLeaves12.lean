import Submission.R970.FlowMarked12

/-! # Terminal-law audit: the first-success estimate really is a probability on finite stopped paths -/
namespace LowerFlow12
open Finset Real
open scoped Classical
noncomputable section
variable {S C : Type*}

/-- No paid prefix (on a complete terminal path). -/
def Tree.Skips : Tree C → List C → Prop
  | .stop b,_ => b = false
  | .fork b _,[] => b = false
  | .fork b k,a::w => b = false ∧ (k a).Skips w

namespace Flow
variable (D : Flow S C)

def tips (D : Flow S C) (x : S) : Tree C → Finset (List C)
  | .stop _ => {[]}
  | .fork _ k => consUnion (D.children x) fun a => D.tips (D.next x a) (k a)
lemma sum_tips (T : Tree C) (x : S) : ∑ w ∈ D.tips x T, D.prob x w = 1 := by
  induction T generalizing x with
  | stop b => simp [tips,prob]
  | fork b k ih => simp only [tips,sum_consUnion,prob,←mul_sum,ih,mul_one,D.sum_edge]

def collected (D : Flow S C) (x : S) : Tree C → List C → ℝ
  | .stop b,_ => if b then (D.phi x)⁻¹ else 0
  | .fork b _,[] => if b then (D.phi x)⁻¹ else 0
  | .fork b k,a::w => (if b then (D.phi x)⁻¹ else 0) + D.collected (D.next x a) (k a) w

/-- Equate the terminal-law integral of the accumulated occupation with the distinct-prefix gain. -/
theorem gain_eq_tips (T : Tree C) (x : S) :
    D.gain x T = ∑ w ∈ D.tips x T, D.prob x w * D.collected x T w := by
  induction T generalizing x with
  | stop b => simp [gain,tips,prob,collected]
  | fork b k ih =>
    let r := if b then (D.phi x)⁻¹ else 0
    simp only [tips,sum_consUnion,prob,collected,gain]
    change r + _ = ∑ a ∈ D.children x, ∑ w ∈ D.tips (D.next x a) (k a),
      (D.edge x a * D.prob (D.next x a) w) * (r + D.collected (D.next x a) (k a) w)
    calc r + _ = (∑ a ∈ D.children x, D.edge x a * r) + _ := by rw [←sum_mul,D.sum_edge,one_mul]
         _ = _ := by
           rw [←sum_add_distrib]; apply sum_congr rfl; intro a _; rw [ih]
           conv_lhs => lhs; rw [←one_mul r,←D.sum_tips (k a) (D.next x a)]
           simp only [sum_mul,mul_sum,←sum_add_distrib,mul_add,mul_assoc]

lemma pathwise_pay (T : Tree C) (x : S) {r : ℝ} (h : D.allPay x T r) {w : List C} (hw : w ∈ D.tips x T) :
    r ≤ D.collected x T w := by
  induction T generalizing x r w with
  | stop b => exact h
  | fork b k ih =>
    cases w with
    | nil => simp [tips] at hw
    | cons a w =>
      have ⟨ha,hw⟩ := (cons_mem_consUnion ..).1 hw
      have hp := ih a (D.next x a) (h a ha) hw
      change _ ≤ (if b then (D.phi x)⁻¹ else 0) + _; linarith
lemma skipped_collected (T : Tree C) (x : S) {w : List C} (h : T.Skips w) : D.collected x T w = 0 := by
  induction T generalizing x w with
  | stop b => change b = false at h; simp [collected,h]
  | fork b k ih => cases w with
    | nil => change b = false at h; simp [collected,h]
    | cons a w => obtain ⟨rfl,h⟩ := h; simp [collected,ih _ _ h]

/-- Conversely, every non-skipped complete path contains an enumerated paid prefix. -/
lemma paid_prefix (T : Tree C) (x : S) {w : List C} (hw : w ∈ D.tips x T) (h : ¬T.Skips w) :
    ∃ u v, w = u++v ∧ u ∈ D.codes x T := by
  induction T generalizing x w with
  | stop b => cases b <;> simp_all [Tree.Skips,codes]
  | fork b k ih =>
    cases b
    · cases w with
      | nil => simp [Tree.Skips] at h
      | cons a w =>
        have ⟨ha,hw⟩ := (cons_mem_consUnion ..).1 hw
        obtain ⟨u,v,rfl,hu⟩ := ih a _ hw (by simpa [Tree.Skips] using h)
        exact ⟨a::u,v,rfl,by simp [codes,ha,hu]⟩
    · exact ⟨[],w,rfl,by simp [codes]⟩

/-- Literal normalized probability of the terminal trajectories containing NO paid prefix. -/
def skipMass (x : S) (T : Tree C) := ∑ w ∈ (D.tips x T).filter T.Skips, D.prob x w
@[simp] lemma skip_stop (x : S) (b : Bool) : D.skipMass x (.stop b) = if b then 0 else 1 := by
  cases b <;> simp [skipMass,tips,Tree.Skips,prob]
lemma skip_fork (x : S) (b : Bool) (k : C → Tree C) : D.skipMass x (.fork b k) =
    if b then 0 else ∑ a ∈ D.children x, D.edge x a * D.skipMass (D.next x a) (k a) := by
  cases b <;> simp [skipMass,sum_filter,tips,sum_consUnion,Tree.Skips,prob,mul_sum,apply_ite]
lemma skip_block (m : ℕ) (x : S) (k : S → List C → Tree C) :
    D.skipMass x (D.block m x k) = D.E m x (fun w => D.skipMass (D.last x w) (k (D.last x w) w)) := by
  induction m generalizing x k with
  | zero => simp [block,E,words,prob,last]
  | succ n ih => simp only [block,skip_fork,Bool.false_eq_true,if_false,E_succ,last,ih]
lemma skip_exit (hi : ℝ) (n : ℕ) (x : S) : D.skipMass x (D.unmarkedExit hi n x) = 1 := by
  unfold unmarkedExit
  induction n generalizing x with
  | zero => simp [seek]
  | succ n ih => rw [seek]; split_ifs <;> simp [skip_fork,ih,D.sum_edge]
lemma skip_post {L : ℝ} (hL : 0 < L) (n : ℕ) (hn : L ≤ n) (x : S) (hx : D.Y x ≤ 3*(L/100)) :
    D.skipMass x (D.post L n x) = 0 := by
  apply sum_eq_zero; intro w hw
  have hp := D.pathwise_pay _ _ (D.post_pathwise hL n hn x hx) (mem_filter.mp hw).1
  rw [D.skipped_collected _ _ (mem_filter.mp hw).2] at hp
  exact ((not_le.mpr (by positivity : (0:ℝ) < 1/(6*L))) hp).elim

/-- Identifies the scalar killed recursion with the probability under the actual stopped-leaf law. -/
theorem skip_tries (m : ℕ) (mark : S → List C → Prop) {H hi L : ℝ} (hL : 0 < L) (hs : B m*H ≤ L/100)
    (fuel : ℕ) (hf : L ≤ fuel) (n : ℕ) (x : S) :
    D.skipMass x (D.tries m mark H hi L fuel n x) = D.fail m mark H n x := by
  induction n generalizing x with
  | zero => exact D.skip_exit ..
  | succ n ih =>
    rw [tries,fail]; split_ifs with h
    · exact D.skip_exit ..
    · rw [D.skip_block]; apply sum_congr rfl; intro w hw
      by_cases hm : mark x w
      · simp only [if_pos hm]
        have hy := (D.word_geom m x hw).2.1
        have hmax := mul_le_mul_of_nonneg_left (le_of_not_ge h) (B_pos m).le
        rw [D.skip_post hL fuel hf _ (by linarith)]
      · simp only [if_neg hm,ih]

/-- The failure frontier stops on the FIRST actual single-edge crossing, not at `fuel` or an
assumed exit height. The cap on the number of edges follows from real progress. -/
theorem unmarked_exit_spec (hi : ℝ) (n : ℕ) (x : S) (hf : hi ≤ D.Y x+n) {w : List C}
    (hw : w ∈ D.tips x (D.unmarkedExit hi n x)) :
    hi ≤ D.Y (D.last x w) ∧ ∀ u v, w = u++v → v ≠ [] → D.Y (D.last x u) < hi := by
  unfold unmarkedExit at hw
  induction n generalizing x w with
  | zero => simp only [Nat.cast_zero,add_zero] at hf; simp [seek,hf,tips] at hw; subst w
            exact ⟨hf,by intro u v he hv; simp_all⟩
  | succ n ih =>
    rw [seek] at hw; split_ifs at hw with h
    · simp [tips] at hw; subst w; exact ⟨h,by intro u v he hv; simp_all⟩
    · cases w with
      | nil => simp [tips] at hw
      | cons a w =>
        have ⟨ha,hw⟩ := (cons_mem_consUnion ..).1 hw
        obtain ⟨hend,hpre⟩ := ih (D.next x a) (by push_cast at hf; linarith [D.advance x a ha]) hw
        refine ⟨hend,?_⟩; intro u v he hv
        cases u with
        | nil => exact lt_of_not_ge h
        | cons b u => simp only [List.cons_append,List.cons.injEq] at he; obtain ⟨rfl,he⟩ := he; exact hpre u v he hv

/-- Transport an upper probability bound through the initial single-pair first crossing. -/
lemma skip_seek_le (cut : ℝ) (k : S → Tree C) (r : ℝ)
    (hk : ∀ z, cut ≤ D.Y z → D.Y z ≤ 3*cut → D.skipMass z (k z) ≤ r)
    (n : ℕ) (x : S) (hx : D.Y x ≤ 3*cut) (hf : cut ≤ D.Y x+n) : D.skipMass x (D.seek cut k n x) ≤ r := by
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero,add_zero] at hf; simpa [seek,hf] using hk x hf hx
  | succ n ih =>
    rw [seek]; split_ifs with h
    · exact hk x h hx
    · simp only [skip_fork,Bool.false_eq_true,if_false]
      calc _ ≤ ∑ a ∈ D.children x, D.edge x a * r := by
             apply sum_le_sum; intro a ha; apply mul_le_mul_of_nonneg_left _ (D.edge_nn ..)
             apply ih
             · linarith only [D.triple x a ha,lt_of_not_ge h]
             · push_cast at hf; linarith only [D.advance x a ha,hf]
           _ = r := by rw [←sum_mul,D.sum_edge,one_mul]

/-- Absolute marked share of the actual stopped terminal law at the root. Combining this with
`paid_prefix` and `mem_prefixes` yields a genuine reconstructible mesoscopic witness. -/
theorem marked_terminal_share {m : ℕ} {c lo hi L : ℝ} (hm : 0 < m) (hc : 0 < c) (W : Window m c lo hi L)
    (mark : S → List C → Prop) (hq : ∀ z, lo ≤ D.Y z → D.Y z ≤ hi → c*D.t z/D.Y z ≤ D.q m mark z)
    (x : S) (hx : D.Y x ≤ lo) : let tree := D.policy m mark lo hi L x
    1/2 ≤ ∑ w ∈ (D.tips x tree).filter (fun w => ¬tree.Skips w), D.prob x w := by
  let H := hi/B m
  let n := ⌈L⌉₊
  have hn : L ≤ (n:ℝ) := Nat.le_ceil _
  have hH : 0 < H := by linarith [W.lo_pos,W.separated]
  have he : B m*H = hi := by dsimp only [H]; field_simp [(B_pos _).ne']
  have hl : H ≤ hi := by simpa only [one_mul,he] using mul_le_mul_of_nonneg_right (B_one m) hH.le
  have hL : 0 < L := by linarith [W.bounded]
  have hs : D.skipMass x (D.policy m mark lo hi L x) ≤ 1/2 := by
    apply D.skip_seek_le lo _ _ ?_ n x (by linarith [W.lo_pos]) (by linarith [W.separated,W.bounded,D.Y_pos x])
    intro z hz hz'
    rw [D.skip_tries m mark hL (he.le.trans W.bounded) n hn]
    apply D.fail_half hm hc mark (fun z hlo hh => hq z hlo (hh.le.trans hl)) n z hz (hz'.trans_lt W.separated)
    · linarith [W.bounded,D.Y_pos z]
    · apply W.enough.trans; unfold budget
      linarith only [mul_le_mul_of_nonneg_left (Real.log_le_log (D.Y_pos z) hz') (rate_pos hm hc).le]
  let T := D.policy m mark lo hi L x
  change D.skipMass x T ≤ _ at hs; unfold skipMass at hs
  have heq := sum_filter_add_sum_filter_not (s:=D.tips x T) (p:=T.Skips) (f:=D.prob x)
  rw [D.sum_tips] at heq; change 1/2 ≤ ∑ w ∈ (D.tips x T).filter _, _; linarith

end Flow
end
end LowerFlow12
