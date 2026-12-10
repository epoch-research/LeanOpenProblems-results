import Submission.R970.FlowCross12
import Submission.R970.FlowHazard12

/-! # Absolute mass of genuinely marked, distinct macroscopic prefixes

No assumption on the failure probability, stopping distribution, expected occupation,
or global path masses. The only pattern input is the finite local `m`-step success sum.
-/
namespace LowerFlow12
open Finset Real
open scoped Classical
noncomputable section
variable {S C : Type*}
namespace Flow
variable (D : Flow S C)

/-- Do not test a partial batch at the far end. After the last failed (possibly buffered) attempt,
walk in ordinary single steps to the actual window exit `hi` and stop with no reward. -/
def unmarkedExit (hi : ℝ) (n : ℕ) (x : S) := D.seek hi (fun _ => .stop false) n x
lemma exit_empty (hi : ℝ) (n : ℕ) (x : S) : D.codes x (D.unmarkedExit hi n x) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro w hw
  obtain ⟨_,_,_,_,_,_,h⟩ := D.mem_seek hi (fun _ => .stop false) n x hw
  simp [codes] at h

/-- At test boundaries below `H`, use complete nonoverlapping `m`-pair words. At the very first
success switch immediately to ordinary macro transport. -/
def tries (D : Flow S C) (m : ℕ) (mark : S → List C → Prop) (H hi L : ℝ) (fuel : ℕ) : ℕ → S → Tree C
  | 0,x => D.unmarkedExit hi fuel x
  | n+1,x => if H ≤ D.Y x then D.unmarkedExit hi fuel x else
      D.block m x (fun z w => if mark x w then D.post L fuel z else D.tries m mark H hi L fuel n z)

lemma tries_gain (m : ℕ) (mark : S → List C → Prop) {H hi L : ℝ} (hL : 0 < L) (hs : B m * H ≤ L/100)
    (fuel : ℕ) (hf : L ≤ fuel) (n : ℕ) (x : S) :
    (1-D.fail m mark H n x) * (1/(6*L)) ≤ D.gain x (D.tries m mark H hi L fuel n x) := by
  induction n generalizing x with
  | zero => simp only [fail,sub_self,zero_mul]; apply D.gain_nn
  | succ n ih =>
    rw [tries,fail]; split_ifs with h
    · simp only [sub_self,zero_mul]; apply D.gain_nn
    · rw [D.gain_block,←D.E_compl,D.E_mul]; apply D.E_mono; intro w hw
      by_cases hm : mark x w
      · simp only [if_pos hm,sub_zero,one_mul]
        apply D.le_gain _ _ (D.post_pathwise hL fuel hf _ ?_)
        have hy := (D.word_geom m x hw).2.1
        have hmax := mul_le_mul_of_nonneg_left (le_of_not_ge h) (B_pos m).le
        linarith
      · simp only [if_neg hm]; exact ih _

/-- A complete, unaltered contiguous marked code, with its start and finish inside the meso window.
The ordinary prefix `u` and suffix `v` are retained in chronological order. -/
def Occurs (m : ℕ) (mark : S → List C → Prop) (lo hi : ℝ) (x : S) (w : List C) : Prop :=
  ∃ u b v, w = u ++ (b ++ v) ∧ D.Valid x u ∧ lo ≤ D.Y (D.last x u) ∧ D.Y (D.last x u) < hi ∧
    b ∈ D.words m (D.last x u) ∧ mark (D.last x u) b ∧ D.Y (D.last (D.last x u) b) ≤ hi
lemma occurs_prepend {m : ℕ} {mark : S → List C → Prop} {lo hi : ℝ} (x : S) (pre : List C) {w : List C}
    (hp : D.Valid x pre) (h : D.Occurs m mark lo hi (D.last x pre) w) : D.Occurs m mark lo hi x (pre ++ w) := by
  obtain ⟨u,b,v,rfl,hu,hlo,hhi,hb,hm,he⟩ := h
  refine ⟨pre++u,b,v,by simp [List.append_assoc],(D.valid_append ..).2 ⟨hp,hu⟩,?_⟩
  rw [D.last_append]; exact ⟨hlo,hhi,hb,hm,he⟩

lemma mem_post (L : ℝ) (n : ℕ) (x : S) {w : List C} (h : w ∈ D.codes x (D.post L n x)) : D.inMacro L (D.last x w) := by
  obtain ⟨u,v,rfl,_,_,_,hv⟩ := D.mem_seek (L/100) (D.occupy L n) n x h
  rw [D.last_append]; exact D.mem_occupy _ _ _ hv

lemma mem_tries (m : ℕ) (mark : S → List C → Prop) {lo H hi L : ℝ} (hH : H ≤ hi) (hbuf : B m*H ≤ hi)
    (fuel n : ℕ) (x : S) (hlo : lo ≤ D.Y x) {w : List C} (hw : w ∈ D.codes x (D.tries m mark H hi L fuel n x)) :
    D.inMacro L (D.last x w) ∧ D.Occurs m mark lo hi x w := by
  induction n generalizing x w with
  | zero => simp [tries,exit_empty] at hw
  | succ n ih =>
    rw [tries] at hw; split_ifs at hw with h
    · simp [exit_empty] at hw
    · obtain ⟨b,hb,v,hv,rfl⟩ := D.mem_codes_block m x _ hw
      let z := D.last x b
      have hy := (D.word_geom m x hb).1
      have hb' := (D.word_geom m x hb).2.1
      have hy' := mul_le_mul_of_nonneg_left (le_of_not_ge h) (B_pos m).le
      rw [D.last_append]
      by_cases hm : mark x b
      · simp only [if_pos hm] at hv
        exact ⟨D.mem_post L fuel z hv,[],b,v,rfl,trivial,hlo,(lt_of_not_ge h).trans_le hH,hb,hm,(hb'.trans hy').trans hbuf⟩
      · simp only [if_neg hm] at hv
        have ⟨he,ho⟩ := ih z (by dsimp only [z]; linarith only [hy,hlo,Nat.cast_nonneg m (α:=ℝ)]) hv
        exact ⟨he,D.occurs_prepend x b ((D.mem_words ..).1 hb).2 ho⟩

/-- `hi / 3^m` is the last testing cutoff. No tested batch leaves the actual window. -/
structure Window (m : ℕ) (c lo hi L : ℝ) : Prop where
  lo_pos : 0 < lo
  bounded : hi ≤ L/100
  separated : 3*lo < hi/B m
  enough : 2 ≤ budget m c (hi/B m) (3*lo)

private lemma window_limits {m : ℕ} {c lo hi L : ℝ} (W : Window m c lo hi L) :
    hi / B m ≤ hi ∧ B m * (hi / B m) = hi ∧ 0 < L := by
  have hpos : 0 < hi / B m := by linarith [W.lo_pos,W.separated]
  have he : B m*(hi/B m) = hi := by field_simp [(B_pos m).ne']
  have h := mul_le_mul_of_nonneg_right (B_one m) hpos.le
  rw [one_mul,he] at h; exact ⟨h,he,by linarith [W.bounded]⟩

/-- Every ordinary phase has at least `ceil L` fuel; so does the batch phase (counted in batches).
A real stopping test is used before taking each step: this is not a fixed-depth endpoint shell. -/
def policy (m : ℕ) (mark : S → List C → Prop) (lo hi L : ℝ) (x : S) : Tree C :=
  D.seek lo (D.tries m mark (hi/B m) hi L ⌈L⌉₊ ⌈L⌉₊) ⌈L⌉₊ x

def prefixes (m : ℕ) (mark : S → List C → Prop) (lo hi L : ℝ) (x : S) : Finset (List C) :=
  D.codes x (D.policy m mark lo hi L x)

/-- Every returned list is an admissible history, is in the macro interval, and permits physical
extraction of the ordered complete successful batch. No terminal path multiplicities. -/
theorem mem_prefixes {m : ℕ} {c lo hi L : ℝ} (W : Window m c lo hi L) (mark : S → List C → Prop)
    (x : S) {w : List C} (hw : w ∈ D.prefixes m mark lo hi L x) :
    D.Valid x w ∧ D.inMacro L (D.last x w) ∧ D.Occurs m mark lo hi x w := by
  refine ⟨D.valid_of_codes _ _ hw,?_⟩
  obtain ⟨pre,post,rfl,hpre,hlo,_,hpost⟩ := D.mem_seek lo _ _ x hw
  obtain ⟨hh,he,_⟩ := window_limits W
  obtain ⟨hmac,ho⟩ := D.mem_tries m mark hh he.le _ _ _ hlo hpost
  exact ⟨by rwa [D.last_append],D.occurs_prepend x pre hpre ho⟩

/-- **Absolute lower bound for actual marked prefixes**, uniform in all parameters except the
threshold in `Window`. The local success assumption is a single normalized finite sum in each
regular state; no imported path-level hypotheses. -/
theorem marked_mass {m : ℕ} {c lo hi L : ℝ} (hm : 0 < m) (hc : 0 < c) (W : Window m c lo hi L)
    (mark : S → List C → Prop) (localBound : ∀ z, lo ≤ D.Y z → D.Y z ≤ hi → c*D.t z/D.Y z ≤ D.q m mark z)
    (x : S) (hx : D.Y x ≤ lo) :
    D.phi x / (12*L) ≤ ∑ w ∈ D.prefixes m mark lo hi L x, D.raw w := by
  let H := hi / B m
  let n := ⌈L⌉₊
  have hn : L ≤ (n:ℝ) := Nat.le_ceil _
  obtain ⟨hH,he,hL⟩ := window_limits W
  have hq (z : S) (hz : lo ≤ D.Y z) (hz' : D.Y z < H) := localBound z hz (hz'.le.trans hH)
  have hg : (1/2)*(1/(6*L)) ≤ D.gain x (D.policy m mark lo hi L x) := by
    apply D.gain_seek lo _ _ ?_ n x (by linarith [W.lo_pos]) (by linarith [W.separated,W.bounded,D.Y_pos x])
    intro z hz hz'
    have hlog := Real.log_le_log (D.Y_pos z) hz'
    have hr := mul_le_mul_of_nonneg_left hlog (rate_pos hm hc).le
    have hb : 2 ≤ budget m c H (D.Y z) := by
      apply W.enough.trans; dsimp only [H,budget]; linarith only [hr]
    have hf := D.fail_half hm hc mark hq n z hz (hz'.trans_lt W.separated)
      (by dsimp only [H]; linarith [W.bounded,D.Y_pos z]) hb
    have htwo : (1/2:ℝ) ≤ 1 - D.fail m mark H n z := by linarith
    exact (mul_le_mul_of_nonneg_right htwo (by positivity)).trans
      (D.tries_gain m mark hL (he.le.trans W.bounded) n hn n z (hi:=hi))
  calc D.phi x / (12*L) = D.phi x * ((1/2)*(1/(6*L))) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hg (D.phi_pos _).le
       _ ≤ _ := D.prefix_bridge _ x

end Flow
end
end LowerFlow12
