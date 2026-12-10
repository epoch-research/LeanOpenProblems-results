import Submission.R970.CellReplay12
import Submission.R970.ForcedPattern12
import Submission.R970.FlowRoute12

/-! # Interfaces for a quantized reader and for the stopped lower flow

The local event is allowed to be enlarged (never used as a mask on the
kernel). The absolute macro-prefix result is an application of the existing
batched lower-flow theorem after supplying its literal local probability.
-/
namespace Forced12
open Finset Real Filter Flow6 LowerFlow12
open scoped Classical
noncomputable section

/-- Strict separation for the physical keys, including the right endpoint of the earlier cell. -/
theorem axis_cell_gap {s i j p q : ℕ} {η Y : ℝ} (hy : 0 < Y) (hη : 0 < η)
    (hij : i < j) (hj : j < s+3) (hp : p ∈ axis s η Y i) (hq : q ∈ axis s η Y j) :
    left η (idx η p)+η < left η (idx η q) ∧ idx η p < idx η q := by
  have hg := mul_lt_mul_of_pos_right (slot_gap hij hj) hy
  have h := (((mem_pool hη).1 hp).2.2.2.trans_lt hg).trans_le ((mem_pool hη).1 hq).2.2.1
  refine ⟨h,?_⟩
  have h' : (idx η p:ℝ) < (idx η q:ℝ) := (mul_lt_mul_iff_left₀ hη).mp (lt_trans (lt_add_of_pos_right _ hη) h)
  exact_mod_cast h'

/-- The first pair alone advances by a multiplicative factor ≥1.78 (e.g. for f272). -/
theorem first_gain {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {η : ℝ} (hη : 0 < η) (x : Reg C) {e : Pair} {w : List Pair} (hw : e::w ∈ pattern s η x.Y) :
    (178/100)*x.Y ≤ (next x e).Y := by
  have he : e ∈ choices x.Y x.t := (pattern_valid hC hM hs hη x hw).1
  have ha := ((mem_rect (axis s η x.Y) (steps s) 0 (e::w)).1 hw).2 0 (by simp)
  change e.1 ∈ axis s η x.Y 0 ∧ e.2 ∈ axis s η x.Y 1 at ha
  have hy : 0 ≤ x.Y := ((primeFlow hC hM).Y_pos x).le
  have h1 := (mul_le_mul_of_nonneg_right (span (s:=s) (i:=0) (by omega)).1 hy).trans (axis_log hη ha.1).2.1
  have h2 := (mul_le_mul_of_nonneg_right (span (s:=s) (i:=1) (by omega)).1 hy).trans (axis_log hη ha.2).2.1
  rw [next_Y he]; linarith only [h1,h2]

/-- A closed-span test on a KEY, not on any particular prime vertex. -/
def readsAxis (s : ℕ) (η Yr : ℝ) (i j : ℕ) := Good η j ∧
  (center s i-4*width s)*Yr < left η j ∧ left η j+η < (center s i+4*width s)*Yr

def reads (s : ℕ) (η Yr : ℝ) (v : List Pair) := v.length = steps s ∧
  ∀ k (hk : k < v.length), readsAxis s η Yr (2*k) v[k].1 ∧ readsAxis s η Yr (2*k+1) v[k].2

theorem reads_of_pattern {s : ℕ} (hs : Odd s) {η Y Yr : ℝ} (hη : 0 < η) (hy : 0 < Y)
    (he : |Yr-Y| ≤ width s*Y) {w : List Pair} (hw : w ∈ pattern s η Y) : reads s η Yr (keys η w) := by
  obtain ⟨hl,ha⟩ := (mem_rect (axis s η Y) (steps s) 0 w).1 hw
  have htest {j p : ℕ} (hj : j < s+3) (hp : p ∈ axis s η Y j) : readsAxis s η Yr j (idx η p) :=
    ⟨((mem_pool hη).1 hp).2.1,rounded_span hη hy hj hp he⟩
  refine ⟨by simpa [keys],?_⟩
  intro k hk; have hk' : k < w.length := by simpa [keys] using hk
  obtain ⟨h1,h2⟩ := ha k hk'; simp only [zero_add] at h1 h2
  have hlen := twice_steps hs
  simpa only [keys,List.getElem_map] using And.intro (htest (by omega) h1) (htest (by omega) h2)

theorem success_of_contains {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {η : ℝ} (x : Reg C) (h : Ready C (width s) η x.Y) (accept : Reg C → List Pair → Prop)
    (ha : ∀ w ∈ pattern s η x.Y, accept x w) :
    successFloor s*x.t/x.Y ≤ (primeFlow hC hM).q (steps s) accept x := by
  apply (success hC hM hs x h).trans
  simp only [Flow.q_eq_sum]; apply sum_le_sum_of_subset_of_nonneg
  · intro w hw; obtain ⟨h1,h2⟩ := mem_filter.mp hw; exact mem_filter.mpr ⟨h1,ha w h2⟩
  · exact fun w _ _ => (primeFlow hC hM).prob_nn x w

/-- Local success also for the reader that only sees the rounded initial height and the cell keys. -/
theorem quantized_success {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {η Yr : ℝ} (x : Reg C) (h : Ready C (width s) η x.Y) (he : |Yr-x.Y| ≤ width s*x.Y) :
    successFloor s*x.t/x.Y ≤ (primeFlow hC hM).q (steps s) (fun _ w => reads s η Yr (keys η w)) x :=
  success_of_contains hC hM hs x h _ (fun _ hw => reads_of_pattern hs h.meshpos h.Ypos he hw)

/-- Literal prime-product version of the fixed block's reciprocal lower bound. -/
theorem pattern_products {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {η : ℝ} (x : Reg C) (h : Ready C (width s) η x.Y) :
    rawFloor s ≤ ∑ a ∈ (pattern s η x.Y).image Pairs.product, 1/(a:ℝ) := by
  have A := primeLabels hC hM
  have hrecover (w) (hw : w ∈ pattern s η x.Y) := A.recover x (pattern_valid hC hM hs h.meshpos x hw)
  rw [sum_image]; swap
  · intro w hw v hv he; apply Pairs.primes_inj; rw [← hrecover w hw,he,hrecover v hv]
  simpa only [A.raw_recip] using pattern_raw hC hM hs h

/-- Instantiates the stopped-flow product client: there is no local success assumption left. -/
theorem marked_products {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) {s : ℕ} (hs : Odd s)
    {Cg : ℝ} (hg : 0 ≤ Cg) (A : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ x : Reg C, x.Y ≤ A*log L →
    let D := primeFlow hC hM
    let P := D.prefixes (steps s) (mark s (mesh Cg L)) (Flow.Ylo L) (Flow.Yhi L) L x
    D.phi x/(12*L) ≤ ∑ d ∈ P.image Pairs.product, 1/(d:ℝ) := by
  filter_upwards [(primeLabels hC hM).f167_products s A (successFloor_pos s),
    eventually_ready C (width_pos s) hg,eventually_ge_atTop (1:ℝ)] with L hF h hL x hx
  apply hF x hx (mark s (mesh Cg L)); intro z hl hu
  have hl' : floorY L ≤ Flow.Ylo L := rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hu' : Flow.Yhi L ≤ ceilY L := rpow_le_rpow_of_exponent_le hL (by norm_num)
  exact success hC hM hs z (h z.Y (hl'.trans hl) (hu.trans hu'))

/-- An instantiation using the proved first Mertens constant, with no arithmetic hypothesis. -/
def actualC : ℝ := firstMertens.choose
lemma actualC_nn : 0 ≤ actualC := firstMertens.choose_spec.1
lemma actualC_error : MassError actualC := firstMertens.choose_spec.2
def actualFlow := primeFlow actualC_nn actualC_error

theorem forced_pattern {s : ℕ} (hs : Odd s) {Cg : ℝ} (hg : 0 ≤ Cg) :
    ∀ᶠ L : ℝ in atTop, ∀ x : Reg actualC, floorY L ≤ x.Y → x.Y ≤ ceilY L →
      successFloor s*x.t/x.Y ≤ ∑ w ∈ (actualFlow.words (steps s) x).filter (mark s (mesh Cg L) x), actualFlow.prob x w :=
  eventually_success actualC_nn actualC_error hs hg

end
end Forced12
