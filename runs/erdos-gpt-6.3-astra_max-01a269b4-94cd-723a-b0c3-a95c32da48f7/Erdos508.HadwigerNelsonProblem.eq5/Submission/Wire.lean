import Submission.Rarity

/-!
# Crossing a connected interface

An interface reaching the center `x` gives a sign on the unit circle,
according as points of the interface extend past the circle of radius one
about a rim point, or into its interior. A limiting secant direction fixes
such a sign off a pair of antipodal angles (there may be *more* signs).
-/

open Set Filter Topology Metric
open scoped Real ComplexConjugate
noncomputable section
namespace HN

def Side (b : Bool) (z x : ℂ) : Prop := if b then dist z x < 1 else 1 < dist z x

@[simp] lemma side_in (z x : ℂ) : Side true z x ↔ dist z x < 1 := by simp [Side]
@[simp] lemma side_out (z x : ℂ) : Side false z x ↔ 1 < dist z x := by simp [Side]

lemma Side.near {b : Bool} {z x : ℂ} (h : Side b z x) : ∀ᶠ w in 𝓝 z, Side b w x := by
  cases b
  · exact (isOpen_lt continuous_const (continuous_id.dist (continuous_const (y := x)))).eventually_mem h
  · exact (isOpen_ball (x := x) (ε := 1)).eventually_mem h

lemma freq_side (b : Bool) {z x : ℂ} (h : dist z x = 1) : ∃ᶠ w in 𝓝 z, Side b w x := by
  cases b
  · exact freq_out h
  · exact freq_in h

/-- A signed sinusoid, positive on `(a,a+3)` and of period 6. -/
def wave (a t : ℝ) : ℝ := Real.sin ((t-a)*(π/3))

lemma wave_flip (a t : ℝ) : wave a (t+3) = -wave a t := by
  unfold wave
  rw [show (t+3-a)*(π/3) = (t-a)*(π/3) + π by ring, Real.sin_add_pi]

lemma wave_period (a : ℝ) : Function.Periodic (wave a) 6 := by
  intro t
  rw [show t+6=t+3+3 by ring, wave_flip, wave_flip, neg_neg]

lemma wave_pos {a t : ℝ} (ha : a < t) (hb : t < a+3) : 0 < wave a t :=
  Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

lemma wave_neg {a t : ℝ} (ha : a-3 < t) (hb : t < a) : wave a t < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

lemma wave_eq_zero {a t : ℝ} : wave a t = 0 ↔ ∃ n : ℤ, t = a + n * 3 := by
  rw [wave, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_right_cancel₀ Real.pi_ne_zero (by linarith)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n, by ring⟩

/-- When `t` is not critical this is the side blocked by the tangent sign. -/
def facing (a t : ℝ) : Bool := decide (0 < wave a t)

lemma facing_flip {a t : ℝ} (h : wave a t ≠ 0) : facing a (t+3) = !(facing a t) := by
  simp [facing, wave_flip]; grind

private lemma limiting_direction {K : Set ℂ} {x : ℂ} (hc : IsPreconnected K)
    (hx : x ∈ K) (hne : ∃ y ∈ K, y ≠ x) :
    ∃ a : ℝ, ∀ t, wave a t ≠ 0 → ∃ z ∈ K, Side (!(facing a t)) (rim x t) z := by
  obtain ⟨y,hy,hyx⟩ := hne
  have he : x ∈ closure (K \ {x}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hε (dist_pos.mpr hyx))
    obtain ⟨z,hz,hze⟩ := hc.intermediate_value hx hy (f:=fun z => dist z x)
      (by fun_prop) (show r ∈ Icc (dist x x) (dist y x) from
        ⟨by simpa using hr.le, hr'.le.trans (min_le_right _ _)⟩)
    rw [← hze] at hr hr'
    exact ⟨z,⟨hz,dist_pos.mp hr⟩,by rw [dist_comm]; exact hr'.trans_le (min_le_left _ _)⟩
  obtain ⟨z,hz,hzlim⟩ := mem_closure_iff_seq_limit.mp he
  let u (n : ℕ) := NormedSpace.normalize (z n - x)
  have hn (n : ℕ) : u n ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact NormedSpace.norm_normalize (sub_ne_zero.mpr (hz n).2)
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq hn
  rw [mem_sphere, dist_zero_right] at hv
  obtain ⟨b,rfl⟩ := exists_turn hv
  refine ⟨b+3/2,fun t ht => ?_⟩
  have hw : (turn b * conj (turn t)).re = -wave (b+3/2) t := by
    rw [← turn_sub, turn_re, wave, show (t-(b+3/2))*(π/3) = -((b-t)*(π/3))-π/2 by ring,
      Real.sin_sub_pi_div_two, Real.cos_neg, neg_neg]
  have hlim' : Tendsto (fun n => ((u (φ n)) * conj (turn t)).re) atTop (𝓝 (-wave (b+3/2) t)) := by
    rw [← hw]
    exact (Complex.continuous_re.tendsto _).comp (hlim.mul_const _)
  have hz' : Tendsto (fun n => ‖z (φ n)-x‖) atTop (𝓝 0) := by
    simpa using ((hzlim.comp hφ.tendsto_atTop).sub_const x).norm
  have hd (n : ℕ) : dist (rim x t) (z n)^2 = 1 +
      ‖z n - x‖ * (‖z n - x‖ - 2 * (u n * conj (turn t)).re) := by
    rw [dist_comm, dist_eq_norm, rim, ← sub_sub, dist_turn_sq]
    have he : ((z n-x)*conj (turn t)).re = ‖z n-x‖ * (u n * conj (turn t)).re := by
      conv_lhs => rw [← NormedSpace.norm_smul_normalize (z n-x), Complex.real_smul, mul_assoc]
      simp [u]
    rw [he]
    ring
  have hsign := hz'.sub (hlim'.const_mul 2)
  rcases ht.lt_or_gt with hl|hl
  · obtain ⟨n,hn⟩ := (hsign.eventually (gt_mem_nhds (show 0 - 2 * -wave (b+3/2) t < 0 by linarith))).exists
    refine ⟨z (φ n),(hz _).1,?_⟩
    simp only [facing, not_lt.mpr hl.le, decide_false, Bool.not_false, side_in]
    have hp := mul_neg_of_pos_of_neg (norm_pos_iff.mpr (sub_ne_zero.mpr (show z (φ n) ≠ x from (hz _).2))) hn
    nlinarith [hd (φ n)]
  · obtain ⟨n,hn⟩ := (hsign.eventually (lt_mem_nhds (show 0 < 0 - 2 * -wave (b+3/2) t by linarith))).exists
    refine ⟨z (φ n),(hz _).1,?_⟩
    simp only [facing, hl, decide_true, Bool.not_true, side_out]
    have hp := mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (show z (φ n) ≠ x from (hz _).2))) hn
    nlinarith [hd (φ n), dist_nonneg (x := rim x t) (y := z (φ n))]

/-- A choice of a connected interface with its center and limiting direction. -/
structure Wire (S : Cover) (x : ℂ) (i j : C) where
  K : Set ℂ
  connected : IsPreconnected K
  sub : K ⊆ S i ∩ S j
  mem : x ∈ K
  reaches : ∃ y ∈ K, y ≠ x
  phase : ℝ
  signal : ∀ t, wave phase t ≠ 0 → ∃ z ∈ K, Side (!(facing phase t)) (rim x t) z

variable {S : Cover} {x : ℂ} {i j : C}

def link.wire (h : link S x i j) : Wire S x i j := Classical.choice (by
  obtain ⟨K,hc,hs,hx,hn⟩ := h
  obtain ⟨a,ha⟩ := limiting_direction hc hx hn
  exact ⟨⟨K,hc,hs,hx,hn,a,ha⟩⟩)

namespace Wire
variable (W : Wire S x i j) {t : ℝ} {b : Bool}

/-- A hit blocks both colors in the indicated open half-neighborhood. -/
def Hit (t : ℝ) (b : Bool) : Prop := ∃ z ∈ W.K, Side (!b) (rim x t) z

def Good (t : ℝ) : Prop := ∃ b, W.Hit t b

lemma hit (ht : wave W.phase t ≠ 0) : W.Hit t (facing W.phase t) := W.signal t ht

lemma good (ht : wave W.phase t ≠ 0) : W.Good t := ⟨_, W.hit ht⟩

lemma hit_near (h : W.Hit t b) : ∀ᶠ s in 𝓝 t, W.Hit s b := by
  obtain ⟨z,hz,he⟩ := h
  exact ((continuous_rim x).continuousAt.eventually he.near).mono fun _ ha => ⟨z,hz,ha⟩

lemma hit_flip (t : ℝ) : W.Hit t true ∨ W.Hit (t+3) true := by
  obtain ⟨y,hy,he⟩ := W.reaches
  by_cases ht : 1 < dist (rim x t) y
  · exact .inl ⟨y,hy,ht⟩
  exact .inr ⟨y,hy, lt_of_not_ge fun h => he (Bin.antipodal (le_of_not_gt ht) h)⟩

lemma block (P : Paint S) (h : W.Hit t b) : ∀ᶠ z in 𝓝 (rim x t),
    Side b z x → i ∉ pal S z ∧ j ∉ pal S z := by
  obtain ⟨y,hy,he⟩ := h
  filter_upwards [he.near] with z hz hs
  cases b
  · exact ⟨P.crosses W.connected (W.sub.trans inter_subset_left) hy W.mem hz hs,
      P.crosses W.connected (W.sub.trans inter_subset_right) hy W.mem hz hs⟩
  · exact ⟨P.crosses W.connected (W.sub.trans inter_subset_left) W.mem hy hs hz,
      P.crosses W.connected (W.sub.trans inter_subset_right) W.mem hy hs hz⟩

end Wire
end HN
