import Submission.H.Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

namespace OpenAux
variable {l t : Line z} {x : ℝ} {p : Pt} {i : R} {δ : ℝ}

/-- Two tents vanishing at `x` detect displacement on either side of `x`. -/
lemma tents {y r : ℝ} (h : |y-x| ≤ r) :
    |y-x| ≤ tent (x+r) r y + tent (x-r) r y := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  unfold tent
  rw [abs_of_nonpos (show y-(x+r) ≤ 0 by linarith),
    abs_of_nonneg (show 0 ≤ y-(x-r) by linarith),
    show r - -(y-(x+r)) = y-x by ring, show r - (y-(x-r)) = -(y-x) by ring,
    abs_eq_max_neg]
  exact max_le ((le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _)))
    ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _)))

lemma shift (h : l.role ≠ t.role) (p : Pt) (x : ℝ) :
    (l.m-t.m)*(l.inter t-x) =
      t.m*p.1 + t.b - p.2 - (t.m*(p.1-x) + (l.m*x+l.b-p.2)) := by
  linear_combination AlignAux.cross h

/-- Under confinement of tent mass to `x`, the thick family near `p` must
contain a line crossing `l` arbitrarily close to `x`. -/
lemma near (h₀ : ∀ y r : ℝ, 0 < r → r ≤ |y-x| → l.θ y r ≤ 0)
    (hi : l.role ≠ i) (hδ : 0 < δ)
    (h : Thick fun t : Line z => t.Active ∧ t.role = i ∧ closedTo t p δ) :
    ∃ t : Line z, t.role = i ∧ closedTo t p δ ∧ |l.inter t-x| < δ := by
  by_contra! bad
  have hk := zero_lt_one.trans_le a.hk
  let r := a.K * (δ + (a.K * |p.1-x| + |l.m*x+l.b-p.2|))
  have hr : 0 < r := by unfold r; positivity
  have hs := (FormAux.fund l (x+r) r hr).add (FormAux.fund l (x-r) r hr)
  have ht : 0 < l.θ (x+r) r + l.θ (x-r) r := by
    refine Z.Sum.zero.strict hs (fun t => ?_) hδ (h.mono ?_)
    · by_cases he : l.role = t.role
      · simp [Z.cone, he]
      simp only [Z.cone, if_neg he, mul_one, tent]
      exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · rintro t ⟨_, hti, hp⟩
      have hn : l.role ≠ t.role := by rwa [hti]
      have hb : |l.inter t-x| ≤ r := by
        refine (AlignAux.pull (Line.sep hn) _).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
        rw [shift hn p x]
        unfold closedTo at hp
        refine (abs_sub _ _).trans (add_le_add hp.le ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right t.mag (abs_nonneg _)
      simpa only [Z.cone, if_neg hn, mul_one, zero_add] using (bad t hti hp).trans (tents hb)
  exact (add_nonpos (h₀ (x+r) r hr (by rw [add_sub_cancel_left, abs_of_pos hr]))
    (h₀ (x-r) r hr (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr]))).not_gt ht

lemma approx (h₀ : ∀ y r : ℝ, 0 < r → r ≤ |y-x| → l.θ y r ≤ 0)
    (hi : l.role ≠ i) (hδ : 0 < δ)
    (h : Thick fun t : Line z => t.Active ∧ t.role = i ∧ closedTo t p δ) :
    ∃ t : Line z, t.role = i ∧ |t.m*(p.1-x) + (l.m*x+l.b-p.2)| ≤ (1+(a.K+a.K))*δ := by
  obtain ⟨t, ht, hp, hx⟩ := near h₀ hi hδ h
  have hn : l.role ≠ t.role := by rwa [ht]
  have hk := zero_lt_one.trans_le a.hk
  have hb : |(l.m-t.m)*(l.inter t-x)| ≤ (a.K+a.K)*δ := by
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add l.mag t.mag)) hx.le (abs_nonneg _) (by positivity)
  rw [shift hn p x, abs_sub_comm] at hb
  unfold closedTo at hp
  refine ⟨t, ht, ?_⟩
  linarith only [hp, hb, abs_sub_abs_le_abs_sub (t.m*(p.1-x) + (l.m*x+l.b-p.2)) (t.m*p.1+t.b-p.2)]

lemma vanish {v c : ℝ} (hc : 0 < c) (h : ∀ δ : ℝ, 0 < δ → |v| ≤ c*δ) : v = 0 := by
  by_contra hv
  have hp := abs_pos.mpr hv
  have ht := h (|v| / 2 / c) (by positivity)
  rw [mul_div_cancel₀ _ hc.ne'] at ht
  exact (half_lt_self hp).not_ge ht

/-- Two transverse roles determine the common point of concentration. -/
lemma point_eq (h₀ : ∀ y r : ℝ, 0 < r → r ≤ |y-x| → l.θ y r ≤ 0)
    (h : ∀ j : R, ∀ ε : ℝ, 0 < ε →
      Thick fun t : Line z => t.Active ∧ t.role = j ∧ closedTo t p ε) :
    p = l.point x := by
  have roles : ∀ i : R, ∃ j k : R, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨j, k, hj, hk, hjk⟩ := roles l.role
  have hK := zero_lt_one.trans_le a.hk
  let c := 1+(a.K+a.K)
  have hc : 0 < c := by unfold c; positivity
  have hx : p.1-x = 0 := by
    refine vanish (c := a.K*(c+c)) (by positivity) ?_
    intro ε hε
    obtain ⟨t, ht, et⟩ := approx h₀ hj hε (h j ε hε)
    obtain ⟨u, hu, eu⟩ := approx h₀ hk hε (h k ε hε)
    have htu : t.role ≠ u.role := by rwa [ht, hu]
    refine (AlignAux.pull (Line.sep htu) _).trans ?_
    rw [mul_assoc a.K, add_mul]
    apply mul_le_mul_of_nonneg_left _ hK.le
    rw [sub_mul, ← add_sub_add_right_eq_sub _ _ (l.m*x+l.b-p.2)]
    exact (abs_sub _ _).trans (add_le_add et eu)
  have hy : l.m*x+l.b-p.2 = 0 := by
    refine vanish hc ?_
    intro ε hε
    obtain ⟨t, _, et⟩ := approx h₀ hj hε (h j ε hε)
    simpa only [hx, mul_zero, zero_add] using et
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy).symm

lemma away (l : Line z) (x : ℝ) :
    ∃ y r : ℝ, 0 < r ∧ r ≤ |y-x| ∧ 0 < l.θ y r := by
  by_contra! h₀
  obtain ⟨p, hp, h⟩ := diverse z
  have hzero : (0 : Pt) = l.point x := point_eq h₀ fun j ε he => (h j ε he).1
  have hp' : p = l.point x := point_eq h₀ fun j ε he => (h j ε he).2
  rw [hp'.trans hzero.symm, norm_zero] at hp
  exact zero_ne_one hp

lemma active_away (hs : ∀ i, ∃ m, Seen z i m) (hg : Gates z) (hl : l.Active) (hi : l.role ≠ i) :
    ∀ x : ℝ, ∃ b : Line z, b.Active ∧ b.role = i ∧ x ≠ l.inter b := by
  obtain ⟨m, hm⟩ := hs i
  obtain ⟨g, hsupport, hgate⟩ := hg i m hm 1 one_pos
  obtain ⟨w, hw, hrate⟩ := hgate l hl hi
  intro x
  obtain ⟨y, r, hr, hyr, hθ⟩ := away l x
  by_contra! bad
  apply (mul_pos hθ hw).ne'
  refine (hrate y r hr).eq Z.Sum.zero ?_
  intro t
  by_cases ht : g t = 0
  · simp [Z.cone, ht]
  obtain ⟨ha, hti, _⟩ := (hsupport t).2 ht
  have hzero : tent y r (l.inter t) = 0 := by
    rw [← bad t ha hti, tent, abs_sub_comm x y]
    exact max_eq_left (sub_nonpos.mpr hyr)
  simp [Z.cone, hzero]

end OpenAux

theorem opened (hs : ∀ i, ∃ m, Seen z i m) (hg : Gates z) : Opened z := by
  intro l hl
  constructor
  · obtain ⟨y, r, hr, _, hθ⟩ := OpenAux.away l 0
    exact smooth ⟨y, r, hr, hθ⟩
  · intro i hi
    have cross := OpenAux.active_away hs hg hl hi
    obtain ⟨b, hb, hbi, _⟩ := cross 0
    obtain ⟨b', hb', hbi', hne⟩ := cross (l.inter b)
    exact ⟨b, b', hb, hb', hbi, hbi', hne⟩

end Erdos104.H
