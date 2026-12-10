import Submission.HN.ResearchDense4.CrossingDisk
import Mathlib.Topology.Order.ProjIcc


namespace HN4.Crossing
open Set
open scoped unitInterval

abbrev Square := I × I

def leftSide : Set Square := {x | x.1 = 0}
def rightSide : Set Square := {x | x.1 = 1}
def bottomSide : Set Square := {x | x.2 = 0}
def topSide : Set Square := {x | x.2 = 1}

theorem isClosed_leftSide : IsClosed leftSide := isClosed_eq continuous_fst continuous_const
theorem isClosed_rightSide : IsClosed rightSide := isClosed_eq continuous_fst continuous_const
theorem isClosed_bottomSide : IsClosed bottomSide := isClosed_eq continuous_snd continuous_const
theorem isClosed_topSide : IsClosed topSide := isClosed_eq continuous_snd continuous_const


theorem square_fixedPoint (f : Square → Square) (hf : Continuous f) : ∃ x, f x = x := by
  let e : Square → ClosedUnitDisk := fun x => ⟨⟨(x.1 : ℝ)/2, (x.2 : ℝ)/2⟩, by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |(x.1 : ℝ)/2| + |(x.2 : ℝ)/2| ≤ 1
    rw [abs_of_nonneg (div_nonneg x.1.property.1 (by norm_num)),
      abs_of_nonneg (div_nonneg x.2.property.1 (by norm_num))]
    linarith [x.1.property.2, x.2.property.2]⟩
  let p : ClosedUnitDisk → Square := fun z =>
    (projIcc 0 1 zero_le_one (2 * z.val.re), projIcc 0 1 zero_le_one (2 * z.val.im))
  have he : Continuous e := by dsimp [e]; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hpe (x : Square) : p (e x) = x := by
    simp [p, e, show ∀ t : ℝ, 2 * (t / 2) = t by intro; ring]
  obtain ⟨z, hz⟩ := disk_fixedPoint (e ∘ f ∘ p) (he.comp (hf.comp hp))
  exact ⟨p z, (hpe _).symm.trans (congrArg p hz)⟩

private theorem zero_of_clip_fixed (x : I) (t : ℝ) (h0 : x = 0 → t ≤ 0)
    (h1 : x = 1 → 0 ≤ t) (h : projIcc 0 1 zero_le_one ((x : ℝ) - t) = x) : t = 0 := by
  have h' := congrArg (fun y : I => (y : ℝ)) h
  change max 0 (min 1 ((x : ℝ) - t)) = (x : ℝ) at h'
  rcases le_total ((x : ℝ) - t) 0 with ha | ha
  · rw [min_eq_right (ha.trans zero_le_one), max_eq_left ha] at h'
    have := h0 (Subtype.ext h'.symm)
    linarith
  rcases le_total 1 ((x : ℝ) - t) with hb | hb
  · rw [min_eq_left hb, max_eq_right zero_le_one] at h'
    have := h1 (Subtype.ext h'.symm)
    linarith
  rw [min_eq_right hb, max_eq_right ha] at h'
  linarith


theorem poincare_miranda (f g : Square → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hl : ∀ x ∈ leftSide, f x ≤ 0) (hr : ∀ x ∈ rightSide, 0 ≤ f x)
    (hb : ∀ x ∈ bottomSide, g x ≤ 0) (ht : ∀ x ∈ topSide, 0 ≤ g x) :
    ∃ x, f x = 0 ∧ g x = 0 := by
  let F : Square → Square := fun x => (projIcc 0 1 zero_le_one ((x.1 : ℝ) - f x),
    projIcc 0 1 zero_le_one ((x.2 : ℝ) - g x))
  obtain ⟨x, hx⟩ := square_fixedPoint F (by dsimp [F]; fun_prop)
  exact ⟨x, zero_of_clip_fixed _ _ (hl x) (hr x) (congrArg Prod.fst hx),
    zero_of_clip_fixed _ _ (hb x) (ht x) (congrArg Prod.snd hx)⟩

end HN4.Crossing
