import Submission.Geometry.PairFiniteSwitch

/-! # A two-rim test near a one-sided switch

At an intersection `x+s+t = x+h+r` (`s,t,r` unit, `‖h‖ < 1`),
both shadow tests are transverse. If `b` is absent at `x+t`, the first
rim forces an `a`-arc there. Its shadow forces a `b`-arc at `x+h+r` on
the second rim. This rules out `b` at `x+s`.
-/

namespace Erdos508.Geometry.PairFinite
open Set Filter Topology

variable {C : Cover} {x : ℂ} {a b : Fin 5}

private theorem arc_of_missing (hp : C.PairAt a b x) {v : Circle}
    (hm : b ∉ C.L (x + (v : ℂ))) : C.Arc x (v : ℂ) a := by
  have hc : Continuous (fun s : Circle => x + (s : ℂ) * (v : ℂ)) := by fun_prop
  have hu : ∀ᶠ s : Circle in 𝓝 1, C.L (x + (s : ℂ) * (v : ℂ)) ⊆ C.L (x + (v : ℂ)) := by
    simpa only [Circle.coe_one, one_mul] using (hc.tendsto 1).eventually (C.upper _)
  exact hu.mono fun s hs => (hp (s * v)).resolve_right fun hb => hm (hs hb)

/-- Two unit vectors with a nondegenerate chord sum cannot be parallel. -/
private theorem transverse_of_short_sum {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ‖u + v‖ ∈ Ioo 0 2) : (star u * v).im ≠ 0 := by
  intro him
  have hz : ‖star u * v‖ = 1 := by rw [norm_mul, norm_star, hu, hv, one_mul]
  have hre : (star u * v).re ^ 2 = 1 := by
    have := Complex.sq_norm_sub_sq_re (star u * v)
    rw [hz, him] at this
    linarith
  have hsum : ‖u + v‖ ^ 2 = 2 + 2 * (star u * v).re := by
    rw [add_comm u v, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq v,
      Complex.normSq_eq_norm_sq u, hu, hv, mul_comm (star u) v, Complex.star_def]
    ring
  rcases sq_eq_one_iff.mp hre with he | he
  · rw [he] at hsum
    linarith [(sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr h.2]
  · rw [he] at hsum
    linarith [sq_pos_of_pos h.1]

private theorem short_shift {p h : ℂ} (hp : ‖p‖ = 1) (hh : ‖h‖ < 1) :
    ‖p + h‖ ∈ Ioo 0 2 := by
  constructor
  · have hle : ‖p‖ ≤ ‖p + h‖ + ‖h‖ := by simpa using norm_sub_le (p + h) h
    linarith
  · linarith [norm_add_le p h]

private theorem crossing_conflict (hs : C.Shadows) (hp : C.PairAt a b x) {h : ℂ}
    (hp' : C.PairAt a b (x + h)) {s t : Circle} (hsb : b ∈ C.L (x + (s : ℂ)))
    (htb : b ∉ C.L (x + (t : ℂ))) (hh : ‖h‖ < 1) (hr : ‖(s : ℂ) + (t : ℂ) - h‖ = 1) : False := by
  let r : Circle := ⟨(s : ℂ) + (t : ℂ) - h, mem_sphere_zero_iff_norm.mpr hr⟩
  have hsum : (t : ℂ) + (s : ℂ) = (r : ℂ) + h := by dsimp [r]; ring
  have hdet := transverse_of_short_sum (Circle.norm_coe t) (Circle.norm_coe s)
    (hsum ▸ short_shift (Circle.norm_coe r) hh)
  have hna := hs x (t : ℂ) (s : ℂ) a (arc_of_missing hp htb) (Circle.norm_coe s) hdet
  have hq : x + h + (r : ℂ) = x + (t : ℂ) + (s : ℂ) := by dsimp [r]; ring
  have hArc : C.Arc (x + h) (r : ℂ) b := arc_of_missing hp'.symm (hq ▸ hna)
  have hsum' : (r : ℂ) + -(t : ℂ) = (s : ℂ) + -h := by dsimp [r]; ring
  have ht : ‖-(t : ℂ)‖ = 1 := by rw [norm_neg, Circle.norm_coe]
  have hdet' := transverse_of_short_sum (Circle.norm_coe r) ht
    (hsum' ▸ short_shift (Circle.norm_coe s) (by simpa only [norm_neg] using hh : ‖-h‖ < 1))
  have hnb := hs (x + h) (r : ℂ) (-(t : ℂ)) b hArc ht hdet'
  exact hnb (by rwa [hq, add_right_comm x, add_neg_cancel_right])

/-- The moving second summand starts a third of a turn ahead of `s`. -/
private noncomputable def arm (s : Circle) (θ : ℝ) : Circle := s * sixth ^ 2 * Circle.exp θ

private theorem arm_start (s : Circle) : (s : ℂ) + (arm s 0 : ℂ) = ((s * sixth : Circle) : ℂ) := by
  simp only [arm, Circle.exp_zero, mul_one, Circle.coe_mul, Circle.coe_pow, sixth_sq]
  ring

private theorem arm_inward (s : Circle) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 3)) :
    ‖(s : ℂ) + (arm s θ : ℂ)‖ < 1 := by
  let α := Real.pi / 3 + Real.pi / 3
  let z := Circle.exp (α + θ)
  have hcos : Real.cos (α + θ) < -(1 / 2) := by
    have less := Real.cos_lt_cos_of_nonneg_of_le_pi (x := α) (y := α + θ)
      (by dsimp [α]; positivity) (by dsimp [α]; linarith [hθ.2]) (by linarith [hθ.1])
    have hbase : Real.cos α = -(1 / 2) := by
      rw [show α = Real.pi - Real.pi / 3 by dsimp [α]; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rwa [hbase] at less
  have hre : (z : ℂ).re < -(1 / 2) := by
    rwa [show (z : ℂ).re = Real.cos (α + θ) from Complex.exp_ofReal_mul_I_re _]
  have hin : ‖(z : ℂ) + 1‖ < 1 := by
    by_contra! h
    have hn := Complex.one_le_normSq_iff.mpr h
    simp only [Complex.normSq_add, Circle.normSq_coe, map_one, mul_one] at hn
    linarith
  have heq : arm s θ = s * z := by simp only [arm, z, α, sixth, Circle.exp_add, pow_two, mul_assoc]
  rw [heq, Circle.coe_mul, show (s : ℂ) + (s : ℂ) * z = (s : ℂ) * ((z : ℂ) + 1) by ring,
    norm_mul, Circle.norm_coe, one_mul]
  exact hin

/-- Near this center any other pair-covered center sits in the *closed*
disk seen at the switch. Otherwise the IVT produces a forbidden crossing
strictly inside the gap. The neighborhood may depend on the switch. -/
theorem RightEdge.nearby_bound {s : Circle} (he : RightEdge C x a b s) (hs : C.Shadows)
    (hb : C.BinaryLaw) (hab : a ≠ b) (hp : C.PairAt a b x) :
    ∀ᶠ h : ℂ in 𝓝 0, C.PairAt a b (x + h) → ‖((s * sixth : Circle) : ℂ) - h‖ ≤ 1 := by
  obtain ⟨d, hd, hgap⟩ := (he.two_turns hb hab hp).gap
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hd (by positivity : 0 < Real.pi / 3))
  have hnear : ∀ᶠ h : ℂ in 𝓝 0, ‖(s : ℂ) + (arm s δ : ℂ) - h‖ < 1 := by
    apply (isOpen_lt (by fun_prop) continuous_const).mem_nhds
    simpa only [mem_ofPred_eq, sub_zero] using arm_inward s ⟨hδ, (lt_min_iff.mp hδ').2⟩
  have hsmall : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ < 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  filter_upwards [hnear, hsmall] with h hin hh hp'
  by_contra! hout
  let g (θ : ℝ) := ‖(s : ℂ) + (arm s θ : ℂ) - h‖
  have hg : Continuous g := by dsimp [g, arm]; fun_prop
  obtain ⟨θ, hθ, hcross⟩ := intermediate_value_Ioo' hδ.le hg.continuousOn
    (show 1 ∈ Ioo (g δ) (g 0) from ⟨hin, by simpa only [g, arm_start] using hout⟩)
  exact crossing_conflict hs hp hp' he.rightName
    (hgap θ ⟨hθ.1, hθ.2.trans (lt_min_iff.mp hδ').1⟩) hh hcross

/-- The two closed disks given by antipodal switches touch only at the
original center. No uniform lower bound on center separation is needed. -/
theorem isolated_offset (hs : C.Shadows) (hb : C.BinaryLaw) (hab : a ≠ b) (hp : C.PairAt a b x) :
    ∀ᶠ h : ℂ in 𝓝 0, C.PairAt a b (x + h) → h = 0 := by
  obtain ⟨s, he⟩ := exists_rightEdge hb hab hp
  filter_upwards [he.nearby_bound hs hb hab hp,
    (he.antipode hb hab hp).nearby_bound hs hb hab.symm hp.symm] with h hpos hneg hp'
  let p : ℂ := ((s * sixth : Circle) : ℂ)
  have h₁ : ‖p - h‖ ≤ 1 := hpos hp'
  have h₂ : ‖p + h‖ ≤ 1 := calc
    ‖p + h‖ = ‖-p - h‖ := by rw [show -p - h = -(p + h) by ring, norm_neg]
    _ ≤ 1 := by simpa only [p, neg_mul, Circle.coe_neg] using hneg hp'.symm
  have hpar := parallelogram_law_with_norm ℝ p h
  rw [show ‖p‖ = 1 from Circle.norm_coe _] at hpar
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith [sq_nonneg ‖h‖, (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h₁,
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h₂]

end Erdos508.Geometry.PairFinite
