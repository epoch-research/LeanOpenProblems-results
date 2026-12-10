import Submission.Radial.Length
import Submission.Radial.Polynomial
import Submission.Radial.Squared
import Submission.Radial.Subspaces
import Submission.Radial.CircleGram

/-! # Planar radial coefficients: continuous part plus an origin spike

The argument involves no measurability in the point of evaluation. The squared-radius
line coefficient is used only on the interior of its plateau: there, substitution of
the square polynomial tests its continuous part using the line-singular coefficient.
-/

noncomputable section

namespace Erdos508.Radial
open Filter Topology Polynomial Set

private theorem box_ext (M : Length) {a b : ℝ} {f g : ℝ → ℝ}
    (he : ∀ t ∈ Icc a b, f t = g t) : M.box a b f = M.box a b g := by
  apply congrArg M.mass
  funext t
  by_cases ht : a ≤ t ∧ t < b
  · simp only [cut, if_pos ht, he t ⟨ht.1, ht.2.le⟩]
  · simp only [cut, if_neg ht]

private theorem box_le_on (M : Length) {a b : ℝ} {f g : ℝ → ℝ} (hf : UB f) (hg : UB g)
    (he : ∀ t ∈ Icc a b, f t ≤ g t) : M.box a b f ≤ M.box a b g := by
  apply M.mass_mono (testCut a b hf) (testCut a b hg)
  intro t
  by_cases ht : a ≤ t ∧ t < b
  · simpa only [cut, if_pos ht] using he t ⟨ht.1, ht.2.le⟩
  · simp only [cut, if_neg ht, le_refl]

private theorem box_pos_detect (M : Length) {f : ℝ → ℝ} (hf : UB f) {x : ℝ}
    (hfc : ContinuousAt f x) {U : Set ℝ} (hU : U ∈ 𝓝 x)
    (h : ∀ a b : ℝ, Icc a b ⊆ U → M.box a b f = 0) : f x = 0 := by
  by_contra hn
  have hc := Metric.continuousAt_iff.mp hfc (|f x| / 2) (by positivity)
  obtain ⟨δ, hδ, hd⟩ := hc
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hU
  let y := x + min ε δ / 2
  have hxy : x < y := by exact lt_add_of_pos_right _ (half_pos (lt_min hε hδ))
  have hclose {t : ℝ} (ht : t ∈ Icc x y) : dist t x < min ε δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have := ht.2
    dsimp only [y] at this
    linarith [lt_min hε hδ]
  have hxyU : Icc x y ⊆ U := fun t ht => he ((hclose ht).trans_le (min_le_left _ _))
  have hz := h x y hxyU
  have hd' {t : ℝ} (ht : t ∈ Icc x y) : |f t - f x| < |f x| / 2 :=
    hd ((hclose ht).trans_le (min_le_right _ _))
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have e := box_le_on M hf (ubConst (f x / 2)) (a := x) (b := y) (fun t ht => by
      have hh := hd' ht
      rw [abs_of_neg hneg] at hh
      linarith [(abs_lt.mp hh).2])
    rw [hz, boxConst, max_eq_left (sub_nonneg.mpr hxy.le)] at e
    exact (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg (by norm_num)) (sub_pos.mpr hxy)).not_ge e
  · have e := box_le_on M (ubConst (f x / 2)) hf (a := x) (b := y) (fun t ht => by
      have hh := hd' ht
      rw [abs_of_pos hpos] at hh
      linarith [(abs_lt.mp hh).1])
    rw [hz, boxConst, max_eq_left (sub_nonneg.mpr hxy.le)] at e
    exact (mul_pos (half_pos hpos) (sub_pos.mpr hxy)).not_ge e

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem ub_coeff {G : Type*} [AddGroup G] (T : Action G H) (v h : H) (f : ℝ → G) :
    UB (fun t => inner ℝ v (T.op (f t) h)) := by
  exact ⟨‖v‖ * ‖h‖, fun _ => by simpa only [LinearIsometryEquiv.norm_map] using
    (norm_inner_le_norm (𝕜 := ℝ) v (T.op _ h))⟩

/-- A polynomial interval test of any line coefficient sees only the continuous subspace. -/
private theorem box_poly_cProj (M : Length) (T : Action ℝ H) (v h : H)
    (p : ℝ[X]) (hp : 0 < p.natDegree) (a b : ℝ) :
    M.box a b (fun t => inner ℝ v (T.op (p.eval t) h)) =
    M.box a b (fun t => inner ℝ (T.cProj v) (T.op (p.eval t) (T.cProj h))) := by
  calc
    _ = M.box a b (fun t => inner ℝ (T.cProj v) (T.op (p.eval t) (T.cProj h)) +
        inner ℝ (T.sProj v) (T.op (p.eval t) (T.sProj h))) :=
      box_ext M fun t _ => T.coeff_split v h (p.eval t)
    _ = _ := by rw [boxAdd M a b (ub_coeff T _ _ _) (ub_coeff T _ _ _),
      box_poly_singular M T _ _ (T.isSVec_sProj h) p hp, add_zero]

/-- The auxiliary line coefficient's continuous part vanishes inside its plateau. -/
private theorem continuous_part_zero_on_plateau {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (M : Length) (T : Action ℝ H)
    (h : H) (hs : IsSVec T h) (S : Action ℝ K) (U V : K) {A B z : ℝ} (hA : 0 < A)
    (hAz : A < z) (hzB : z < B) (hplate : ∀ r ∈ Icc A B,
      inner ℝ U (S.op r V) = (A/2) * inner ℝ h (T.op (Real.sqrt r) h)) :
    inner ℝ (S.cProj U) (S.op z (S.cProj V)) = 0 := by
  let x := Real.sqrt z
  have hx : 0 < x := Real.sqrt_pos.2 (hA.trans hAz)
  have hxx : x ^ 2 = z := Real.sq_sqrt (hA.trans hAz).le
  let D := {t : ℝ | 0 < t ∧ A < t^2 ∧ t^2 < B}
  have hD : D ∈ 𝓝 x := by
    apply (isOpen_lt continuous_const continuous_id |>.inter
      ((isOpen_lt continuous_const (continuous_id.pow 2)).inter
        (isOpen_lt (continuous_id.pow 2) continuous_const))).mem_nhds
    change 0 < x ∧ A < x^2 ∧ x^2 < B
    rw [hxx]
    exact ⟨hx, hAz, hzB⟩
  rw [← hxx]
  apply box_pos_detect M (f := fun t => inner ℝ (S.cProj U) (S.op (t^2) (S.cProj V)))
    (ub_coeff S _ _ _) (by simpa only [Function.comp_def, Pi.pow_apply, id_eq] using
      ((S.continuous_coeff_cProj (S.cProj U) V).comp (continuous_id.pow 2)).continuousAt (x := x)) hD
  intro a b hab
  calc
    _ = M.box a b (fun t => inner ℝ U (S.op (t^2) V)) := by
      have e := (box_poly_cProj M S U V (X^2) (by simp) a b).symm
      simp_rw [Polynomial.eval_X_pow] at e
      exact e
    _ = M.box a b (fun t => A/2 * inner ℝ h (T.op t h)) := by
      apply box_ext M
      intro t ht
      obtain ⟨ht₀, ht₁, ht₂⟩ := hab ht
      rw [hplate _ ⟨ht₁.le, ht₂.le⟩, Real.sqrt_sq ht₀.le]
    _ = 0 := by
      have e : M.box a b (fun t => inner ℝ h (T.op t h)) = 0 := by
        simpa only [eval_X] using box_poly_singular M T h h hs X (by simp) a b
      rw [boxMul M a b _ (ub_coeff T h h (fun t => t)), e, mul_zero]

/-- The squared-radius test on any compact positive polynomial window. -/
private theorem box_sqrt_poly (M : Length) (T : Action ℂ H) (h : H)
    (hs : IsSVec (realLine T) h) (g : ℝ → ℝ)
    (hreal : ∀ t, inner ℝ h ((realLine T).op t h) = g t)
    (hg : ∀ x : ℂ, inner ℝ h (T.op x h) = g ‖x‖)
    (p : ℝ[X]) (hp : 0 < p.natDegree) (a b : ℝ)
    (hpos : ∀ t, a ≤ t → t ≤ b → 0 < p.eval t) :
    M.box a b (fun t => g (Real.sqrt (p.eval t))) = 0 := by
  by_cases hab : a ≤ b
  · obtain ⟨l, hl, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) p.continuous.continuousOn
    obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) p.continuous.continuousOn
    let A := p.eval l / 2
    let B := p.eval u + 1
    have hA : 0 < A := half_pos (hpos l hl.1 hl.2)
    have hbounds (t : ℝ) (ht : t ∈ Icc a b) : A < p.eval t ∧ p.eval t < B := by
      have h₁ := isMinOn_iff.mp hmin t ht
      have h₂ := isMaxOn_iff.mp hmax t ht
      dsimp only [A, B]
      constructor <;> linarith [hpos l hl.1 hl.2]
    obtain ⟨S, U, V, ℓ, _, _, hflat, hcoef⟩ := exists_squared_coefficient M T h g hg hA
      (le_of_lt ((hbounds l hl).1.trans (hbounds l hl).2))
    have flat (z : ℝ) (hz : z ∈ Icc A B) :
        inner ℝ U (S.op z V) = (A/2) * inner ℝ h ((realLine T).op (Real.sqrt z) h) := by
      rw [hcoef, hflat _ hz, hreal]
    have hgub : UB (fun t => g (Real.sqrt (p.eval t))) := by
      simpa only [hreal] using ub_coeff (realLine T) h h (fun t => Real.sqrt (p.eval t))
    have he : (A/2) * M.box a b (fun t => g (Real.sqrt (p.eval t))) = 0 := calc
      _ = M.box a b (fun t => (A/2) * g (Real.sqrt (p.eval t))) := (boxMul M a b _ hgub).symm
      _ = M.box a b (fun t => inner ℝ U (S.op (p.eval t) V)) := by
        apply box_ext M
        intro t ht
        rw [hcoef, hflat _ ⟨(hbounds t ht).1.le, (hbounds t ht).2.le⟩]
      _ = M.box a b (fun _ => 0) := by
        rw [box_poly_cProj M S U V p hp]
        exact box_ext M fun t ht => continuous_part_zero_on_plateau M (realLine T) h hs S U V
          hA (hbounds t ht).1 (hbounds t ht).2 flat
      _ = 0 := by simp [boxConst]
    exact (mul_eq_zero.mp he).resolve_left (half_pos hA).ne'
  · calc
      _ = M.box a b (fun _ => 0) := box_ext M (fun t ht => False.elim (hab (ht.1.trans ht.2)))
      _ = 0 := by simp [boxConst]

/-- In a real isometric translation action of the plane, the noncontinuous part of a
rotation-fixed vector has pairwise orthogonal translates. The acting groups need not
act continuously in their parameters, even on the original vector. -/
theorem singular_coeff_zero (T : Action ℂ H) (rot : Circle → H ≃ₗᵢ[ℝ] H)
    (hrot : ∀ (u : Circle) (z : ℂ) (v : H), rot u (T.op z v) = T.op ((u:ℂ)*z) (rot u v))
    {v : H} (hfix : ∀ u, rot u v = v) {z : ℂ} (hz : z ≠ 0) :
    inner ℝ (T.sProj v) (T.op z (T.sProj v)) = 0 := by
  obtain ⟨M⟩ := length_nonempty
  let h := T.sProj v
  obtain ⟨hf, hs⟩ := sProj_rotation_fixed_line_singular T rot hrot hfix
  let g (t : ℝ) := inner ℝ h ((realLine T).op t h)
  have hg (x : ℂ) : inner ℝ h (T.op x h) = g ‖x‖ := coeff_eq_realLine_norm_of_rotation_fixed T rot hrot hf x
  rw [show inner ℝ (T.sProj v) (T.op z (T.sProj v)) = g ‖z‖ from hg z]
  exact circle_zero_of_poly_means M T h g hg (box_sqrt_poly M T h hs g (fun _ => rfl) hg) ‖z‖ (norm_pos_iff.mpr hz)

/-- Off the origin, exact values come from the physically continuous subspace alone. -/
theorem coeff_eq_continuous_off_zero (T : Action ℂ H) (rot : Circle → H ≃ₗᵢ[ℝ] H)
    (hrot : ∀ (u : Circle) (z : ℂ) (v : H), rot u (T.op z v) = T.op ((u:ℂ)*z) (rot u v))
    {v : H} (hfix : ∀ u, rot u v = v) {z : ℂ} (hz : z ≠ 0) :
    inner ℝ v (T.op z v) = inner ℝ (T.cProj v) (T.op z (T.cProj v)) := by
  rw [T.coeff_split, singular_coeff_zero T rot hrot hfix hz, add_zero]

end Erdos508.Radial
