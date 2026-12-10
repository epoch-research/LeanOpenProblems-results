import Submission.Proof.Patterns

/-! # Two frames of a collapsing template

The reference frame is chosen before the contraction factor or the scale of the second
frame. Normalization is the one in `Template.Realizable`: only the marked centers
must lie in the small ball about the origin. Neither frame is rescaled.

In `ℝ² × ℝ`, `secant a b` is oriented by increasing height. `secant_bracket` computes
its oriented separation from a second line by the change in squared distance.
`Frame.incident_motion` distinguishes a shared finite rotation from a translation;
`Frame.mem_iff_unit_lines` distinguishes exact unit length from mere distance equality.
These are two finite placements, not an interpolating motion or a bound on incidences.
-/

open scoped EuclideanGeometry Topology
open Filter

namespace Audit104.SecantFrames
noncomputable section
open Patterns

variable {q m : ℕ} {T : Template q m} {δ ε : ℝ}

/-- Data, rather than an existential, for an exact normalized realization. -/
structure Frame {q m : ℕ} (T : Template q m) (δ : ℝ) where
  pin : Fin q ↪ ℝ²
  center : Fin m ↪ ℝ²
  incident : ∀ j i, i ∈ T.val j ↔ dist (center j) (pin i) = 1
  normalized : ∀ j, center j ∈ Metric.ball (0 : ℝ²) (δ / 2)

theorem nonempty_frame_iff : Nonempty (Frame T δ) ↔ T.Realizable δ := by
  constructor
  · rintro ⟨A⟩; exact ⟨A.pin, A.center, A.incident, A.normalized⟩
  · rintro ⟨p, z, he, hb⟩; exact ⟨⟨p, z, he, hb⟩⟩

theorem Frame.dist_lt (A : Frame T δ) (j k : Fin m) : dist (A.center j) (A.center k) < δ := by
  have hj := Metric.mem_ball.mp (A.normalized j)
  have hk := Metric.mem_ball.mp (A.normalized k)
  linarith only [dist_triangle_right (A.center j) (A.center k) 0, hj, hk]

/-- Only pins used by at least one row are forced into the thin unit annulus. -/
theorem Frame.pin_annulus (A : Frame T δ) {j : Fin m} {i : Fin q} (h : i ∈ T.val j) :
    |‖A.pin i‖ - 1| < δ / 2 := by
  have hs := abs_dist_sub_le (0 : ℝ²) (A.center j) (A.pin i)
  rw [dist_zero_left, (A.incident j i).mp h, dist_comm 0] at hs
  exact hs.trans_lt (Metric.mem_ball.mp (A.normalized j))

/-- Labelwise contraction; the diagonal is deliberately excluded. -/
def Contracts (A : Frame T δ) (B : Frame T ε) (ρ : ℝ) : Prop :=
  ∀ j k : Fin m, j ≠ k → dist (B.center j) (B.center k) < ρ * dist (A.center j) (A.center k)

/-- Choose one positive diameter below *all* scaled off-diagonal distances of `A`.
Finite intersection works also for zero or one center, without taking an empty minimum. -/
theorem Frame.exists_scale (A : Frame T δ) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ s ∈ Set.Ioo 0 η, ∀ j k : Fin m, j ≠ k → s < ρ * dist (A.center j) (A.center k) := by
  have hall : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j k : Fin m, j ≠ k → s < ρ * dist (A.center j) (A.center k) := by
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun k ↦ ?_
    by_cases he : j = k
    · exact .of_forall fun _ hne ↦ (hne he).elim
    · have hd := dist_pos.mpr (A.center.injective.ne he)
      have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioo 0 (ρ * dist (A.center j) (A.center k)) :=
        Ioo_mem_nhdsGT (mul_pos hρ hd)
      exact hsmall.mono fun _ hs _ ↦ hs.2
  have hcap : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioo 0 η := Ioo_mem_nhdsGT hη
  exact (hcap.and hall).exists

/-- After *any* first frame, choose the second diameter below the requested cap.
Truncating `ρ` at `1` ensures strict shrinkage even if `ρ > 1` is requested. -/
theorem Frame.exists_later (A : Frame T δ) (hT : T.Collapses) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ s ∈ Set.Ioo 0 η, ∃ B : Frame T s, Contracts A B (min ρ 1) := by
  obtain ⟨s, hs, hsep⟩ := A.exists_scale (lt_min hρ zero_lt_one) hη
  obtain ⟨B⟩ := nonempty_frame_iff.mpr (hT s hs.1)
  exact ⟨s, hs, B, fun j k hjk ↦ (B.dist_lt j k).trans (hsep j k hjk)⟩

/-- Two exact frames with arbitrarily small initial diameter and arbitrarily strong
simultaneous strict contraction. The first frame is independent even of `ρ` and `η`. -/
theorem exists_two_frames (hT : T.Collapses) (hδ : 0 < δ) :
    ∃ A : Frame T δ, ∀ (ρ η : ℝ), 0 < ρ → 0 < η →
      ∃ s ∈ Set.Ioo 0 (min δ η), ∃ B : Frame T s, Contracts A B (min ρ 1) := by
  obtain ⟨A⟩ := nonempty_frame_iff.mpr (hT δ hδ)
  exact ⟨A, fun _ _ hρ hη ↦ A.exists_later hT hρ (lt_min hδ hη)⟩

/- The affine rotation chart. -/

/-- Counterclockwise quarter-turn. -/
def J (v : ℝ²) : ℝ² := !₂[-v 1, v 0]

@[simp] theorem J_zero_coord (v : ℝ²) : J v 0 = -v 1 := rfl
@[simp] theorem J_one_coord (v : ℝ²) : J v 1 = v 0 := rfl

theorem J_injective : Function.Injective J := by
  intro v w h
  apply PiLp.ext; intro i; fin_cases i
  · exact congrArg (fun u : ℝ² ↦ u 1) h
  · exact neg_injective (congrArg (fun u : ℝ² ↦ u 0) h)

def det (v w : ℝ²) : ℝ := v 0 * w 1 - v 1 * w 0

/-- A nonhorizontal affine line in `ℝ² × ℝ`, oriented by increasing height.
Its direction in these coordinates is `(slope, 1)`. -/
structure HeightLine where
  foot : ℝ²
  slope : ℝ²

def HeightLine.trace (L : HeightLine) (t : ℝ) : ℝ² := L.foot + t • L.slope

def HeightLine.carrier (L : HeightLine) : Set (ℝ² × ℝ) := {u | u.1 = L.trace u.2}

/-- Oriented separation, using the convention `[Δfoot, Δslope]`: this is the scalar
triple product of `(L.slope,1)`, `(M.slope,1)` and `(L.foot - M.foot,0)`. -/
def HeightLine.bracket (L M : HeightLine) : ℝ := det (L.foot - M.foot) (L.slope - M.slope)

theorem HeightLine.trace_sub (L M : HeightLine) (t : ℝ) :
    L.trace t - M.trace t = (L.foot - M.foot) + t • (L.slope - M.slope) := by
  simp only [trace, smul_sub]; abel

/-- The oriented determinant can be measured at *any* common height. -/
theorem HeightLine.det_trace (L M : HeightLine) (t : ℝ) :
    det (L.trace t - M.trace t) (L.slope - M.slope) = L.bracket M := by
  simp [det, trace, bracket]; ring

theorem HeightLine.disjoint_iff (L M : HeightLine) :
    Disjoint L.carrier M.carrier ↔ ∀ t, L.trace t ≠ M.trace t := by
  rw [Set.disjoint_left]
  constructor
  · intro hd t he
    exact hd (a := (L.trace t, t)) rfl he
  · rintro hn ⟨c,t⟩ hL hM
    exact hn t ((show c = L.trace t from hL).symm.trans hM)

private theorem existsUnique_zero_height {x v : ℝ²} (hv : v ≠ 0) (h : det x v = 0) :
    ∃! t : ℝ, x + t • v = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, v j ≠ 0 := by
    by_contra! hz; exact hv (PiLp.ext hz)
  have h01 := sub_eq_zero.mp h
  have minor (i k : Fin 2) : x i * v k = x k * v i := by
    fin_cases i <;> fin_cases k <;> first | rfl | exact h01 | exact h01.symm
  refine ⟨-x j / v j, ?_, ?_⟩
  · apply PiLp.ext; intro i
    change x i + (-x j / v j) * v i = 0
    field_simp [hj]; linear_combination minor i j
  · intro t ht
    have he : x j + t * v j = 0 := congrArg (fun w : ℝ² ↦ w j) ht
    apply (eq_div_iff hj).mpr; linarith only [he]

theorem HeightLine.existsUnique_trace_eq {L M : HeightLine} (h : L.bracket M = 0)
    (hn : L.slope ≠ M.slope) : ∃! t : ℝ, L.trace t = M.trace t := by
  obtain ⟨t, ht, hu⟩ := existsUnique_zero_height (sub_ne_zero.mpr hn) h
  have he (s : ℝ) : L.trace s = M.trace s ↔ (L.foot - M.foot) + s • (L.slope - M.slope) = 0 := by
    rw [← L.trace_sub, sub_eq_zero]
  exact ⟨t, (he t).mpr ht, fun s hs ↦ hu s ((he s).mp hs)⟩

/-- Zero bracket means intersection in this chart *or* the same direction at infinity. -/
theorem HeightLine.bracket_eq_zero_iff (L M : HeightLine) :
    L.bracket M = 0 ↔ (∃ t, L.trace t = M.trace t) ∨ L.slope = M.slope := by
  constructor
  · intro h; by_cases hn : L.slope = M.slope
    · exact Or.inr hn
    · exact Or.inl (existsUnique_trace_eq h hn).exists
  · rintro (⟨t, ht⟩ | he)
    · rw [← L.det_trace M t, ht]; simp [det]
    · simp [bracket, he, det]

theorem HeightLine.skew_iff (L M : HeightLine) :
    L.bracket M ≠ 0 ↔ L.slope ≠ M.slope ∧ Disjoint L.carrier M.carrier := by
  rw [ne_eq, L.bracket_eq_zero_iff, not_or, not_exists, L.disjoint_iff, and_comm]

/-- The line of finite rotations carrying `a` to `b`, in center/height coordinates. -/
def secant (a b : ℝ²) : HeightLine := ⟨(1/2 : ℝ) • (a + b), (1/2 : ℝ) • J (b - a)⟩

theorem secant_trace (a b : ℝ²) (t : ℝ) :
    (secant a b).trace t = (1/2 : ℝ) • ((a + b) + t • J (b - a)) := by
  unfold HeightLine.trace secant; module

private theorem dist_sq_coords (a c : ℝ²) :
    dist a c ^ 2 = (a 0 - c 0)^2 + (a 1 - c 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp only [Real.dist_eq, sq_abs]

/-- Exact finite-motion identity. Swapping the line labels does not change the sign;
contraction of the inter-label distance makes the bracket strictly negative. -/
theorem secant_bracket (a b c d : ℝ²) :
    (secant a b).bracket (secant c d) = (dist b d ^ 2 - dist a c ^ 2) / 4 := by
  simp only [HeightLine.bracket, secant, det, dist_sq_coords, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, J_zero_coord, J_one_coord]; ring

theorem secant_bracket_neg_iff (a b c d : ℝ²) :
    (secant a b).bracket (secant c d) < 0 ↔ dist b d < dist a c := by
  rw [secant_bracket, ← sq_lt_sq₀ (dist_nonneg (x := b) (y := d)) (dist_nonneg (x := a) (y := c))]
  constructor <;> intro h <;> linarith only [h]

theorem secant_bracket_zero_iff (a b c d : ℝ²) :
    (secant a b).bracket (secant c d) = 0 ↔ dist a c = dist b d := by
  rw [secant_bracket, ← sq_eq_sq₀ (dist_nonneg (x := a) (y := c)) (dist_nonneg (x := b) (y := d))]
  constructor <;> intro h <;> linarith only [h]

theorem secant_slope_eq_iff (a b c d : ℝ²) :
    (secant a b).slope = (secant c d).slope ↔ b - a = d - c := by
  change (1/2 : ℝ) • J (b - a) = (1/2 : ℝ) • J (d - c) ↔ _
  rw [smul_right_inj (by norm_num : (1/2 : ℝ) ≠ 0), J_injective.eq_iff]

/-- Equality of inter-label distances is *not* equivalent to a finite-height meeting
alone. Equal displacements give a common translation, including the identity. -/
theorem dist_eq_iff_meet_or_translate (a b c d : ℝ²) :
    dist a c = dist b d ↔ (∃ t, (secant a b).trace t = (secant c d).trace t) ∨ b - a = d - c := by
  rw [← secant_bracket_zero_iff a b c d, HeightLine.bracket_eq_zero_iff, secant_slope_eq_iff]

theorem trace_sub_of_translation {a b c d : ℝ²} (h : b - a = d - c) (t : ℝ) :
    (secant a b).trace t - (secant c d).trace t = a - c := by
  rw [HeightLine.trace_sub, (secant_slope_eq_iff ..).mpr h, sub_self, smul_zero, add_zero]
  change (1/2 : ℝ) • (a + b) - (1/2 : ℝ) • (c + d) = a - c
  rw [sub_eq_iff_eq_add.mp h]; module

/-- For distinct first-frame points with preserved distance, there is either a unique
finite meeting height or a common translation with disjoint parallel affine lines. -/
theorem motion_cases_of_dist_eq {a b c d : ℝ²} (hac : a ≠ c) (hd : dist a c = dist b d) :
    (∃! t, (secant a b).trace t = (secant c d).trace t) ∨
      (b - a = d - c ∧ Disjoint (secant a b).carrier (secant c d).carrier) := by
  by_cases he : b - a = d - c
  · refine Or.inr ⟨he, (HeightLine.disjoint_iff ..).mpr fun t ht ↦ ?_⟩
    apply hac; apply sub_eq_zero.mp
    rw [← trace_sub_of_translation he t, ht, sub_self]
  · exact Or.inl (HeightLine.existsUnique_trace_eq ((secant_bracket_zero_iff ..).mpr hd)
      (fun hs ↦ he ((secant_slope_eq_iff ..).mp hs)))

/-- Rotation about `o` in the rational half-angle chart `t = cot(θ/2)`. The cosine
and sine coefficients give the matrix with columns `(C,S)` and `(-S,C)`.
`t = 0` is a half-turn; the identity rotation is not at finite height. -/
def rotateAbout (t : ℝ) (o x : ℝ²) : ℝ² :=
  o + ((t^2 - 1) / (t^2 + 1)) • (x - o) + (2*t / (t^2 + 1)) • J (x - o)

theorem rotation_coefficients (t : ℝ) :
    ((t^2 - 1) / (t^2 + 1))^2 + (2*t / (t^2 + 1))^2 = 1 := by
  field_simp; ring

/-- Finite-height points of the secant line are *exactly* the centers of the specified
rotations sending `a` to `b`; this includes `a = b`. -/
theorem rotateAbout_eq_iff (t : ℝ) (o a b : ℝ²) :
    rotateAbout t o a = b ↔ o = (secant a b).trace t := by
  constructor <;> rintro rfl <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    simp [HeightLine.trace, secant, rotateAbout] <;> field_simp <;> ring

theorem trace_eq_iff_shared_rotation (t : ℝ) (a b c d : ℝ²) :
    (secant a b).trace t = (secant c d).trace t ↔
      ∃ o, rotateAbout t o a = b ∧ rotateAbout t o c = d := by
  simp only [rotateAbout_eq_iff]
  constructor
  · intro h; exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, h⟩; exact h

theorem rotateAbout_isometry (t : ℝ) (o : ℝ²) : Isometry (rotateAbout t o) := by
  refine Isometry.of_dist_eq fun x y ↦ ((dist_eq_iff_meet_or_translate ..).mpr ?_).symm
  exact Or.inl ⟨t, (trace_eq_iff_shared_rotation ..).mpr ⟨o, rfl, rfl⟩⟩

/-- Metric information *in addition* to the oriented separation. -/
def HeightLine.energy (L M : HeightLine) : ℝ := dist L.foot M.foot ^ 2 + dist L.slope M.slope ^ 2

theorem secant_energy (a b c d : ℝ²) :
    (secant a b).energy (secant c d) = (dist a c ^ 2 + dist b d ^ 2) / 2 := by
  simp only [HeightLine.energy, secant, dist_sq_coords, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, J_zero_coord, J_one_coord]; ring

/-- Meeting (possibly at infinity) only tests distance *equality*. With the energy
test it certifies the prescribed length `1` in both frames. -/
theorem secant_unit_iff (a b c d : ℝ²) :
    dist a c = 1 ∧ dist b d = 1 ↔
      (secant a b).bracket (secant c d) = 0 ∧ (secant a b).energy (secant c d) = 1 := by
  rw [secant_bracket_zero_iff, secant_energy]
  constructor
  · rintro ⟨hu, hv⟩; norm_num [hu, hv]
  · rintro ⟨he, hsum⟩
    rw [← he] at hsum
    have hsq : dist a c ^ 2 = (1 : ℝ) ^ 2 := by linarith only [hsum]
    have hu := (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq
    exact ⟨hu, he ▸ hu⟩

/- Application to the two labeled families. -/

abbrev Frame.outputLine (A : Frame T δ) (B : Frame T ε) (j : Fin m) : HeightLine :=
  secant (A.center j) (B.center j)

abbrev Frame.pinLine (A : Frame T δ) (B : Frame T ε) (i : Fin q) : HeightLine :=
  secant (A.pin i) (B.pin i)

variable {A : Frame T δ} {B : Frame T ε} {ρ : ℝ}

/-- A single sign for the entire oriented family of output lines. -/
theorem Contracts.output_bracket_neg (hc : Contracts A B ρ) (hρ : ρ ≤ 1) {j k : Fin m}
    (hjk : j ≠ k) : (A.outputLine B j).bracket (A.outputLine B k) < 0 :=
  (secant_bracket_neg_iff ..).mpr ((hc j k hjk).trans_le (mul_le_of_le_one_left dist_nonneg hρ))

theorem Contracts.output_skew (hc : Contracts A B ρ) (hρ : ρ ≤ 1) {j k : Fin m} (hjk : j ≠ k) :
    (A.outputLine B j).slope ≠ (A.outputLine B k).slope ∧
      Disjoint (A.outputLine B j).carrier (A.outputLine B k).carrier :=
  (HeightLine.skew_iff ..).mp (hc.output_bracket_neg hρ hjk).ne

/-- The matrix is recovered exactly, not by claiming that all nonedges are skew. -/
theorem Frame.mem_iff_unit_lines (A : Frame T δ) (B : Frame T ε) (j : Fin m) (i : Fin q) :
    i ∈ T.val j ↔ (A.outputLine B j).bracket (A.pinLine B i) = 0 ∧
      (A.outputLine B j).energy (A.pinLine B i) = 1 := by
  rw [← secant_unit_iff]
  exact ⟨fun h ↦ ⟨(A.incident j i).mp h, (B.incident j i).mp h⟩, fun h ↦ (A.incident j i).mpr h.1⟩

/-- A marked unit bar gives a shared rotation at a unique finite height (see
`trace_eq_iff_shared_rotation`), or an equal displacement at its two ends and no
affine intersection. No choice of a generic pose is needed. -/
theorem Frame.incident_motion (A : Frame T δ) (B : Frame T ε) {j : Fin m} {i : Fin q}
    (h : i ∈ T.val j) :
    (∃! t, (A.outputLine B j).trace t = (A.pinLine B i).trace t) ∨
      (B.center j - A.center j = B.pin i - A.pin i ∧
        Disjoint (A.outputLine B j).carrier (A.pinLine B i).carrier) := by
  have ha := (A.incident j i).mp h
  exact motion_cases_of_dist_eq (dist_pos.mp (ha ▸ zero_lt_one)) (ha.trans ((B.incident j i).mp h).symm)

end
end Audit104.SecantFrames
