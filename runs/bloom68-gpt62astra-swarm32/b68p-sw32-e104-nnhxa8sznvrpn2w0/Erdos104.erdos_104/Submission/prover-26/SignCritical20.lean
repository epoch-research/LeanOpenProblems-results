import Mathlib

/-!
# Critical witnesses for strict sign vectors in the real plane

A compact domain is enclosed by zeros of `R`; its interior test walls must also be
zeros of `R`. Maximizing `(exp (v · x) * R(x))²` in the weak sign cell of a witness
produces an interior point of the same *strict* sign cell. Without a constraint
both tilted partial derivatives vanish; on a polynomial zero locus the determinant
of the constraint gradient and the tilted gradient vanishes (also at singularities).
-/

noncomputable section
open Set Filter MvPolynomial
open scoped Topology BigOperators

namespace Erdos104.SignCritical20

abbrev Input := Fin 2 → ℝ
abbrev Poly := MvPolynomial (Fin 2) ℝ

/-- `c` is the squared radius. -/
def disk (c : ℝ) : Set Input := {x | x 0 ^ 2 + x 1 ^ 2 ≤ c}

def cutoff (c : ℝ) : Poly := C c - X 0 ^ 2 - X 1 ^ 2

def Walls {ι : Type*} (h : ι → Poly) (R : Poly) (D : Set Input) : Prop :=
  (∀ x ∈ frontier D, eval x R = 0) ∧
    ∀ x ∈ D, ∀ j, eval x (h j) = 0 → eval x R = 0

def SameSigns {ι : Type*} (h : ι → Poly) (w x : Input) : Prop :=
  ∀ j, 0 < eval w (h j) * eval x (h j)

lemma SameSigns.pos_iff {ι : Type*} {h : ι → Poly} {w x : Input} (hs : SameSigns h w x) (j : ι) :
    0 < eval w (h j) ↔ 0 < eval x (h j) := by
  rcases mul_pos_iff.mp (hs j) with ⟨hw, hx⟩ | ⟨hw, hx⟩
  · exact iff_of_true hw hx
  · exact iff_of_false hw.not_gt hx.not_gt

/-- The `{-1,0,1}`-valued sign vector, for applications indexing by integer signs. -/
def intSigns {ι : Type*} (h : ι → Poly) (x : Input) (j : ι) : ℤ :=
  (SignType.sign (eval x (h j)) : ℤ)

lemma SameSigns.intSigns_eq {ι : Type*} {h : ι → Poly} {w x : Input} (hs : SameSigns h w x) :
    intSigns h w = intSigns h x := by
  funext j
  rcases mul_pos_iff.mp (hs j) with ⟨hw, hx⟩ | ⟨hw, hx⟩
  · simp only [intSigns, sign_pos hw, sign_pos hx]
  · simp only [intSigns, sign_neg hw, sign_neg hx]

def crit (R : Poly) (v : Input) (i : Fin 2) : Poly := pderiv i R + C (v i) * R

def curveCrit (f R : Poly) (v : Input) : Poly :=
  pderiv 0 f * crit R v 1 - pderiv 1 f * crit R v 0

private def rad (x : Input) : ℝ := x 0 ^ 2 + x 1 ^ 2

private lemma rad_cont : Continuous rad :=
  ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)

private lemma rad_nonneg (x : Input) : 0 ≤ rad x := add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma disk_closed (c : ℝ) : IsClosed (disk c) :=
  isClosed_le rad_cont continuous_const

private lemma interior_of_rad_lt {x : Input} {c : ℝ} (h : rad x < c) : x ∈ interior (disk c) :=
  ((isOpen_lt rad_cont continuous_const).subset_interior_iff.mpr
    (show {y | rad y < c} ⊆ disk c from fun y hy => le_of_lt (show rad y < c from hy))) h

theorem disk_isCompact (c : ℝ) : IsCompact (disk c) := by
  refine (isCompact_Icc (a := fun _ : Fin 2 => -(c + 1)) (b := fun _ => c + 1)).of_isClosed_subset
    (disk_closed c) ?_
  intro x hx
  change x 0 ^ 2 + x 1 ^ 2 ≤ c at hx
  constructor <;> intro i <;> fin_cases i <;> dsimp <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - 1/2),
      sq_nonneg (x 1 - 1/2), sq_nonneg (x 0 + 1/2), sq_nonneg (x 1 + 1/2)]

@[simp] theorem eval_cutoff (c : ℝ) (x : Input) : eval x (cutoff c) = c - x 0 ^ 2 - x 1 ^ 2 := by
  simp [cutoff]

theorem cutoff_frontier (c : ℝ) : ∀ x ∈ frontier (disk c), eval x (cutoff c) = 0 := by
  intro x hx
  rw [(disk_closed c).frontier_eq] at hx
  have h₁ : rad x ≤ c := hx.1
  have h₂ : c ≤ rad x := le_of_not_gt (fun h => hx.2 (interior_of_rad_lt h))
  rw [eval_cutoff]
  dsimp [rad] at h₁ h₂
  linarith

theorem exists_disk_cutoff (t : Finset Input) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ t, w ∈ interior (disk c) ∧ 0 < eval w (cutoff c) := by
  let c := (∑ w ∈ t, rad w) + 1
  refine ⟨c, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun w _ => rad_nonneg w) zero_lt_one, ?_⟩
  intro w hw
  have hl : rad w ≤ ∑ y ∈ t, rad y := Finset.single_le_sum (fun y _ => rad_nonneg y) hw
  have hlt : rad w < c := by dsimp [c]; linarith
  refine ⟨interior_of_rad_lt hlt, ?_⟩
  rw [eval_cutoff]
  dsimp [rad] at hlt
  linarith

theorem cutoff_mul_walls {ι : Type*} [Fintype ι] (h : ι → Poly) (c : ℝ) :
    Walls h (cutoff c * ∏ j, h j) (disk c) := by
  constructor
  · intro x hx
    rw [map_mul, cutoff_frontier c x hx, zero_mul]
  · intro x _ j hj
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]

/-- Replace the wall polynomial using a zero-set implication on the compact domain. -/
lemma Walls.mono_zero {ι : Type*} {h : ι → Poly} {R S : Poly} {D : Set Input}
    (hwalls : Walls h R D) (hD : IsClosed D) (hRS : ∀ x ∈ D, eval x R = 0 → eval x S = 0) :
    Walls h S D :=
  ⟨fun x hx => hRS x (hD.frontier_subset hx) (hwalls.1 x hx),
    fun x hx j hj => hRS x hx (hwalls.2 x hx j hj)⟩

/-- For finitely many strict witnesses, one disk and one product polynomial supply
all the hypotheses at once. The criticality theorems also allow any other `R`. -/
theorem exists_cutoff_walls {ι : Type*} [Fintype ι] (h : ι → Poly) (t : Finset Input)
    (ht : ∀ w ∈ t, ∀ j, eval w (h j) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ Walls h (cutoff c * ∏ j, h j) (disk c) ∧
      ∀ w ∈ t, w ∈ interior (disk c) ∧ eval w (cutoff c * ∏ j, h j) ≠ 0 := by
  obtain ⟨c, hc, hmem⟩ := exists_disk_cutoff t
  refine ⟨c, hc, cutoff_mul_walls h c, fun w hw => ⟨(hmem w hw).1, ?_⟩⟩
  rw [map_mul, map_prod]
  exact mul_ne_zero (hmem w hw).2.ne' (Finset.prod_ne_zero_iff.mpr fun j _ => ht w hw j)

private def dotL (v : Input) : Input →L[ℝ] ℝ := ∑ i, v i • ContinuousLinearMap.proj i

private def objective (R : Poly) (v x : Input) : ℝ :=
  (Real.exp (dotL v x) * eval x R) ^ 2

private lemma objective_cont (R : Poly) (v : Input) : Continuous (objective R v) :=
  (((dotL v).continuous.rexp).mul R.continuous_eval).pow 2

/-- The topological argument is the same with or without an extra closed constraint `Z`. -/
private theorem exists_localMaxOn {ι : Type*} [Finite ι] {h : ι → Poly} {R : Poly} {D Z : Set Input}
    (hD : IsCompact D) (hwalls : Walls h R D) (v : Input) (hZ : IsClosed Z) {w : Input}
    (hw : w ∈ D) (hz : w ∈ Z) (hRw : eval w R ≠ 0) :
    ∃ x ∈ interior D, x ∈ Z ∧ SameSigns h w x ∧ eval x R ≠ 0 ∧ IsLocalMaxOn (objective R v) Z x := by
  let weakCell : Set Input := ⋂ j, {y | 0 ≤ eval w (h j) * eval y (h j)}
  have hcell : IsClosed weakCell := isClosed_iInter fun j =>
    isClosed_le continuous_const (continuous_const.mul (h j).continuous_eval)
  have hw' : w ∈ (D ∩ Z) ∩ weakCell :=
    ⟨⟨hw, hz⟩, mem_iInter.mpr fun j => mul_self_nonneg (eval w (h j))⟩
  obtain ⟨x, hx, hm⟩ := ((hD.inter_right hZ).inter_right hcell).exists_isMaxOn ⟨w, hw'⟩
    (objective_cont R v).continuousOn
  have hp : 0 < objective R v w := sq_pos_of_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hRw)
  have hRx : eval x R ≠ 0 := by
    intro h
    have := hp.trans_le (isMaxOn_iff.mp hm w hw')
    simp [objective, h] at this
  have hxD : x ∈ D := hx.1.1
  have hxI : x ∈ interior D := (mem_interior_iff_notMem_frontier hxD).mpr
    fun hxF => hRx (hwalls.1 x hxF)
  have hs : SameSigns h w x := by
    intro j
    apply lt_of_le_of_ne (mem_iInter.mp hx.2 j)
    exact (mul_ne_zero (fun e => hRw (hwalls.2 w hw j e)) (fun e => hRx (hwalls.2 x hxD j e))).symm
  refine ⟨x, hxI, hx.1.2, hs, hRx, ?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, ∀ j, 0 < eval w (h j) * eval y (h j) :=
    eventually_all.mpr fun j => (isOpen_lt continuous_const
      (continuous_const.mul (h j).continuous_eval)).mem_nhds (hs j)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp hxI, hnear] with y hyD hy hyZ
  exact isMaxOn_iff.mp hm y ⟨⟨hyD, hyZ⟩, mem_iInter.mpr fun j => (hy j).le⟩

/-- Evaluation is strictly Fréchet differentiable, with the formal partials as coordinates. -/
private lemma hasStrict_eval (p : Poly) (x : Input) : ∃ A : Input →L[ℝ] ℝ,
    HasStrictFDerivAt (fun y => eval y p) A x ∧
      ∀ i, A (Pi.single i (1 : ℝ)) = eval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, fun i => ?_⟩
    · simpa only [eval_C] using (hasStrictFDerivAt_const (𝕜 := ℝ) a x)
    · simp
  | add p q hp hq =>
    obtain ⟨A, hA, ha⟩ := hp
    obtain ⟨B, hB, hb⟩ := hq
    refine ⟨A + B, ?_, fun i => ?_⟩
    · simpa only [map_add, Pi.add_def] using hA.add hB
    · simp [ha, hb]
  | mul_X p j hp =>
    obtain ⟨A, hA, ha⟩ := hp
    refine ⟨eval x p • ContinuousLinearMap.proj j + x j • A, ?_, fun i => ?_⟩
    · simpa only [map_mul, eval_X, Pi.mul_def] using hA.mul (hasStrictFDerivAt_apply (𝕜 := ℝ) j x)
    · by_cases hij : j = i
      · subst j
        simp [ha, add_comm, mul_comm]
      · simp [ha, hij, mul_comm]

private lemma dotL_single (v : Input) (i : Fin 2) : dotL v (Pi.single i (1 : ℝ)) = v i := by
  fin_cases i <;> simp [dotL]

/-- Differentiating the square of the tilt gives one *common nonzero* factor `k`
for both partials. Retaining this factor covers either sign of `R(x)`. -/
private lemma hasStrict_objective (R : Poly) (v x : Input) (hR : eval x R ≠ 0) :
    ∃ (A : Input →L[ℝ] ℝ) (k : ℝ), k ≠ 0 ∧ HasStrictFDerivAt (objective R v) A x ∧
      ∀ i, A (Pi.single i (1 : ℝ)) = k * eval x (crit R v i) := by
  obtain ⟨P, hP, hp⟩ := hasStrict_eval R x
  have ht := ((dotL v).hasStrictFDerivAt (x := x)).exp.mul hP
  let e := Real.exp (dotL v x)
  let T : Input →L[ℝ] ℝ := e • P + eval x R • e • dotL v
  let s := e * eval x R
  refine ⟨s • T + s • T, 2 * e ^ 2 * eval x R,
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.exp_ne_zero _))) hR, ?_, fun i => ?_⟩
  · change HasStrictFDerivAt (fun y => (Real.exp (dotL v y) * eval y R) ^ 2) _ x
    simpa only [sq, Pi.mul_def] using ht.mul ht
  · simp [s, T, hp, dotL_single, crit, smul_eq_mul]
    ring

/-- Without an extra constraint, both tilted partials vanish at a strict-sign witness. -/
theorem exists_critical {ι : Type*} [Finite ι] {h : ι → Poly} {R : Poly} {D : Set Input}
    (hD : IsCompact D) (hwalls : Walls h R D) (v : Input) {w : Input}
    (hw : w ∈ D) (hRw : eval w R ≠ 0) :
    ∃ x ∈ interior D, SameSigns h w x ∧ eval x R ≠ 0 ∧ ∀ i, eval x (crit R v i) = 0 := by
  obtain ⟨x, hI, _, hs, hR, hm⟩ := exists_localMaxOn hD hwalls v isClosed_univ hw (mem_univ w) hRw
  obtain ⟨A, k, hk, hA, ha⟩ := hasStrict_objective R v x hR
  have h0 := (isLocalMaxOn_univ_iff.mp hm).hasFDerivAt_eq_zero hA.hasFDerivAt
  refine ⟨x, hI, hs, hR, fun i => ?_⟩
  apply (mul_eq_zero.mp ?_).resolve_left hk
  rw [← ha i, h0]; rfl

private lemma det_eq_zero_of_relation {u z : Input} {a b : ℝ} (hab : (a, b) ≠ 0)
    (h : ∀ i, a * u i + b * z i = 0) : u 0 * z 1 - u 1 * z 0 = 0 := by
  by_contra hd
  apply hab
  apply Prod.ext
  · apply (mul_eq_zero.mp ?_).resolve_right hd
    linear_combination z 1 * h 0 - z 0 * h 1
  · apply (mul_eq_zero.mp ?_).resolve_right hd
    linear_combination u 0 * h 1 - u 1 * h 0

/-- The constrained witness satisfies the determinant equation, even if the zero locus
of `f` has singular points or is the whole plane. -/
theorem exists_curve_critical {ι : Type*} [Finite ι] {h : ι → Poly} {R : Poly} {D : Set Input}
    (hD : IsCompact D) (hwalls : Walls h R D) (v : Input) (f : Poly) {w : Input}
    (hw : w ∈ D) (hRw : eval w R ≠ 0) (hfw : eval w f = 0) :
    ∃ x ∈ interior D, eval x f = 0 ∧ SameSigns h w x ∧ eval x R ≠ 0 ∧ eval x (curveCrit f R v) = 0 := by
  obtain ⟨x, hx, hfx, hs, hR, hm⟩ := exists_localMaxOn hD hwalls v
    (isClosed_eq f.continuous_eval continuous_const) hw hfw hRw
  change eval x f = 0 at hfx
  have he : IsLocalExtrOn (objective R v) {y | eval y f = eval x f} x := by
    rw [hfx]; exact Or.inr hm
  obtain ⟨A, hA, ha⟩ := hasStrict_eval f x
  obtain ⟨B, k, hk, hB, hb⟩ := hasStrict_objective R v x hR
  obtain ⟨a, b, hab, heq⟩ := he.exists_multipliers_of_hasStrictFDerivAt_1d hA hB
  have hcoeff : (a, b * k) ≠ 0 := by simpa [Prod.mk_eq_zero, hk] using hab
  have hrel (i : Fin 2) : a * eval x (pderiv i f) + (b * k) * eval x (crit R v i) = 0 := by
    simpa [ha, hb, smul_eq_mul, mul_assoc] using DFunLike.congr_fun heq (Pi.single i (1 : ℝ))
  refine ⟨x, hx, hfx, hs, hR, ?_⟩
  unfold curveCrit
  rw [map_sub, map_mul, map_mul]
  exact det_eq_zero_of_relation hcoeff hrel

end Erdos104.SignCritical20
