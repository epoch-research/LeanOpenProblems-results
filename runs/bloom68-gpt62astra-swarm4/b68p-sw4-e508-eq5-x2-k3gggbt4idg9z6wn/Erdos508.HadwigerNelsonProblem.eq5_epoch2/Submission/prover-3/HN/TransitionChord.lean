import Submission.HN.Basic

/-! # Counting switches on chords of a disk

All measures here are *unnormalized*. `vol₂` is the product of the two plane
area measures. The two-coordinate change of variables factors through shears
and a single planar scalar dilation. In particular no regularity of the
sampled mask beyond measurability is needed.
-/

namespace HN.Transition
open MeasureTheory Metric Set Filter
open scoped ENNReal

abbrev unitD : Set Plane := closedBall 0 1
abbrev pairs : Set (Plane × Plane) := unitD ×ˢ unitD
noncomputable abbrev vol₂ : Measure (Plane × Plane) := (volume : Measure Plane).prod volume

abbrev level (g : Plane → ℝ) (v : ℝ) := {z | g z = v} ∩ unitD
abbrev middle (g : Plane → ℝ) := {z | 0 < g z ∧ g z < 1} ∩ unitD

noncomputable def chord (t : ℝ) (p : Plane × Plane) : Plane := p.1 + t • (p.2 - p.1)

@[simp] theorem chord_zero (p : Plane × Plane) : chord 0 p = p.1 := by simp [chord]
@[simp] theorem chord_one (p : Plane × Plane) : chord 1 p = p.2 := by simp [chord]

theorem chord_mem {t : ℝ} (ht : t ∈ Icc 0 1) {p : Plane × Plane} (hp : p ∈ pairs) :
    chord t p ∈ unitD := by
  have h := (convex_closedBall (0 : Plane) 1).lineMap_mem hp.1 hp.2 ht
  simpa [AffineMap.lineMap_apply, chord, add_comm] using h

/-- Pushforward by any two *distinct* chord parameters. The planar Jacobian
factor is `(t-s)^(-2)`; it is not the one-dimensional factor `|t-s|^(-1)`. -/
theorem chord_measurePreserving {s t : ℝ} (hst : t ≠ s) :
    MeasurePreserving (fun p : Plane × Plane ↦ (chord s p, chord t p)) vol₂
      (ENNReal.ofReal ((t-s)^2)⁻¹ • vol₂) := by
  let k := ENNReal.ofReal ((t-s)^2)⁻¹
  have hs : MeasurePreserving (fun p : Plane × Plane ↦ (p.1, p.2 + s • p.1)) vol₂ vol₂ :=
    (MeasurePreserving.id (volume : Measure Plane)).skew_product (g := fun x y ↦ y + s • x)
      (by dsimp [Function.uncurry]; fun_prop) (ae_of_all _ fun x ↦ map_add_right_eq_self _ _)
  have hd : MeasurePreserving (fun z : Plane ↦ (t-s) • z) volume (k • volume) :=
    ⟨measurable_const_smul _, by
      simpa [k, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (t-s)))] using
        Measure.map_addHaar_smul (volume : Measure Plane) (sub_ne_zero.mpr hst)⟩
  have hd' := (MeasurePreserving.id (volume : Measure Plane)).prod hd
  rw [Measure.prod_smul_right] at hd'
  have sw : MeasurePreserving Prod.swap vol₂ vol₂ := Measure.measurePreserving_swap
  have h := ((measurePreserving_prod_add (volume : Measure Plane) volume).smul_measure k).comp
    (hd'.comp (sw.comp (hs.comp (sw.comp
      (measurePreserving_prod_neg_add (volume : Measure Plane) volume)))))
  convert h using 1
  funext p
  dsimp [chord, Function.comp, Prod.map, Prod.swap, id]
  congr 1 <;> push_cast <;> ring

/-- On any subset of the preimage of `S`, the joint mass is bounded by the
unrestricted pushforward. -/
private theorem chord_bound {s t : ℝ} (hst : t ≠ s) {S D : Set (Plane × Plane)}
    (hm : MeasurableSet S) (hfin : vol₂ S ≠ ∞)
    (h : ∀ p ∈ D, (chord s p, chord t p) ∈ S) :
    vol₂.real D ≤ ((t-s)^2)⁻¹ * vol₂.real S := by
  have he := (chord_measurePreserving hst).measure_preimage hm.nullMeasurableSet
  rw [Measure.smul_apply, smul_eq_mul] at he
  have hle := (measure_mono (μ := vol₂) (show D ⊆ _ from h)).trans_eq he
  simpa [measureReal_def, ENNReal.toReal_mul, inv_nonneg.mpr (sq_nonneg (t-s))] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle

theorem finite_pairs : vol₂ pairs ≠ ∞ := by
  rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne

/-- Each intermediate point sees at most four times uniform disk density:
use the joint law with the farther *parameter* endpoint. -/
theorem chord_marginal {t : ℝ} {T : Set Plane} (hT : T ⊆ unitD) (hm : MeasurableSet T) :
    vol₂.real (pairs ∩ chord t ⁻¹' T) ≤ 4 * (volume.real unitD * volume.real T) := by
  have hcoef (u : ℝ) (hu : 1/2 ≤ u) : (u^2)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos (by linarith))]
    nlinarith [mul_nonneg (by linarith : 0 ≤ u-1/2) (by linarith : 0 ≤ u+1/2)]
  rcases le_total t (1/2) with ht | ht
  · have h := chord_bound (s := t) (t := 1) (by linarith) (D := pairs ∩ chord t ⁻¹' T)
        (hm.prod measurableSet_closedBall)
        (measure_ne_top_of_subset (Set.prod_mono hT Subset.rfl) finite_pairs)
        (fun p hp ↦ ⟨hp.2, by simpa using hp.1.2⟩)
    rw [measureReal_prod_prod, mul_comm (volume.real T)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hcoef _ (by linarith)) (by positivity))
  · have h := chord_bound (s := 0) (t := t) (by linarith) (D := pairs ∩ chord t ⁻¹' T)
        (measurableSet_closedBall.prod hm)
        (measure_ne_top_of_subset (Set.prod_mono Subset.rfl hT) finite_pairs)
        (fun p hp ↦ ⟨by simpa using hp.1.1, hp.2⟩)
    rw [measureReal_prod_prod, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hcoef t ht) (by positivity))

/-- Nearby oriented `0 → 1` pairs, at the separation corresponding to an
`n`-fold subdivision of a chord. -/
def switches (g : Plane → ℝ) (n : ℕ) : Set (Plane × Plane) :=
  (level g 0 ×ˢ level g 1) ∩ {p | dist p.1 p.2 ≤ 2 / (n : ℝ)}

theorem measurable_level {g : Plane → ℝ} (hg : Measurable g) (v : ℝ) : MeasurableSet (level g v) :=
  (measurableSet_eq_fun hg measurable_const).inter measurableSet_closedBall

theorem measurable_middle {g : Plane → ℝ} (hg : Measurable g) : MeasurableSet (middle g) :=
  ((measurableSet_lt measurable_const hg).inter (measurableSet_lt hg measurable_const)).inter
    measurableSet_closedBall

theorem measurable_switches {g : Plane → ℝ} (hg : Measurable g) (n : ℕ) : MeasurableSet (switches g n) :=
  ((measurable_level hg 0).prod (measurable_level hg 1)).inter
    (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)

theorem switches_sub (g : Plane → ℝ) (n : ℕ) : switches g n ⊆ pairs := fun _ h ↦ ⟨h.1.1.2, h.1.2.2⟩

private noncomputable def theta (n j : ℕ) : ℝ := (j : ℝ) / n

private theorem theta_mem {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) : theta n j ∈ Icc 0 1 :=
  ⟨by unfold theta; positivity, (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hj)⟩

private theorem theta_gap {n : ℕ} (_hn : 0 < n) (j : ℕ) : theta n (j+1) - theta n j = (n : ℝ)⁻¹ := by
  unfold theta
  push_cast
  ring

private theorem chord_close {n j : ℕ} (hn : 0 < n) {p : Plane × Plane} (hp : p ∈ pairs) :
    dist (chord (theta n j) p) (chord (theta n (j+1)) p) ≤ 2 / (n : ℝ) := by
  have hd := dist_triangle p.2 (0 : Plane) p.1
  have hp₁ := mem_closedBall.mp hp.1
  have hp₂ := mem_closedBall.mp hp.2
  rw [dist_comm (0 : Plane)] at hd
  rw [dist_comm, chord, chord, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, theta_gap hn,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Deterministic dichotomy underlying the count. A sampled chord starting
at 0 and ending at 1 either visits `(0,1)` or has an oriented binary switch. -/
private theorem grid_event {a : ℕ → ℝ} {n : ℕ} (h0 : a 0 = 0) (h1 : a n = 1)
    (hb : ∀ j ≤ n, a j ∈ Icc 0 1) :
    (∃ j < n, 0 < a (j+1) ∧ a (j+1) < 1) ∨ (∃ j < n, a j = 0 ∧ a (j+1) = 1) := by
  by_contra! h
  have hall : ∀ j ≤ n, a j = 0 := by
    intro j hj
    induction j with
    | zero => exact h0
    | succ j ih =>
      have hj' : j < n := hj
      have hz := ih hj'.le
      have hne := h.2 j hj' hz
      have hbd := hb (j+1) hj
      by_contra hne'
      exact (not_lt_of_ge (h.1 j hj' (lt_of_le_of_ne hbd.1 (Ne.symm hne'))))
        (lt_of_le_of_ne hbd.2 hne)
  linarith [hall n le_rfl]

/-- Single-level counting inequality. On the LHS is the area of independent
endpoint pairs `0 × 1`. The terms on the RHS charge transition points and
oriented switches respectively. -/
theorem level_count {g : Plane → ℝ} (hg : Measurable g) (hb : ∀ z ∈ unitD, g z ∈ Icc 0 1)
    {n : ℕ} (hn : 0 < n) :
    volume.real (level g 0) * volume.real (level g 1) ≤
      (n : ℝ) * (4 * (volume.real unitD * volume.real (middle g))) +
      (n : ℝ)^3 * vol₂.real (switches g n) := by
  classical
  let T (j : ℕ) := pairs ∩ chord (theta n (j+1)) ⁻¹' middle g
  let S (j : ℕ) := pairs ∩ (fun p ↦ (chord (theta n j) p, chord (theta n (j+1)) p)) ⁻¹' switches g n
  let N := Finset.range n
  have hd (j) (hj : j ≤ n) {p : Plane × Plane} (hp : p ∈ pairs) := chord_mem (theta_mem hn hj) hp
  have hcover : level g 0 ×ˢ level g 1 ⊆ (⋃ j ∈ N, T j) ∪ (⋃ j ∈ N, S j) := by
    intro p hp
    have hpD : p ∈ pairs := ⟨hp.1.2, hp.2.2⟩
    obtain h | h := grid_event (a := fun j ↦ g (chord (theta n j) p))
      (by simpa [theta] using hp.1.1) (by simpa [theta, hn.ne'] using hp.2.1)
      (fun j hj ↦ hb _ (hd j hj hpD))
    · obtain ⟨j,hj,hm⟩ := h
      exact Or.inl (mem_biUnion (Finset.mem_range.mpr hj : j ∈ (N : Set ℕ))
        (show p ∈ T j from ⟨hpD, hm, hd _ hj hpD⟩))
    · obtain ⟨j,hj,h0,h1⟩ := h
      exact Or.inr (mem_biUnion (Finset.mem_range.mpr hj : j ∈ (N : Set ℕ))
        (show p ∈ S j from ⟨hpD, ⟨⟨h0,hd _ hj.le hpD⟩, h1,hd _ hj hpD⟩,chord_close hn hpD⟩))
  have hunion (f : ℕ → Set (Plane × Plane)) (hf : ∀ j, f j ⊆ pairs) : (⋃ j ∈ N, f j) ⊆ pairs :=
    iUnion₂_subset fun j _ ↦ hf j
  have hfin := measure_ne_top_of_subset (union_subset (hunion T fun _ ↦ inter_subset_left)
    (hunion S fun _ ↦ inter_subset_left)) finite_pairs
  have hle := (measureReal_mono hcover hfin).trans (measureReal_union_le _ _)
  rw [measureReal_prod_prod] at hle
  have htot (f : ℕ → Set (Plane × Plane)) (k : ℝ) (hf : ∀ j ∈ N, vol₂.real (f j) ≤ k) :
      vol₂.real (⋃ j ∈ N, f j) ≤ n * k := by
    refine (measureReal_biUnion_finset_le N f).trans ?_
    simpa [N, nsmul_eq_mul] using N.sum_le_card_nsmul _ _ hf
  have hT := htot T _ fun j _ ↦ chord_marginal inter_subset_right (measurable_middle hg)
  have hS := htot S ((n : ℝ)^2 * vol₂.real (switches g n)) (by
    intro j _
    have hgap := theta_gap hn j
    have hst : theta n (j+1) ≠ theta n j := by
      intro he; rw [he, sub_self] at hgap; exact (ne_of_lt (by positivity : 0 < (n : ℝ)⁻¹)) hgap
    have h := chord_bound hst (measurable_switches hg n)
      (measure_ne_top_of_subset (switches_sub g n) finite_pairs)
      (D := S j) (fun _ hp ↦ hp.2)
    simpa [hgap, inv_pow] using h)
  linarith only [hle, hT, hS]

end HN.Transition
