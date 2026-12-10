import Submission.StaticDrawing104
import Submission.BasedRows104

/-!
# From a cofull true-label seed to based rows

The input windows, site names, partner labels, and pointwise row lower bound are
supplied by the caller. The seed is the *same* field on which `StaticDrawing104`
proves its little-o estimate. No persistence or choice of named stars is made here.
-/

noncomputable section

namespace Erdos104.ShellSeed

variable {K V : Type*} [Field K] [LinearOrder K]

/-- The shell field on labels equals the coordinate field on their image as points. -/
theorem seedField_eq_centerRestrict (p : V → RealLens.Pt K) (s : Finset V) :
    seedField p s = CenterRestrict.seedField (s.image p) := by
  unfold seedField CenterRestrict.seedField CenterRestrict.seedCoords
  simp only [Finset.coe_union, Finset.coe_image, Set.image_image]

/-- Finite generation over the rationals, on the literal field returned by the shell. -/
instance seedField_essFiniteType [CharZero K] (p : V → RealLens.Pt K) (s : Finset V) :
    Algebra.EssFiniteType ℚ (seedField p s) := by
  rw [seedField_eq_centerRestrict]
  exact CenterRestrict.seedField_essFiniteType _

/-- Absolute finite generation of that same field. -/
instance seedField_fg [CharZero K] (p : V → RealLens.Pt K) (s : Finset V) :
    Field.FG (seedField p s) := by
  rw [seedField_eq_centerRestrict]
  exact CenterRestrict.seedField_fg _

end Erdos104.ShellSeed

namespace Erdos104.RadiusGeom.Clocks

open Filter Asymptotics

variable {C V E I K : Type*} {a : ℝ} {G : Clocks C a}

/-- Build `Planar` on *given* rows, using the drawing's pin injectivity and its
center-first `RealLens.Inc` convention. Transcendence excludes equality of the
pin with either partner, so only partner-partner label distinctness is needed.
Center injectivity is only tested on active row sites, but across rows and windows. -/
theorem Drawing.planar_of_row_geometry [Field K] [CharZero K]
    (D : G.Drawing V K) (W : CofullPins.Windows V E I) (A : Set V) (q : E → RealLens.Pt K)
    (hcenter : ∀ v w, v ∈ A → w ∈ A → ∀ r s e f,
      e ∈ W.sites v r → f ∈ W.sites w s → q e = q f → e = f)
    (hbc : ∀ v ∈ A, ∀ r e, e ∈ W.sites v r → W.b v e ≠ W.c v e)
    (hunit : ∀ v ∈ A, ∀ r e, e ∈ W.sites v r →
      RealLens.Inc (q e) (D.p v) ∧ RealLens.Inc (q e) (D.p (W.b v e)) ∧
        RealLens.Inc (q e) (D.p (W.c v e)))
    (hmoves : ∀ v ∈ A, ∀ r e, e ∈ W.sites v r →
      Transcendental ℚ (RealLens.distSq (D.p v) (D.p (W.b v e))) ∧
        Transcendental ℚ (RealLens.distSq (D.p v) (D.p (W.c v e)))) :
    CofullPins.Planar W A D.p q := by
  have ne {x y : RealLens.Pt K} (h : Transcendental ℚ (RealLens.distSq x y)) : x ≠ y := by
    rintro rfl
    apply h
    simpa [RealLens.distSq] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : K))
  refine ⟨D.pinj.injOn, hcenter, ?_, ?_, hmoves⟩
  · intro v hv r e he
    obtain ⟨hb, hc⟩ := hmoves v hv r e he
    exact ⟨ne hb, ne hc, D.pinj.ne (hbc v hv r e he)⟩
  · intro v hv r e he
    obtain ⟨hi, hb, hc⟩ := hunit v hv r e he
    exact ⟨RealLens.inc_comm.mp hi, RealLens.inc_comm.mp hb, RealLens.inc_comm.mp hc⟩

/-- Use the conclusion of either `Drawing.cofull_of_real_static` theorem.
For a `W` built with `window n := D.trueBall hb (ratio b ^ n)`, pass `fun _ => rfl`.
The result keeps the little-o estimate and the diagram on the very same seed.
The eventual lower bound is per fixed true label, not simultaneous in all labels. -/
theorem Drawing.extract_based_rows_of_cofull [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : G.Drawing V K) (hb : G.FiniteBalls) (b : Budget a) (W : CofullPins.Windows V E ℕ)
    (hwindow : ∀ n : ℕ, W.window n = D.trueBall hb (ratio b ^ n))
    (A : Set V) (hA : A.Nonempty) (hactive : ∀ n, (W.window n : Set V) ⊆ A)
    (q : E → RealLens.Pt K) (geom : CofullPins.Planar W A D.p q)
    {B κ : ℝ} (hκ : 0 < κ)
    (growth : ∀ᶠ n : ℕ in atTop, ((D.trueBall hb (ratio b ^ n)).card : ℝ) ≤ B * ratio b ^ n)
    (rows : ∀ v ∈ A, ∀ᶠ n : ℕ in atTop, κ * ratio b ^ n ≤ ((W.sites v n).card : ℝ))
    (cofull : let S (n : ℕ) := D.trueBall hb (ratio b ^ n)
      ∃ n₀ : ℕ, (fun n => ((ShellSeed.off (ShellSeed.seedField D.p (S n₀)) D.p (S n)).card : ℝ))
        =o[atTop] (fun n : ℕ => ratio b ^ n)) :
    let S (n : ℕ) := D.trueBall hb (ratio b ^ n)
    ∃ n₀ : ℕ, let F := ShellSeed.seedField D.p (S n₀)
      ((fun n => ((ShellSeed.off F D.p (S n)).card : ℝ)) =o[atTop] (fun n : ℕ => ratio b ^ n)) ∧
        Nonempty (CofullPins.Diagram F E ℕ atTop) := by
  obtain ⟨n₀, hco⟩ := cofull
  refine ⟨n₀, hco, CofullPins.extract_based_rows W A hA D.p q geom _
    (tendsto_pow_atTop_atTop_of_one_lt (ratio_gt_one b)) hκ hactive (C := B) ?_ rows ?_⟩
  · simpa only [hwindow] using growth
  · simp only [hwindow]
    exact hco

end Erdos104.RadiusGeom.Clocks
