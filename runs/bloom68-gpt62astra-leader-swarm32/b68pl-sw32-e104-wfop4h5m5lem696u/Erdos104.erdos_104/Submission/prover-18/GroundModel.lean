import Submission.StaticFrontInput
import Submission.CubePlane

/-! A ground-field midpoint and a single coefficient table on the selected marks
of a split row give a cube model on exactly those marks. The role order in the
cube is static, B, C (roles 2, 0, 1 of the original row). -/

noncomputable section
namespace Erdos104.StaticFront
open SplitGerms Filter
open scoped Matrix

local notation "ι" => diag (T := kC) H
local notation "σ" => LPlane.sigma

/-- The chosen ground value of the static slot of the original mark. -/
def Row.abase (R : Row) (e : R.E) : kC := (R.split.fixed (R.a e)).choose

/-- Original (untranslated) site coordinates in cube order. -/
def Row.siteR (R : Row) : Fin 3 → R.E → LC :=
  ![fun e ↦ R.split.z ⟨2, R.a e⟩, fun e ↦ R.split.z ⟨0, R.b e⟩,
    fun e ↦ R.split.z ⟨1, R.c e⟩]

theorem Row.siteR_zero (R : Row) (e : R.E) : R.siteR 0 e = ι (R.abase e) :=
  (R.split.fixed (R.a e)).choose_spec.1

local notation "unitAt" => fun (u o : LC) ↦ (u - o) * (σ u - σ o) = 1
local notation "onTable" => fun {n : ℕ} (T : Fin n → Fin n → kC) (u : LC) ↦
  (∑ i, ∑ j, ι (T i j) * u ^ (j : ℕ) * (σ u) ^ (i : ℕ)) = 0

/-- A common ground translation and table on all three sites, together with the
four norm identities and properness of the three translated squares. -/
structure GroundModel (R : Row) (W : Finset R.E) (m : ℕ) where
  h : kC
  T : Fin m → Fin m → kC
  hT : ∃ i j, T i j ≠ 0
  proper : ∀ e ∈ W, Function.Injective (fun r ↦ (R.siteR r e - ι h) ^ 2)
  unit : ∀ e ∈ W, ∀ r, unitAt (R.siteR r e - ι h) (R.split.Z e - ι h)
  fourth : ∀ e ∈ W, let u := fun r ↦ R.siteR r e - ι h
    unitAt (u 0 + u 1 + u 2) (R.split.Z e - ι h)
  equations : ∀ e ∈ W, ∀ r, onTable T (R.siteR r e - ι h)

namespace GroundModel
variable {R : Row} {W : Finset R.E} {m : ℕ}

/-- Restriction to the genuine marks in `W`, without reindexing or resampling. -/
def model (G : GroundModel R W m) : CubeTests.Model H H ↥W m :=
  CubeTests.Model.ofRecords H H (fun e ↦ R.abase e - G.h)
    (fun e ↦ R.siteR 1 e - ι G.h) (fun e ↦ R.siteR 2 e - ι G.h)
    (fun e ↦ R.split.Z e - ι G.h) (fun _ ↦ G.T)

theorem model_sites (G : GroundModel R W m) (r : Fin 3) (e : W) :
    (G.model.v H H).z r e = R.siteR r e - ι G.h := by
  fin_cases r
  · change ι (R.abase e - G.h) = R.siteR 0 e - ι G.h
    rw [map_sub, R.siteR_zero]
  · rfl
  · rfl

theorem model_center (G : GroundModel R W m) (e : W) :
    (G.model.v H H).center e = R.split.Z e - ι G.h := rfl

theorem model_coeff (G : GroundModel R W m) (r : Fin 3) (i j : Fin m) :
    (G.model.v H H).d r i j = ι (G.T i j) := rfl

theorem admissible (G : GroundModel R W m) :
    CubeTests.Admissible (CubeTests.bar H H) (G.model.v H H) := by
  have bar_eq : CubeTests.bar H H = ⇑σ := rfl
  constructor
  · intro e r
    simpa only [G.model_sites, G.model_center, bar_eq] using G.unit e e.property r
  · intro e
    simpa only [G.model_sites, G.model_center, bar_eq, map_add] using G.fourth e e.property
  · intro e
    simpa only [G.model_sites] using G.proper e e.property
  · intro r
    obtain ⟨i, j, hij⟩ := G.hT
    exact ⟨i, j, fun hz ↦ hij ((ι).injective (hz.trans (ι).map_zero.symm))⟩
  · intro r e
    simpa only [QuarticCarrier.evalTable, G.model_coeff, G.model_sites, bar_eq, Finset.sum_mul]
      using G.equations e e.property r

/-- The B coordinate remains transcendental after subtracting the ground
midpoint and squaring, hence its square cannot be any diagonal germ. -/
theorem moves (G : GroundModel R W m) (e : W) (v : kC) :
    (G.model.v H H).z 1 e ^ 2 ≠ Germ.const v := by
  rw [G.model_sites]
  have hB : Transcendental kC (R.siteR 1 e) :=
    (R.split.moving 0 (by decide) (R.b e)).1
  have alg (t : kC) : IsAlgebraic kC (ι t) := isAlgebraic_algebraMap t
  have shifted : Transcendental kC (R.siteR 1 e - ι G.h) := fun ha ↦
    hB (by simpa only [sub_add_cancel] using ha.add (alg G.h))
  intro hv
  apply shifted.pow (by decide : 0 < 2)
  rw [hv]
  exact alg v

-- The branch supplies the diagonal static value, rather than `siteR 0`,
-- and writes the conjugate of the difference rather than a difference of conjugates.
local notation "rawSites" => fun (S : Row) ↦
  (![ι ∘ Row.abase S, Row.siteR S 1, Row.siteR S 2] : Fin 3 → Row.E S → LC)
local notation "unitDiff" => fun (u o : LC) ↦ (u - o) * σ (u - o) = 1

/-- Direct adapter for the unfolded `Ground` and `Lifted` witnesses, using
`s/2` literally. At degree budget `D`, take `m = 6*D+4`. -/
theorem of_witness (s : LC)
    (ground : ∃ h : kC, ι h = s / 2 ∧ ∃ T : Fin m → Fin m → kC,
      (∃ i j, T i j ≠ 0) ∧ ∀ e ∈ W,
        onTable T (ι (R.abase e) - s / 2) ∧ onTable T (R.siteR 1 e - s / 2) ∧
          onTable T (R.siteR 2 e - s / 2))
    (lifted : ∀ e ∈ W, let u := fun r ↦ rawSites R r e - s / 2
      let o := R.split.Z e - s / 2
      Function.Injective (fun r ↦ u r ^ 2) ∧ (∀ r, unitDiff (u r) o) ∧
        unitDiff (u 0 + u 1 + u 2) o) : Nonempty (GroundModel R W m) := by
  obtain ⟨h, hh, T, hT, eqs⟩ := ground
  have hsites : rawSites R = R.siteR := by
    funext r e
    fin_cases r
    · exact (R.siteR_zero e).symm
    · rfl
    · rfl
  rw [hsites] at lifted
  refine ⟨⟨h, T, hT, ?_, ?_, ?_, ?_⟩⟩
  · intro e he
    simpa only [hh] using (lifted e he).1
  · intro e he r
    simpa only [hh, map_sub] using (lifted e he).2.1 r
  · intro e he
    simpa only [hh, map_sub] using (lifted e he).2.2
  · intro e he r
    rw [hh]
    fin_cases r
    · change onTable T (R.siteR 0 e - s / 2)
      rw [R.siteR_zero]
      exact (eqs e he).1
    · exact (eqs e he).2.1
    · exact (eqs e he).2.2

end GroundModel
end Erdos104.StaticFront
end
