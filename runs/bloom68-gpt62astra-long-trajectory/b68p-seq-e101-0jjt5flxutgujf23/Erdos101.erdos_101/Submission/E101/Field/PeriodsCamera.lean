import Submission.E101.Field.PeriodsColumns

/-! # One camera and its change of lab

Finite chart: an ordinary real matrix with one column per basis vector of
the *upstairs* span over the public field. All comparisons use this same
matrix. A change of rooted chart is projectively one linear isomorphism
only on lists in a single **parent** component.
-/
namespace E101.Periods
open Module Matrix Submodule Gauge Process
noncomputable section
variable {W S I : Type*} {K : Subfield ℝ} {D : Drawing W S} {X : W → Col}

/-- Matrix of the inclusion, extended from public coefficients to reals. -/
def cameraMatrix (B : Basis I K (NameSpan K X)) : Matrix (Fin 3) I ℝ := fun d j => (B j).val d

theorem cameraMatrix_read [Fintype I] (B : Basis I K (NameSpan K X)) (i : W) :
    cameraMatrix B *ᵥ (fun j => (B.repr (upstairs K X i) j : ℝ)) = X i := by
  have h := congrArg (NameSpan K X).subtype (B.sum_repr (upstairs K X i))
  simp only [map_sum,map_smul] at h
  funext d
  calc
    _ = ∑ j, (B.repr (upstairs K X i) j : ℝ) * (B j).val d := Finset.sum_congr rfl fun _ _ => mul_comm ..
    _ = _ := by simpa only [Finset.sum_apply,Pi.smul_apply,Subfield.smul_def,smul_eq_mul,Submodule.subtype_apply,upstairs] using congrFun h d

theorem Scale.finite_chart (N : Scale K D) [FiniteDimensional K (NameSpan K N.C)] :
    let m := finrank K (NameSpan K N.C)
    ∃ (q : W → Fin m → K) (A : Matrix (Fin 3) (Fin m) ℝ),
      (∀ i, A *ᵥ (fun j => (q i j : ℝ)) = N.u i • labCol D.v D.h i) ∧
      ∀ p o, q (D.wire p (Scale.output o)) = (N.left p o : K) • q (D.wire p 0) + (N.right p o : K) • q (D.wire p 1) := by
  let B := finBasis K (NameSpan K N.C)
  refine ⟨fun i j => B.repr (upstairs K N.C i) j,cameraMatrix B,cameraMatrix_read B,fun p o => ?_⟩
  have h := congrArg B.repr (show upstairs K N.C (D.wire p (Scale.output o)) =
      (N.left p o : K) • upstairs K N.C (D.wire p 0) + (N.right p o : K) • upstairs K N.C (D.wire p 1) from
    Subtype.ext (N.laws p o))
  rw [map_add,map_smul,map_smul] at h; exact congrArg DFunLike.coe h

/-- Homogeneous lab translation; the constant `−g_y` multiplies coordinate 0. -/
def shear (t y : ℝ) : Col ≃ₗ[ℝ] Col where
  toFun x := ![x 0,x 1,x 2 + x 1*t - x 0*y]
  invFun x := ![x 0,x 1,x 2 - x 1*t + x 0*y]
  left_inv x := by funext d; fin_cases d <;> simp; ring
  right_inv x := by funext d; fin_cases d <;> simp; ring
  map_add' x z := by funext d; fin_cases d <;> simp; ring
  map_smul' c x := by funext d; fin_cases d <;> simp; ring

theorem span_rescale {A : Type*} [AddCommGroup A] [Module K A] (c : I → Kˣ) (x : I → A) :
    span K (Set.range fun j => (c j : K) • x j) = span K (Set.range x) := by
  apply le_antisymm <;> apply span_le.mpr <;> rintro _ ⟨j,rfl⟩
  · exact smul_mem _ _ (subset_span ⟨j,rfl⟩)
  · have h := smul_mem (span K (Set.range fun j => (c j : K) • x j)) (((c j)⁻¹ : Kˣ) : K) (subset_span ⟨j,rfl⟩)
    change x j ∈ span K _
    simpa only [smul_smul,Units.inv_mul,one_smul] using h

namespace CodeGraph
variable {z : Base} {gap : ℝ}

theorem shear_lab (V : NameLaw z.1) (g : Cell) (i : Flag) :
    shear (g.1 : ℝ) (g.2 : ℝ) (labCol z.1.vel z.1.off (old g z.1 i)) = labCol (Code.shift g z.1).vel (Code.shift g z.1).off i := by
  funext d; fin_cases d <;> simp [shear,labCol,old_off V,← old_vel V]

/-- The bit/name pullback changes both the path units and the lab intercept. -/
theorem shift_column (V : Valid gap z.1) (hg : 0 < gap) (g : Cell) (i : Flag) :
    C (reroot g z) i = factor g z i • shear (g.1 : ℝ) (g.2 : ℝ) (C z (old g z.1 i)) := by
  unfold C column; rw [map_smul,shear_lab (names V),smul_smul, factor,div_mul_cancel₀ _ (unit_pos _ (regular V hg) _).ne']; rfl

/-- Real lab shear times **one** common positive real factor. Restriction of
scalars here is linear over `K`, never semilinear. -/
def transport (V : Valid gap z.1) (hg : 0 < gap) (g : Cell) (a : Flag) : Col ≃ₗ[K] Col :=
  ((shear (g.1 : ℝ) (g.2 : ℝ)).trans (LinearEquiv.smulOfUnit (Units.mk0 _ (factor_pos V hg g a).ne'))).restrictScalars K

theorem transport_column (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges z) z.1.vel)
    (g : Cell) {a i : Flag} (hi : Connected (edges (reroot g z)) a i) :
    ∃ c : Kˣ, C (reroot g z) i = (c : K) • transport (K := K) V hg g a (C z (old g z.1 i)) := by
  let f := factor g z
  have h : f i / f a ≠ 0 := div_ne_zero (factor_pos V hg g i).ne' (factor_pos V hg g a).ne'
  let c : K := ⟨_,factor_ratio V hg hc g hi⟩
  refine ⟨Units.mk0 c (fun he => h (congrArg Subtype.val he)),?_⟩
  change _ = (f i / f a) • (f a • shear _ _ _)
  rw [smul_smul,div_mul_cancel₀ _ (factor_pos V hg g a).ne',shift_column V hg]

/-- This is equality of the full `K`-spans under the *same* map, even for
infinite lists or a later subrecord disconnected by deleting rows. -/
theorem map_nameSpan (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges z) z.1.vel)
    (g : Cell) (a : Flag) (l : I → Flag) (hl : ∀ j, Connected (edges (reroot g z)) a (l j)) :
    (NameSpan K (fun j => C z (old g z.1 (l j)))).map (transport V hg g a).toLinearMap =
      NameSpan K (C (reroot g z) ∘ l) := by
  choose c h using fun j => transport_column V hg hc g (hl j)
  simp only [NameSpan,Submodule.map_span,← Set.range_comp,Function.comp_def,fun j => h j,span_rescale]
  rfl

end CodeGraph
end
end E101.Periods
