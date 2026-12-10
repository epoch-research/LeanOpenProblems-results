import Submission.E101.Field.PeriodsGraph

/-! # The homogeneous handoff, in the actual lab

At a true row `hᵢ = y − vᵢ t`. Thus `Hᵢ = bᵢⱼ;ₖ Hⱼ + bᵢₖ;ⱼ Hₖ` with the
*signed* gain of the critical theorem. Multiplication by the **source**
unit gives both public coefficients. No assumption about an unmarked
triple, or a common field of definition of the physical slopes/intercepts.
-/
namespace E101.Periods
open Gauge Critical Matrix Module Submodule
noncomputable section
variable {W S : Type*} {K : Subfield ℝ} {D : Drawing W S}

abbrev Col := Fin 3 → ℝ

def labCol (v h : W → ℝ) (i : W) : Col := ![1,v i,h i]
def column (v h u : W → ℝ) (i : W) : Col := u i • labCol v h i

/-- A single normalization for a drawing. Further restrictions may use
these very same units, without choosing paths in the new, smaller graph. -/
structure Scale (K : Subfield ℝ) (D : Drawing W S) where
  u : W → ℝ
  pos : ∀ i, 0 < u i
  normalized : Normalized K (drawingEdges D) D.v u

namespace Scale

def rooted (D : Drawing W S) (r : W ↪ ℕ) (hc : ClosedIn K (drawingEdges D) D.v) : Scale K D :=
  ⟨unit r _ D.v, unit_pos r (rowEdges_regular D.transverse),normalized_unit r (rowEdges_symm _) hc⟩

/-- Direct client of the critical output predicate, including after a cut. -/
def ofCritical (D : Drawing W S) (r : W ↪ ℕ)
    (hc : ∀ {n} (c : ComparisonCycle W n), D.CycleOn c → IsAlgebraic ℚ (c.period D.v)) : Scale k₀ D :=
  rooted D r ((closedIn_iff D).2 hc)

variable (N : Scale K D)
abbrev C (i : W) := column D.v D.h N.u i

theorem C_ne (i : W) : N.C i ≠ 0 := fun h => (N.pos i).ne' (by simpa [C,column,labCol] using congrFun h 0)

/-- The normalized signed comparison as an actual unit of the public field. -/
def coeffUnit {i j k : W} (e : drawingEdges D i j k) : Kˣ :=
  Units.mk0 ⟨coeff D.v N.u i j k,N.normalized e⟩ fun h =>
    coeff_ne (rowEdges_regular D.transverse) (fun l => (N.pos l).ne') e (congrArg Subtype.val h)

@[simp] theorem val_coeffUnit {i j k : W} (e : drawingEdges D i j k) :
    ((N.coeffUnit e : K) : ℝ) = coeff D.v N.u i j k := rfl

theorem rowEdge (p : S) {a b d : Fin 4} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    drawingEdges D (D.wire p a) (D.wire p b) (D.wire p d) := ⟨p,a,b,d,hab,had,hbd,rfl,rfl,rfl⟩

/-- The unscaled equality includes *all three* coordinates, in particular the
moving lab intercept. This checks the sign of the second coefficient too. -/
theorem lab_row (D : Drawing W S) (p : S) (a b d : Fin 4) (hbd : b ≠ d) :
    labCol D.v D.h (D.wire p a) = gain D.v (D.wire p a) (D.wire p b) (D.wire p d) • labCol D.v D.h (D.wire p b) +
      gain D.v (D.wire p a) (D.wire p d) (D.wire p b) • labCol D.v D.h (D.wire p d) := by
  have hd := sub_ne_zero.mpr ((D.transverse p).ne hbd)
  have hb := sub_ne_zero.mpr ((D.transverse p).ne hbd.symm)
  have H (j) : D.h (D.wire p j) = (D.pos p).2 - D.v (D.wire p j) * (D.pos p).1 := by linarith only [D.inc p j]
  funext t; fin_cases t <;> simp [labCol,gain,H] <;> field_simp [hd,hb] <;> ring

/-- Any ordered base pair on the pencil. The *same* wire units work in all rows. -/
theorem row (p : S) (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    N.C (D.wire p a) = (N.coeffUnit (rowEdge p hab had hbd) : K) • N.C (D.wire p b) +
      (N.coeffUnit (rowEdge p had hab hbd.symm) : K) • N.C (D.wire p d) := by
  simp only [C,column,Subfield.smul_def,val_coeffUnit,smul_smul,coeff,div_mul_cancel₀ _ (N.pos _).ne']
  rw [lab_row D p a b d hbd,smul_add,smul_smul,smul_smul,mul_comm (N.u _) (gain ..),mul_comm (N.u _) (gain ..)]

/-- Distinct speeds give independent lab vectors even over `ℝ`. -/
theorem pair_real {i j : W} (hij : D.v i ≠ D.v j) : LinearIndependent ℝ ![N.C i,N.C j] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  have h0 : a * N.u i + b * N.u j = 0 := by simpa [C,column,labCol] using congrFun he 0
  have h1 : a * (N.u i * D.v i) + b * (N.u j * D.v j) = 0 := congrFun he 1
  have hh : a * N.u i * (D.v i - D.v j) = 0 := by linear_combination h1 - D.v j * h0
  obtain rfl : a = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hij))).resolve_right (N.pos i).ne'
  exact ⟨rfl,(mul_eq_zero.mp (by simpa using h0 : b*N.u j = 0)).resolve_right (N.pos j).ne'⟩

theorem pencil_rank (p : S) : finrank K (span K (Set.range fun a => N.C (D.wire p a))) = 2 := by
  let x (a : Fin 4) := N.C (D.wire p a)
  let y : Fin 2 → Col := ![x 0,x 1]
  have li : LinearIndependent K y := (N.pair_real ((D.transverse p).ne (by decide : (0 : Fin 4) ≠ 1))).restrict_scalars' K
  have h (a : Fin 4) : x a ∈ span K (Set.range y) := by
    have h0 : x 0 ∈ span K (Set.range y) := subset_span ⟨0,rfl⟩
    have h1 : x 1 ∈ span K (Set.range y) := subset_span ⟨1,rfl⟩
    by_cases e : a = 0; · exact e ▸ h0
    by_cases f : a = 1; · exact f ▸ h1
    rw [show x a = _ from N.row p a 0 1 e f (by decide)]
    exact add_mem (smul_mem _ _ h0) (smul_mem _ _ h1)
  have eqn : span K (Set.range x) = span K (Set.range y) := le_antisymm
    (span_le.mpr (Set.range_subset_iff.mpr h)) (span_mono (Set.range_subset_iff.mpr fun j => by fin_cases j <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩))
  change finrank K (span K (Set.range x)) = 2
  rw [eqn,finrank_span_eq_card li,Fintype.card_fin]

/-- Two tests at each fourfold, with common base roles 0 and 1. -/
def output (o : Fin 2) : Fin 4 := ![2,3] o

theorem output_ne_zero (o : Fin 2) : output o ≠ 0 := by fin_cases o <;> decide
theorem output_ne_one (o : Fin 2) : output o ≠ 1 := by fin_cases o <;> decide

def left (p : S) (o : Fin 2) : Kˣ := N.coeffUnit (rowEdge p (output_ne_zero o) (output_ne_one o) (by decide))
def right (p : S) (o : Fin 2) : Kˣ := N.coeffUnit (rowEdge p (output_ne_one o) (output_ne_zero o) (by decide))

theorem laws (p : S) (o : Fin 2) : N.C (D.wire p (output o)) =
    (N.left p o : K) • N.C (D.wire p 0) + (N.right p o : K) • N.C (D.wire p 1) :=
  N.row p _ _ _ (output_ne_zero o) (output_ne_one o) (by decide)

end Scale

/-- Basis chart on the actual name span (also valid before the finite-rank pass). -/
abbrev NameSpan (K : Subfield ℝ) (X : W → Col) := span K (Set.range X)

def upstairs (K : Subfield ℝ) (X : W → Col) (i : W) : NameSpan K X := ⟨X i,subset_span ⟨i,rfl⟩⟩

variable {I : Type*} {X : W → Col}

def camera (B : Basis I K (NameSpan K X)) : (I →₀ ℝ) →ₗ[ℝ] Col :=
  Finsupp.linearCombination ℝ fun b => (B b).val

theorem camera_read (B : Basis I K (NameSpan K X)) (i : W) :
    camera B ((B.repr (upstairs K X i)).mapRange (↑) rfl) = X i := by
  have h := congrArg (NameSpan K X).subtype (B.linearCombination_repr (upstairs K X i))
  simp only [Finsupp.linearCombination_apply,map_finsuppSum,map_smul] at h
  unfold camera
  rw [Finsupp.linearCombination_apply,Finsupp.sum_mapRange_index (fun b => zero_smul ℝ (B b).val)]
  exact h

/-- Both laws in `K`-coordinates and a *single real-linear map* to all lab
columns, not one camera per fourfold (nor necessarily faithful over `ℝ`). -/
theorem Scale.chart (N : Scale K D) (B : Basis I K (NameSpan K N.C)) :
    ∃ (q : W → I →₀ K) (A : (I →₀ ℝ) →ₗ[ℝ] Col), (∀ i, A ((q i).mapRange (↑) rfl) = N.C i) ∧
      ∀ p o, q (D.wire p (Scale.output o)) = (N.left p o : K) • q (D.wire p 0) + (N.right p o : K) • q (D.wire p 1) := by
  refine ⟨fun i => B.repr (upstairs K N.C i),camera B,camera_read B,fun p o => ?_⟩
  rw [← map_smul,← map_smul,← map_add]; exact congrArg B.repr (Subtype.ext (N.laws p o))

namespace CodeGraph
open Process Stationary
local instance : BorelSpace Code := by
  let : BorelSpace (Cell → Tile) := inferInstance
  exact Prod.borelSpace
variable {z : Base} {gap : ℝ}

/-- The version on a fixed ambient set of indices, with no edges on padding. -/
def drawing (V : Valid gap z.1) (hg : 0 < gap) : Drawing Flag (Site z) where
  wire p := ((CodeLab.drawing V hg).wire ⟨p.val,p.property.1⟩).trans (Function.Embedding.subtype _)
  v := z.1.vel
  h := z.1.off
  pos p := z.1.pos p
  inc p := (CodeLab.drawing V hg).inc ⟨p.val,p.property.1⟩
  transverse p := (CodeLab.drawing V hg).transverse ⟨p.val,p.property.1⟩

def scale (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges z) z.1.vel) : Scale K (drawing V hg) :=
  Scale.rooted _ flagRank.toEmbedding hc

abbrev C (z : Base) := column z.1.vel z.1.off (u z)

theorem measurable_C (i : Flag) : Measurable fun z => C z i := by
  apply measurable_pi_lambda; intro a
  fin_cases a
  · exact (measurable_u i).mul measurable_const
  · exact (measurable_u i).mul ((Code.continuous_vel i).measurable.comp measurable_fst)
  · exact (measurable_u i).mul ((Code.continuous_off i).measurable.comp measurable_fst)

end CodeGraph
end
end E101.Periods
