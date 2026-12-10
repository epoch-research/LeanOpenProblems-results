import Submission.Core
import Submission.R4Support
import Submission.Transfer

/-! Realization of a pattern by strictly supported points with four equal-distance
successors. -/

noncomputable section
open Finset EuclideanGeometry

namespace E97
namespace R4

variable {ι σ : Type} [DecidableEq ι] (D : Pattern ι σ) {P : Params ι} (M : Motion P)

/-- In layer A the changed coordinate goes from absent to full. -/
private lemma from_a {s t : σ} {i : ι} (n : ℕ) (hi : i ∉ D.U s)
    (hU : D.U t = insert i (D.U s)) (hF : D.F t = insert i (D.F s)) :
    point D M t n = point D M s n * M.F i n := by
  have hf : i ∉ D.F s := fun h => hi (D.subset s h)
  simp only [point, hU, hF, insert_sdiff_insert, sdiff_insert_of_notMem hi, prod_insert hf]
  ring

/-- In layer B the changed coordinate goes from full to half. -/
private lemma from_b {s t : σ} {i : ι} (n : ℕ) (hi : i ∈ D.F s)
    (hU : D.U t = D.U s) (hF : D.F t = (D.F s).erase i) :
    point D M t n = point D M s n * (M.H i n / M.F i n) := by
  have hh : D.U s \ (D.F s).erase i = insert i (D.U s \ D.F s) := by
    ext j
    by_cases hj : j = i
    · subst j; simp [D.subset s hi]
    · simp [hj]
  simp only [point, hU, hF, hh, prod_insert (notMem_sdiff_of_mem_right hi)]
  rw [← mul_prod_erase (D.F s) (fun j => M.F j n) hi]
  field_simp [M.fnz i n]

/-- In layer C the changed coordinate goes from half to absent. -/
private lemma from_c {s t : σ} {i : ι} (n : ℕ) (hi : i ∈ D.U s \ D.F s)
    (hU : D.U t = (D.U s).erase i) (hF : D.F t = D.F s) :
    point D M t n = point D M s n * (M.H i n)⁻¹ := by
  have hh : (D.U s).erase i \ D.F s = (D.U s \ D.F s).erase i := by
    ext j
    simp only [mem_sdiff, mem_erase]
    tauto
  simp only [point, hU, hF, hh]
  rw [← mul_prod_erase (D.U s \ D.F s) (fun j => M.H j n) hi]
  field_simp [M.hnz i n]

private def rho : Layer → ℕ → ℝ
  | .a => M.rhoA
  | .b => M.rhoB
  | .c => M.rhoC

private lemma scaled_dist {x y z : ℂ} (h : y = x*z) : ‖y-x‖ = ‖x‖*‖z-1‖ := by
  rw [← norm_mul, mul_sub, mul_one, h]

private lemma shells (s : σ) (n : ℕ) : ∃ v : Fin 4 ↪ σ, ∀ t, v t ≠ s ∧
    ‖point D M (v t) n - point D M s n‖ = ‖point D M s n‖ * rho M (D.layer s) n := by
  obtain ⟨v, hv⟩ := D.successors s
  refine ⟨v, fun t => ?_⟩
  obtain ⟨i, hi⟩ := hv t
  cases hl : D.layer s with
  | a =>
    rw [hl] at hi
    obtain ⟨ht, hi, hu, hf⟩ := hi
    refine ⟨fun h => by simp [h, hl] at ht, ?_⟩
    rw [scaled_dist (from_a D M n hi hu hf), M.shellA]; rfl
  | b =>
    rw [hl] at hi
    obtain ⟨ht, hi, hu, hf⟩ := hi
    refine ⟨fun h => by simp [h, hl] at ht, ?_⟩
    rw [scaled_dist (from_b D M n hi hu hf), M.shellB]; rfl
  | c =>
    rw [hl] at hi
    obtain ⟨ht, hi, hu, hf⟩ := hi
    refine ⟨fun h => by simp [h, hl] at ht, ?_⟩
    rw [scaled_dist (from_c D M n hi hu hf), M.shellC]; rfl

end R4

/-- A finite moving pattern admitting the specified slopes realizes a convex-independent
Euclidean configuration in which every point has four other points at one positive radius. -/
theorem realize {ι σ : Type} [DecidableEq ι] [Finite ι] [Finite σ] [Nonempty σ]
    (D : Pattern ι σ) (P : Params ι) (m : σ → ℝ) (hs : GoodSlope D P m) (M : Motion P)
    (J : JetRules) : ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
      ∀ p ∈ A, ∃ r : ℝ, 0 < r ∧ (A.filter fun q ↦ dist p q = r).card ≥ 4 := by
  classical
  obtain ⟨n, hn⟩ := R4.supported_time D M m hs J
  apply transfer (fun s => R4.point D M s n) (fun s => ⟨R4.direction D M m s n, hn s⟩)
  intro s
  obtain ⟨v, hv⟩ := R4.shells D M s n
  refine ⟨_, v, ?_, fun t => (hv t).2⟩
  rw [← (hv 0).2]
  apply norm_pos_iff.mpr
  intro hz
  have hstrict := hn s (v 0) (hv 0).1
  simp [hz, normal] at hstrict

end E97
