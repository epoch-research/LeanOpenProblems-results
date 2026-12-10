import Submission.Proof.MateGateMask

/-! Remove the three rational radicand inputs by ordinary homogenization.
The result really is a finite menu of polynomial quotients over ℚ in just
`Fin 6 × Bool`: no center, radical, test coefficient, or other fitted scalar
occurs among the chart variables. -/
namespace MateGate
noncomputable section
open Finset MvPolynomial SeedAmplify Solve Mask Rad
open scoped Classical
abbrev Poly := MvPolynomial Input ℚ

def sqChord (i : Fin 3) : Poly := sqdist (fun b => X (first i,b)) (fun b => X (second i,b))
def common : Poly := ∏ i, sqChord i
/-- Numerators of the 12 coordinates and three radicands over ONE denominator. -/
def lifted : Vars → Poly := Sum.elim (fun j => common*X j) (fun i => (4-sqChord i)*∏ j ∈ univ.erase i,sqChord j)

def clear (n : ℕ) (F : P) : Poly := ∑ e ∈ F.support, C (F.coeff e) * (∏ j, lifted j^e j) * common^(n-∑ j,e j)
abbrev atPins (v : Fin 6 → ℂ) := Expr.readPoly (fun j : Input => xy (v j.1) j.2)

theorem chord_eval (v : Fin 6 → ℂ) (i : Fin 3) : atPins v (sqChord i) = sqdist (xy (v (first i))) (xy (v (second i))) := by
  simp [atPins,Expr.readPoly,sqChord,sqdist]

variable {v : Fin 6 → ℂ} (hn : ∀ i, v (first i) ≠ v (second i))
include hn in
theorem common_nz : atPins v common ≠ 0 := by
  rw [common,map_prod]; exact prod_ne_zero_iff.mpr fun i _ => by rw [chord_eval,sqdist_eq]; exact pow_ne_zero _ (dist_ne_zero.mpr (hn i))

include hn in
theorem lifted_eval (j : Vars) : atPins v (lifted j) = atPins v common * args v j := by
  cases j with
  | inl j => simp [lifted,args,atPins,Expr.readPoly]
  | inr i =>
    have h := prod_erase_mul univ sqChord (mem_univ i)
    have hz : atPins v (sqChord i) ≠ 0 := by rw [chord_eval,sqdist_eq]; exact pow_ne_zero _ (dist_ne_zero.mpr (hn i))
    change atPins v ((4-sqChord i)*_) = atPins v (∏ j,sqChord j)*radicand _ _
    rw [← h,map_mul,map_mul,map_sub,map_ofNat,radicand,← chord_eval]; field_simp

include hn in
theorem clear_eval (F : P) {n : ℕ} (h : F.totalDegree ≤ n) :
    atPins v (clear n F)=ev v F * atPins v common^n := by
  change _ = eval₂ (Rat.castHom ℝ) (args v) F * _
  rw [eval₂_eq',sum_mul,clear,map_sum]; apply sum_congr rfl
  intro e he
  have hd := (le_totalDegree he).trans h; rw [Finsupp.sum_fintype _ _ (by simp)] at hd
  simp only [map_mul,map_prod,map_pow,lifted_eval hn,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  have ec : atPins v (C (F.coeff e)) = (Rat.castHom ℝ) (F.coeff e) := by simp [atPins,Expr.readPoly]
  have ex := congrArg (atPins v common ^ ·) (Nat.add_sub_of_le hd)
  rw [pow_add] at ex; rw [ec,← ex]; ring

def chartDegree (A : Finset Sign) (b : Bool) := max (raw A b).1.totalDegree (raw A b).2.totalDegree

def chart (A : Finset Sign) : PChart := fun b => (clear (chartDegree A b) (raw A b).1, clear (chartDegree A b) (raw A b).2)
def charts : Finset PChart := univ.image chart

theorem charts_card : charts.card ≤ 256 := card_image_le.trans (by simp [Fintype.card_finset,Sign])

/-- On the entire singleton proper-completion locus (not just at labels of a
particular table), one of this fixed menu's quotients has nonzero denominator
and returns both Cartesian coordinates. -/
theorem singleton_chart {p : ℂ} (unique : ∀ q, Completes v q ↔ q=p) : ∃ g ∈ charts, g.Applies v p := by
  obtain ⟨c,H⟩ := frame_iff.mp ((unique p).mpr rfl)
  obtain ⟨A,ha⟩ := raw_applies unique
  refine ⟨chart A,mem_image_of_mem _ (mem_univ _),fun b => ?_⟩
  have nz := pow_ne_zero (chartDegree A b) (common_nz H.pairs)
  change atPins v (clear _ _) ≠ 0 ∧ atPins v (clear _ _) = _ * atPins v (clear _ _)
  rw [clear_eval H.pairs _ (n := chartDegree A b) (le_max_right ..),clear_eval H.pairs _ (n := chartDegree A b) (le_max_left ..)]
  exact ⟨mul_ne_zero (ha b).1 nz,by rw [(ha b).2,mul_assoc]⟩

theorem charts_for : ChartsFor charts := fun _ _ _ _ _ _ _ _ _ id => singleton_chart id.2.2
end
end MateGate
