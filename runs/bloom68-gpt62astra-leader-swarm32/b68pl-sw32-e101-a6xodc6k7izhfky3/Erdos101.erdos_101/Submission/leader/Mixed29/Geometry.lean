import FormalConjecturesUtil

/-! Splitting proper two-class limits of complex four-point lines.
The near-triple alternative is uniform in the requested separation of the fourth point. -/
noncomputable section
namespace Erdos101.Mixed29
open Filter Finset Function
open scoped Topology

abbrev Perm4 := Equiv.Perm (Fin 4)
abbrev Pt := ℂ × ℂ

/-- Near-coincidence of an ordered pair compared to both remaining sites. -/
def Tight (t : ℝ) (x : Fin 4 → ℂ) : Prop :=
  dist (x 0) (x 1) ≤ t * dist (x 0) (x 2) ∧ dist (x 0) (x 1) ≤ t * dist (x 0) (x 3)

/-- Perimeter, used in place of a `max` as the three-point diameter surrogate. -/
def D3 (x : Fin 4 → ℂ) : ℝ := dist (x 0) (x 1) + dist (x 0) (x 2) + dist (x 1) (x 2)

lemma dist_le_D3 (x : Fin 4 → ℂ) (i j : Fin 3) : dist (x i.castSucc) (x j.castSucc) ≤ D3 x := by
  have h : 0 ≤ dist (x 0) (x 1) := dist_nonneg
  have k : 0 ≤ dist (x 0) (x 2) := dist_nonneg
  have l : 0 ≤ dist (x 1) (x 2) := dist_nonneg
  fin_cases i <;> fin_cases j <;> simp [D3, dist_comm] <;> linarith only [h,k,l,dist_comm (x 0) (x 1),dist_comm (x 0) (x 2),dist_comm (x 1) (x 2)]

private lemma triple_perm (i j : Fin 3) (h : i ≠ j) : ∃ ρ : Perm4,
    ρ 0 = i.castSucc ∧ ρ 1 = j.castSucc ∧ ρ 3 = 3 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

private lemma d3_le_centered (x : Fin 4 → ℂ) (ρ : Perm4) (h : ρ 3 = 3) :
    D3 x ≤ 2 * dist (x (ρ 0)) (x (ρ 1)) + 2 * dist (x (ρ 0)) (x (ρ 2)) := by
  have q0 := ρ.injective.ne (by decide : (0:Fin 4) ≠ 3)
  have q1 := ρ.injective.ne (by decide : (1:Fin 4) ≠ 3)
  have q2 := ρ.injective.ne (by decide : (2:Fin 4) ≠ 3)
  have q01 := ρ.injective.ne (by decide : (0:Fin 4) ≠ 1)
  have q12 := ρ.injective.ne (by decide : (1:Fin 4) ≠ 2)
  have q02 := ρ.injective.ne (by decide : (0:Fin 4) ≠ 2)
  rw [h] at q0 q1 q2
  generalize a : ρ 0 = i at *
  generalize b : ρ 1 = j at *
  generalize c : ρ 2 = k at *
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [D3] <;>
    linarith only [dist_triangle (x 1) (x 0) (x 2),dist_triangle (x 0) (x 1) (x 2),
      dist_triangle (x 0) (x 2) (x 1),dist_comm (x 0) (x 1),dist_comm (x 1) (x 2),dist_comm (x 0) (x 2)]

/-- Once the fourth point is far and every permutation avoids a tight pair,
all three distances are jointly comparable to the perimeter. -/
lemma balanced_of_no_tight {x : Fin 4 → ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hf : 2 * D3 x ≤ dist (x 0) (x 3)) (h : ∀ ρ : Perm4, ¬Tight τ (x ∘ ρ))
    (i j : Fin 3) (hij : i ≠ j) : min τ 1 / 4 * D3 x ≤ dist (x i.castSucc) (x j.castSucc) := by
  obtain ⟨ρ,h0,h1,h3⟩ := triple_perm i j hij
  have hD := d3_le_centered x ρ h3
  have hpos : 0 ≤ D3 x := le_trans dist_nonneg (dist_le_D3 x 0 1)
  have hdi : dist (x 0) (x i.castSucc) ≤ D3 x := dist_le_D3 x 0 i
  have hfar : D3 x ≤ dist (x i.castSucc) (x 3) := by linarith [dist_triangle (x 0) (x i.castSucc) (x 3)]
  rw [h0,h1] at hD
  by_contra! hbad
  apply h ρ
  simp only [Tight, comp_apply,h0,h1,h3]
  have d0 : 0 ≤ min τ 1 := le_min hτ.le zero_le_one
  have lt1 := min_le_right τ (1:ℝ)
  have ltτ := min_le_left τ (1:ℝ)
  have hsmall : dist (x i.castSucc) (x j.castSucc) < D3 x / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right lt1 hpos]
  have hfar2 : D3 x/4 ≤ dist (x i.castSucc) (x (ρ 2)) := by linarith
  constructor
  · exact hbad.le.trans <| by nlinarith [mul_le_mul_of_nonneg_left hfar2 d0,
      mul_le_mul_of_nonneg_right ltτ (show 0 ≤ dist (x i.castSucc) (x (ρ 2)) from dist_nonneg)]
  · exact hbad.le.trans <| by nlinarith [mul_le_mul_of_nonneg_left hfar d0,
      mul_le_mul_of_nonneg_right ltτ (show 0 ≤ dist (x i.castSucc) (x 3) from dist_nonneg), mul_nonneg d0 hpos]

end Erdos101.Mixed29
