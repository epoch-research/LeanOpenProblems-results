import Submission.Proof.BalancePhysical

/-! Actual one-coordinate transition atoms in BOTH rung endpoint roles. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

-- These maximum and coordinate APIs are the minimal R111 RungWalk definitions.
def max0 {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (Finset.univ : Finset (Option A)).sup' ⟨none, mem_univ _⟩ (fun a => a.elim 0 f)

theorem le_max0 {A : Type*} [Fintype A] (f : A → ℝ) (a : A) : f a ≤ max0 f :=
  Finset.le_sup' (fun a : Option A => a.elim 0 f) (mem_univ (some a))

theorem max0_nonneg {A : Type*} [Fintype A] (f : A → ℝ) : 0 ≤ max0 f :=
  Finset.le_sup' (fun a : Option A => a.elim 0 f) (mem_univ none)

theorem max0_le {A : Type*} [Fintype A] {f : A → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a, f a ≤ b) : max0 f ≤ b := by
  apply Finset.sup'_le
  intro a _
  cases a with
  | none => exact hb
  | some a => exact h a

def coord (r : Rung V) (i : Fin 2) : V := if i = 0 then r.1 else r.2
@[simp] theorem coord_zero (r : Rung V) : coord r 0 = r.1 := by simp [coord]
@[simp] theorem coord_one (r : Rung V) : coord r 1 = r.2 := by simp [coord]

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

def stepPin (r : Rung V) (i : Fin 2) (z : V) : ℝ :=
  ∑ s, if coord s i = z then w.transition r s else 0

def beta : ℝ := max0 (fun p : Rung V × Fin 2 × V => w.stepPin p.1 p.2.1 p.2.2)

theorem beta_nonneg : 0 ≤ w.beta := max0_nonneg _
theorem stepPin_le_beta (r : Rung V) (i : Fin 2) (z : V) : w.stepPin r i z ≤ w.beta :=
  le_max0 (fun p : Rung V × Fin 2 × V => w.stepPin p.1 p.2.1 p.2.2) (r,i,z)

def rootMass (r : Rung V) (i : Fin 2) (z : V) : ℝ :=
  ∑ s, if coord s i = z then w.kernel r s else 0

theorem rootMass_nonneg (r : Rung V) (i : Fin 2) (z : V) : 0 ≤ w.rootMass r i z := by
  apply sum_nonneg
  intro s _
  split_ifs <;> first | exact w.kernel_nonneg _ _ | exact le_rfl

theorem stepPin_eq_rootMass_div (r : Rung V) (i : Fin 2) (z : V) :
    w.stepPin r i z = w.rootMass r i z / w.load r := by
  simp only [stepPin, rootMass, transition, sum_div, ite_div, zero_div]

theorem rootMass_first (r : Rung V) (z : V) : w.rootMass r 0 z = ∑ a, w.kernel r (z,a) := by
  rw [rootMass, Fintype.sum_prod_type, sum_comm]
  simp

theorem rootMass_last (r : Rung V) (z : V) : w.rootMass r 1 z = ∑ a, w.kernel r (a,z) := by
  simp [rootMass, Fintype.sum_prod_type]

theorem rootMass_swap (r : Rung V) (z : V) : w.rootMass r 0 z = w.rootMass r.swap 1 z := by
  rw [w.rootMass_first, w.rootMass_last]
  apply sum_congr rfl
  intro a _
  exact (w.kernel_swap r (z,a)).symm

/-- The R111 beta interface, with actual absolute marginals and positive-load
floor. Empty and zero-load states cause no division-by-positive assumption. -/
theorem beta_le_ratio {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hload : ∀ r, 0 < w.load r → a ≤ w.load r)
    (hroot : ∀ r i z, w.rootMass r i z ≤ q) : w.beta ≤ q/a := by
  apply max0_le (div_nonneg hq ha.le)
  rintro ⟨r,i,z⟩
  rw [w.stepPin_eq_rootMass_div]
  by_cases hr : w.load r = 0
  · simp only [hr, div_zero]
    exact div_nonneg hq ha.le
  · have hp : 0 < w.load r := lt_of_le_of_ne (w.load_nonneg r) (Ne.symm hr)
    exact (div_le_div_of_nonneg_right (hroot r i z) hp.le).trans
      (div_le_div_of_nonneg_left hq ha (hload r hp))


theorem rootMass_last_q (x y z : V) : w.rootMass (x,y) 1 z = w.q s(x,z) y := by
  rw [w.rootMass_last]
  simp only [q,matrix_mk]

theorem rootMass_first_q (x y z : V) : w.rootMass (x,y) 0 z = w.q s(y,z) x := by
  rw [w.rootMass_swap,w.rootMass_last_q]
  rfl

theorem beta_le_q_div {theta Q : ℝ} (ht : 0 < theta) (hQ : 0 ≤ Q)
    (hfloor : ∀ e, 0 < w.edgeLoad e → theta ≤ w.edgeLoad e)
    (hq : ∀ p v, w.q p v ≤ Q) : w.beta ≤ Q/theta := by
  apply w.beta_le_ratio ht hQ
  · intro r hr
    rw [← w.edgeLoad_mk r] at hr ⊢
    exact hfloor _ hr
  · rintro ⟨x,y⟩ i z
    fin_cases i
    · change w.rootMass (x,y) 0 z ≤ Q
      rw [w.rootMass_first_q]; exact hq _ _
    · change w.rootMass (x,y) 1 z ≤ Q
      rw [w.rootMass_last_q]; exact hq _ _

theorem total_rooted : (∑ r ∈ wedges G, w.q r.1 r.2) = 4*w.mass := by
  have hoff : ∀ r : WedgeKey V, r ∉ wedges G → w.q r.1 r.2 = 0 := by
    intro r hr; exact w.q_off (by simpa using hr)
  rw [sum_subset (subset_univ _) (fun r _ hr => hoff r hr)]
  simp only [Fintype.sum_prod_type,w.total_q,← mul_sum,w.total_demand]
  ring

theorem root_second_moment {Q : ℝ} (hq : ∀ p v, w.q p v ≤ Q) :
    (∑ r ∈ wedges G, (w.q r.1 r.2)^2) ≤ 4*Q*w.mass := by
  calc
    _ ≤ ∑ r ∈ wedges G, Q*w.q r.1 r.2 := by
      apply sum_le_sum; intro r _
      nlinarith [hq r.1 r.2,w.q_nonneg r.1 r.2]
    _ = _ := by rw [← mul_sum,w.total_rooted]; ring

/-- Positive balanced funds are supported by positive ACTUAL squares, not
merely by unused common-root reservoir edges. -/
theorem positive_balanced_square {p : Sym2 V} {v : V} (h : 0 < w.balanced (p,v)) :
    ∃ z, s(p,s(v,z)) ∈ squares G ∧ 0 < w.weight s(p,s(v,z)) := by
  have hq : 0 < w.q p v := by unfold balanced at h; linarith
  obtain ⟨z,_,hz⟩ := (sum_pos_iff_of_nonneg (fun z _ => w.matrix_nonneg p s(v,z))).mp hq
  by_cases ha : s(p,s(v,z)) ∈ squares G
  · exact ⟨z,ha,by simpa only [matrix,if_pos ha] using hz⟩
  · rw [w.matrix_off ha] at hz; exact (lt_irrefl _ hz).elim
end SquareWeight
end
end Balance713
