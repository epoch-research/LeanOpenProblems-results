import Submission.PrimeCube
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A matrix sign estimate via walks on the Boolean cube

In Fourier coordinates on the sign cube, each application of a signed sum of
operators traverses one edge. The norm bound only pays for the number of ways
to traverse an edge *towards* the origin, not the ambient dimension.
-/
namespace Erdos431.Chaos
open Finset Cube
open scoped InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fourier compression matrices satisfy these identities: in the bound
on the sum of squares `ρ` is the relative rank of the projection. -/
structure Frame (B : ι → E →ₗ[ℝ] E) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  symm : ∀ i x y, ⟪B i x,y⟫_ℝ = ⟪x,B i y⟫_ℝ
  bound : ∀ x, ∑ i, ‖B i x‖^2 ≤ ρ * ‖x‖^2
  small : ρ ≤ 1

def edge (i : ι) (s : Finset ι) := if i ∈ s then s.erase i else insert i s

@[simp] theorem edge_edge (i : ι) (s : Finset ι) : edge i (edge i s) = s := by
  by_cases hi : i ∈ s <;> simp [edge,hi]

@[simp] theorem mem_edge (i : ι) (s : Finset ι) : i ∈ edge i s ↔ i ∉ s := by
  by_cases hi : i ∈ s <;> simp [edge,hi]

theorem sum_edge {T : Type} [AddCommMonoid T] (i : ι) (F : Finset ι → T) :
    ∑ s, F (edge i s) = ∑ s, F s := by
  let e := Function.Involutive.toPerm (edge i) (edge_edge i)
  exact Equiv.sum_comp e F

theorem sum_over_edges (F : ι → Finset ι → ℝ) :
    ∑ s : Finset ι, ∑ i, F i (edge i s) = ∑ s, ∑ i, F i s := by
  rw [sum_comm, sum_congr rfl (fun i _ ↦ sum_edge i (F i)),sum_comm]

def step (B : ι → E →ₗ[ℝ] E) (A : Finset ι → E) (s : Finset ι) :=
  ∑ i, B i (A (edge i s))

def level (k : ℕ) (A : Finset ι → E) : Prop := ∀ s, k < #s → A s = 0

def mass (A : Finset ι → E) : ℝ := ∑ s, ‖A s‖^2

variable {B : ι → E →ₗ[ℝ] E} {A : Finset ι → E} {k : ℕ} {ρ : ℝ}

theorem level.step {B : ι → E →ₗ[ℝ] E} (h : level k A) : level (k+1) (step B A) := by
  intro s hs
  refine sum_eq_zero fun i _ ↦ ?_
  have hk : k < #(edge i s) := by
    unfold edge; split
    · rename_i hi; rw [card_erase_of_mem hi]; omega
    · rename_i hi; rw [card_insert_of_notMem hi]; omega
  rw [h _ hk,map_zero]

private theorem level.weight (h : level k A) :
    (∑ s : Finset ι, ∑ i, if i ∈ s then ‖A s‖^2 else 0) ≤ k * mass A := by
  rw [mass,mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter]
  by_cases hs : #s ≤ k
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
  · simp [h s (lt_of_not_ge hs)]

private theorem frame_sq (h : Frame B ρ) (A : Finset ι → E) :
    (∑ s, ∑ i, ‖B i (A s)‖^2) ≤ ρ * mass A := by
  rw [mass,mul_sum]; exact sum_le_sum fun s _ ↦ h.bound _

private theorem cs (u v : E) (a b : ℝ) :
    2*a*b*⟪u,v⟫_ℝ ≤ a^2*‖u‖^2 + b^2*‖v‖^2 := by
  have h := sq_nonneg ‖a • u - b • v‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at h
  linarith only [h]

private theorem frame_edge (h : Frame B ρ) (L : ℝ) (hl : 0 < L) (s : Finset ι) (i : ι)
    (X Y : Finset ι → E) :
    4*L*ρ*⟪Y s,B i (X (edge i s))⟫_ℝ ≤
      (ρ * (if i ∈ s then ‖Y s‖^2 else 0) + L * ‖B i (Y s)‖^2) +
      (4*L*ρ^2 * (if i ∈ edge i s then ‖X (edge i s)‖^2 else 0) +
        4*L^2*ρ*‖B i (X (edge i s))‖^2) := by
  have hr := h.pos
  by_cases hi : i ∈ s
  · simp only [hi,mem_edge,if_true,not_true_eq_false,if_false]
    linarith only [mul_le_mul_of_nonneg_left (cs (Y s) (B i (X (edge i s))) 1 (2*L)) hr.le,
      mul_nonneg hl.le (sq_nonneg ‖B i (Y s)‖)]
  · simp only [hi,mem_edge,if_false,not_false_eq_true,if_true]
    rw [← h.symm]
    linarith only [mul_le_mul_of_nonneg_left (cs (B i (Y s)) (X (edge i s)) 1 (2*ρ)) hl.le,
      show 0 ≤ 4*L^2*ρ*‖B i (X (edge i s))‖^2 by positivity]

theorem frame_step (h : Frame B ρ) (ha : level k A) :
    mass (step B A) ≤ 4*(k+1:ℝ)*ρ * mass A := by
  let L := (k+1:ℝ)
  let Y := step B A
  have hr := h.pos
  have hl : 0 < L := by unfold L; positivity
  let F (i : ι) (s : Finset ι) := ρ*(if i ∈ s then ‖Y s‖^2 else 0) + L*‖B i (Y s)‖^2
  let G (i : ι) (s : Finset ι) :=
    4*L*ρ^2*(if i ∈ s then ‖A s‖^2 else 0) + 4*L^2*ρ*‖B i (A s)‖^2
  have hb : 4*L*ρ*mass Y ≤ (∑ s, ∑ i, F i s) + ∑ s, ∑ i, G i s := by
    rw [← sum_over_edges G,← sum_add_distrib,mass,mul_sum]
    refine sum_le_sum fun s _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; arg 3; unfold Y step
    rw [inner_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ frame_edge h L hl s i A Y
  have hf : (∑ s, ∑ i, F i s) ≤ 2*L*ρ*mass Y := by
    have hy : level (k+1) Y := ha.step
    have he := hy.weight
    rw [Nat.cast_add,Nat.cast_one] at he
    simp only [F,sum_add_distrib,← mul_sum]
    change _ ≤ L * mass Y at he
    linarith only [mul_le_mul_of_nonneg_left he hr.le,
      mul_le_mul_of_nonneg_left (frame_sq h Y) hl.le]
  have hg : (∑ s, ∑ i, G i s) ≤ 8*L^2*ρ^2*mass A := by
    have he := ha.weight.trans (mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ L by unfold L; simp) (show 0 ≤ mass A from sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp only [G,sum_add_distrib,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*L*ρ^2),
      mul_le_mul_of_nonneg_left (frame_sq h A) (by positivity : 0 ≤ 4*L^2*ρ)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*L*ρ by positivity)
  change 2*L*ρ * mass Y ≤ 2*L*ρ * (4*L*ρ * mass A)
  linarith only [hb,hf,hg]

def walk (B : ι → E →ₗ[ℝ] E) (x : E) : ℕ → Finset ι → E
  | 0 => fun s ↦ if s = ∅ then x else 0
  | k+1 => step B (walk B x k)

theorem walk_level (B : ι → E →ₗ[ℝ] E) (x : E) (k : ℕ) : level k (walk B x k) := by
  induction k with
  | zero => intro s hs; simp [walk,card_pos.mp hs |>.ne_empty]
  | succ k ih => exact ih.step

theorem walk_mass (h : Frame B ρ) (x : E) (k : ℕ) :
    mass (walk B x k) ≤ (4*k*ρ)^k * ‖x‖^2 := by
  have hr := h.pos
  induction k with
  | zero => simp [walk,mass,apply_ite norm,ite_pow]
  | succ k ih =>
    rw [walk,Nat.cast_add,Nat.cast_one,pow_succ',mul_assoc]
    refine (frame_step h (walk_level B x k)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine ih.trans ?_
    gcongr; simp

theorem walk_norm (h : Frame B ρ) (x : E) (k : ℕ) :
    ∑ s, ‖walk B x k s‖ ≤ (Fintype.card ι:ℝ)^k * ‖x‖ := by
  induction k with
  | zero => simp [walk,apply_ite norm]
  | succ k ih =>
    have he (i : ι) (x : E) : ‖B i x‖ ≤ ‖x‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      exact (single_le_sum (s := univ) (f := fun j ↦ ‖B j x‖^2)
        (fun j _ ↦ sq_nonneg _) (mem_univ i)).trans ((h.bound x).trans
        (mul_le_of_le_one_left (sq_nonneg _) h.small))
    calc
      _ ≤ ∑ s : Finset ι, ∑ i, ‖walk B x k (edge i s)‖ := sum_le_sum fun s _ ↦
        (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ he i _)
      _ = Fintype.card ι * ∑ s, ‖walk B x k s‖ := by
        rw [sum_comm]; simp only [sum_edge (F := fun s ↦ ‖walk B x k s‖),sum_const,
          card_univ,nsmul_eq_mul]
      _ ≤ _ := by rw [pow_succ',mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by positivity)
end
end Erdos431.Chaos
