import Submission.Local4Geometry
import Submission.Local4Catalog
import Submission.Local4Linear

/-! # Reading the local objective in orbit coordinates

The catalogues carry actual multiplicities, not probabilities. Summing an averaged
observable over an entire layer recovers the original sum, since each relabelling
permutes that layer. In particular the external leading hypothesis is used only
through an equality with counts of actual selected and missing sets.
-/
namespace Erdos1020.Local4
open Finset Linear
noncomputable abbrev zvec (A R : Fam) : I → ℚ := fun i ↦ score A R (rep i)

def weighted (cat : Packed.Terms 205) (q : ℕ → ℕ) : Packed.Terms 205 :=
  cat.map (fun (i,n) ↦ (i,n*q (width (rep i))))

def objective (p q : ℕ → ℕ) : Packed.Row 205 := ⟨weighted cat3 p,weighted cat4 q,0⟩

private theorem sum_layer_move (g : G) (r : ℕ) (f : Edge → ℚ) :
    ∑ e ∈ layer r, f (move g e) = ∑ e ∈ layer r, f e := by
  apply sum_equiv (vert g).finsetCongr
  · simp [Equiv.finsetCongr_apply]
  · intros; rfl

theorem sum_layer_avg (r : ℕ) (f : Edge → ℚ) : ∑ e ∈ layer r, avg f e = ∑ e ∈ layer r, f e := by
  unfold avg expect
  rw [← sum_div, sum_comm]
  simp_rw [sum_layer_move]
  exact expect_const _

private theorem eval_read (c : Packed.Terms 205) (q : ℕ → ℕ) (A R : Fam) :
    evalBook (c.map (fun (i,n) ↦ (n,rep i))) (avg (fun e ↦ (q (width e) : ℚ) * obs A R e)) =
      dot (weighted c q) (zvec A R) := by
  have hs (e : Edge) : avg (fun x ↦ (q (width x) : ℚ) * obs A R x) e = q (width e) * score A R e := by
    simp only [avg,expect,width_move,← mul_sum,mul_div_assoc]
  induction c with
  | nil => simp [weighted]
  | cons t c ih => rcases t with ⟨i,n⟩; simp [weighted,hs,mul_assoc,ih,zvec]

theorem short_read {A R : Fam} (h : Admissible A R) (q : ℕ → ℕ) :
    dot (weighted cat3 q) (zvec A R) = (∑ e ∈ A, q (width e) : ℕ) := by
  rw [← eval_read,← census3 _ (fun g e ↦ avg_move g _ e),sum_layer_avg]
  have hs : A ⊆ layer 3 := fun e he ↦ mem_powersetCard_univ.mpr (h.short e he)
  rw [Nat.cast_sum]
  calc
    _ = ∑ e ∈ layer 3, if e ∈ A then (q (width e) : ℚ) else 0 := by
      apply sum_congr rfl; intro e he; classical
      simp [obs,mem_powersetCard_univ.mp he,mul_ite]
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]

theorem full_read (A R : Fam) (q : ℕ → ℕ) :
    dot (weighted cat4 q) (zvec A R) = (∑ e ∈ layer 4 \ R, q (width e) : ℕ) := by
  rw [← eval_read,← census4 _ (fun g e ↦ avg_move g _ e),sum_layer_avg,Nat.cast_sum]
  calc
    _ = ∑ e ∈ layer 4, if e ∉ R then (q (width e) : ℚ) else 0 := by
      apply sum_congr rfl; intro e he; classical
      by_cases hr : e ∈ R <;> simp [obs,mem_powersetCard_univ.mp he,hr]
    _ = _ := by rw [← sum_filter]; congr 1; ext; simp

theorem good_iff {A R : Fam} (h : Admissible A R) (p q : ℕ → ℕ) :
    Good (zvec A R) (objective p q) ↔ (∑ e ∈ A, p (width e)) ≤ ∑ e ∈ layer 4 \ R, q (width e) := by
  simp only [Good,objective,short_read h,full_read,Int.cast_zero,add_zero,Nat.cast_le]

def leadRow := objective (fun v ↦ if v=3 then 67 else 0) (fun v ↦ if v=4 then 108 else 0)

theorem good_lead {A R : Fam} (h : Admissible A R) (hl : Leading A R) : Good (zvec A R) leadRow := by
  apply (good_iff h ..).mpr
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] using! hl

end Erdos1020.Local4
