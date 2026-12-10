import Submission.Proof66.Work66.Local
/-! Mixed-radix boundary arithmetic. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Layout
variable (L : Layout)
@[simp] theorem M_zero : L.M 0 = 1 := by simp [M, prod_range_succ]
@[simp] theorem M_succ (i : ℕ) : L.M (i+1) = L.M i * (L.slot i).size := by simp [M, prod_range_succ]
theorem M_dvd_M {i j : ℕ} (h : i ≤ j) : L.M i ∣ L.M j :=
  ⟨_, (prod_range_mul_prod_Ico (fun s => (L.slot s).size) h).symm⟩
theorem M_strictMono : StrictMono L.M := by
  apply strictMono_nat_of_lt_succ; intro i; rw [M_succ];
  exact lt_mul_of_one_lt_right (L.M_pos _) (L.slot i).size_gt_one
theorem N_strictMono : StrictMono L.N := fun i j hij => L.M_strictMono (Nat.add_lt_add_right hij _)
theorem self_le_M (i : ℕ) : i ≤ L.M i := L.M_strictMono.id_le i
theorem self_le_N (i : ℕ) : i ≤ L.N i := L.N_strictMono.id_le i
theorem stage_eq_of_inStage {i a : ℕ} (ha : L.InStage i a) : L.stage a = i := by
  rw [stage, Nat.findGreatest_eq_iff]
  refine ⟨(L.self_le_N i).trans ha.1, fun _ => ha.1, ?_⟩
  intro n hni _; exact (ha.2.trans_le (L.N_strictMono.monotone hni)).not_ge

theorem stage_spec {a : ℕ} (ha : L.N 0 ≤ a) : L.InStage (L.stage a) a := by
  have h₁ : L.N (L.stage a) ≤ a := Nat.findGreatest_spec (P:=fun i => L.N i ≤ a) (Nat.zero_le _) ha
  refine ⟨h₁, lt_of_not_ge ?_⟩
  intro h
  have := Nat.le_findGreatest (P:=fun i => L.N i ≤ a) ((L.self_le_N _).trans h) h
  change L.stage a + 1 ≤ L.stage a at this
  omega

theorem N_dvd_cell {z i : ℕ} (hiz : i≤z) : L.M i ∣ L.N z := L.M_dvd_M (by omega : i≤z+4)

theorem dig_lt (s a : ℕ) : L.dig s a < (L.slot s).size := Nat.mod_lt _ ((L.slot s).size_gt_one.le.trans_lt' Nat.zero_lt_one)
end E66.Layout
