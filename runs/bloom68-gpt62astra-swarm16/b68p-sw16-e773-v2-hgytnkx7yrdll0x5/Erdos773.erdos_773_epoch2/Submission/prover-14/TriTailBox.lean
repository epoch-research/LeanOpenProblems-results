import Submission.TriCRT773

/-! Sharp fibre count in the *closed* integer box and the resulting physical
table bound, independent of the real twist, modulus and derivative lag. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section
variable {s : ℕ} [NeZero s]

/-- Exact cardinal, including an empty fibre or a singleton at either endpoint.
The integer quotient k ranges over a closed interval for x = r.val + s*k. -/
theorem box_residue_card (W : ℕ) (r : ZMod s) :
    ((Bias.box W).filter fun x : ℤ => (x : ZMod s) = r).card =
      (⌊((W:ℝ) - r.val)/s⌋ + 1 - ⌈(-(W:ℝ) - r.val)/s⌉).toNat := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  let E : ℤ ↪ ℤ := ⟨fun k => r.val + (s:ℤ)*k, fun a b h =>
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s)) (add_left_cancel h)⟩
  let Q := Icc ⌈(-(W:ℝ) - r.val)/s⌉ ⌊((W:ℝ) - r.val)/s⌋
  have hm (k : ℤ) : k ∈ Q ↔ E k ∈ Bias.box W := by
    simp only [Q, mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hs, le_div_iff₀ hs,
      sub_le_iff_le_add, le_sub_iff_add_le, mul_comm (k:ℝ), add_comm _ (r.val:ℝ),
      Bias.mem_box, E]
    norm_cast
  have hf : ((Bias.box W).filter fun x : ℤ => (x:ZMod s) = r) = Q.map E := by
    ext x; rw [mem_filter, ZMod.intCast_eq_iff, mem_map]
    constructor
    · rintro ⟨hx,k,rfl⟩; exact ⟨k,(hm k).mpr hx,rfl⟩
    · rintro ⟨k,hk,rfl⟩; exact ⟨(hm k).mp hk,k,rfl⟩
  rw [hf, card_map, Int.card_Icc]

theorem box_residue_card_le (W : ℕ) (r : ZMod s) :
    (((Bias.box W).filter fun x : ℤ => (x : ZMod s) = r).card : ℝ) ≤ 2*W/s + 1 := by
  rw [box_residue_card, ← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
  apply max_le _ (by positivity)
  push_cast
  have hu := Int.floor_le (((W:ℝ)-r.val)/s)
  have hl := Int.le_ceil ((-(W:ℝ)-r.val)/s)
  linarith [show ((W:ℝ)-r.val)/s - (-(W:ℝ)-r.val)/s = 2*W/s by ring]

/-- Norm of the actual signed physical table: s/N times its largest possible
number of terms, with each term bounded by one. -/
theorem norm_bounded_table_le {W : ℕ} (N : ℕ) [NeZero N] (f : BoundedWord W)
    (h : ℤ) (e : ℤˣ) (θ : ℝ) (r : ZMod s) :
    ‖table (Bias.box W) N s e (delta f.val h) θ r‖ ≤ (2*W+s)/N := by
  let F (x : ℤ) := delta f.val h x * turn (-(e:ℤ)*θ*x/s)
  let S := (Bias.box W).filter fun x : ℤ => (x:ZMod s) = r
  have heq : table (Bias.box W) N s e (delta f.val h) θ r = (s:ℂ)/N * ∑ x ∈ S, F x := by
    unfold table collect; congr 1; rw [sum_filter]
    exact sum_coe_sort _ (fun x : ℤ => if (x:ZMod s)=r then F x else 0)
  have hF (x : ℤ) : ‖F x‖ ≤ 1 := by
    simp only [F, delta, norm_mul, Complex.norm_conj, norm_turn, mul_one]
    exact mul_le_one₀ (f.bound _) (norm_nonneg _) (f.bound _)
  have hsum : ‖∑ x ∈ S, F x‖ ≤ (S.card : ℝ) := calc
    _ ≤ ∑ x ∈ S, ‖F x‖ := norm_sum_le ..
    _ ≤ ∑ _ ∈ S, (1:ℝ) := sum_le_sum fun x _ => hF x
    _ = _ := by simp
  rw [heq, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ ≤ (s:ℝ)/N * (2*W/s + 1) :=
      mul_le_mul_of_nonneg_left (hsum.trans (box_residue_card_le W r)) (by positivity)
    _ = _ := by field_simp [NeZero.ne s, NeZero.ne N]

end
end Erdos773.TriCRT
