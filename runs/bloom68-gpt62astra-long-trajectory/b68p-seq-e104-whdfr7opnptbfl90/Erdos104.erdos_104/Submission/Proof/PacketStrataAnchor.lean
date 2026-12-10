import Mathlib

/-! # Restriction to neighbors of an actual opposite vertex
Count length-two walks with their first leg identified only up to the physical
pair multiplicity. The power loss is quadratic in density, without a minimum
degree or a general-position assumption. -/
namespace PacketStrata
noncomputable section
open Finset
open scoped Classical
variable {ι X Y : Type*}

/-- `T` consists of original objects, not just objects at the anchor. Each
of their `y` states has a witness in the original fiber at the sampled `x`. -/
theorem actual_anchor [DecidableEq X] [DecidableEq Y] (S : Finset ι) (hs : S.Nonempty) (x : ι → X) (y : ι → Y) {n B : ℕ}
    (hx : (S.image x).card ≤ n) (hy : (S.image y).card ≤ n)
    (pair : ∀ a b, (S.filter fun i ↦ x i=a ∧ y i=b).card ≤ B) :
    ∃ i ∈ S, ∃ T ⊆ S, S.card^2 ≤ B*n^2*T.card ∧
      ∀ j ∈ T, ∃ k ∈ S, x k = x i ∧ y k = y j := by
  let A := S.image x; let C := S.image y
  let D b := S.filter fun i ↦ y i=b
  let N a b := ∃ k ∈ S, x k=a ∧ y k=b
  let T a := S.filter fun j ↦ N a (y j)
  have sumD : S.card = ∑ b ∈ C, (D b).card := card_eq_sum_card_fiberwise (fun i hi ↦ mem_image_of_mem y hi)
  have deg (b) : (D b).card ≤ ∑ a ∈ A, if N a b then B else 0 := by
    rw [card_eq_sum_card_fiberwise (s := D b) (f := x) (t := A) (fun i h ↦ mem_image_of_mem _ (mem_filter.mp h).1)]
    apply sum_le_sum; intro a _; split_ifs with h
    · exact (card_le_card (fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,
          (mem_filter.mp hi).2,(mem_filter.mp (mem_filter.mp hi).1).2⟩)).trans (pair a b)
    · rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi ↦ h
          ⟨i,(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2,(mem_filter.mp (mem_filter.mp hi).1).2⟩)]
  have visits (a) : ∑ b ∈ C, (if N a b then (D b).card else 0) = (T a).card := by
    rw [card_eq_sum_card_fiberwise (s := T a) (f := y) (t := C) (fun i h ↦ mem_image_of_mem _ (mem_filter.mp h).1)]
    apply sum_congr rfl; intro b _; split_ifs with h
    · congr 1; ext i; simp only [D,T,mem_filter]; exact ⟨fun e ↦ ⟨⟨e.1,e.2 ▸ h⟩,e.2⟩,fun e ↦ ⟨e.1.1,e.2⟩⟩
    · symm; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro i hi; exact h ((mem_filter.mp hi).2 ▸ (mem_filter.mp (mem_filter.mp hi).1).2)
  obtain ⟨a,ha,hm⟩ := exists_max_image A (fun a ↦ (T a).card) (hs.image x)
  have sqd (b) : (D b).card^2 ≤ ∑ a ∈ A, B*(if N a b then (D b).card else 0) := by
    rw [sq]; apply (Nat.mul_le_mul_right (D b).card (deg b)).trans_eq
    rw [sum_mul]; apply sum_congr rfl; intro a _; split_ifs <;> simp
  have H : ∑ b ∈ C, (D b).card^2 ≤ B*(A.card*(T a).card) := by
    apply (sum_le_sum (fun b _ ↦ sqd b)).trans; rw [sum_comm]
    simp_rw [← mul_sum,visits]; exact Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ hm)
  obtain ⟨i,hi,hei⟩ := mem_image.mp ha
  refine ⟨i,hi,T a,filter_subset ..,?_,fun j hj ↦ hei ▸ (mem_filter.mp hj).2⟩
  calc S.card^2 = (∑ b ∈ C, (D b).card)^2 := congrArg (·^2) sumD
       _ ≤ C.card * ∑ b ∈ C, (D b).card^2 := sq_sum_le_card_mul_sum_sq
       _ ≤ n * (B*(n*(T a).card)) := Nat.mul_le_mul hy (H.trans (by gcongr))
       _ = _ := by ring

/-- The terminal power and the cost of successive anchors. -/
def rate (D : ℕ) : ℝ := 2 - 1/(6 * 2^D)
def mass (D n : ℕ) := (n:ℝ) ^ rate D

theorem mass_mono {D n : ℕ} (hn : 0 < n) : mass D n ≤ mass (D+1) n := by
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  unfold rate; rw [pow_succ]; have hp : (0:ℝ) < 2^D := by positivity
  apply sub_le_sub_left; apply one_div_le_one_div_of_le <;> linarith

theorem base_mass {D n : ℕ} (hn : 0 < n) : (n:ℝ)^((11:ℝ)/6) ≤ mass D n := by
  induction D with
  | zero => norm_num [mass,rate]
  | succ _ ih => exact ih.trans (mass_mono hn)

theorem anchor_power {D n t m B C : ℕ} (hn : 0 < n) (h : m^2 ≤ B*n^2*t)
    (ht : (t:ℝ) ≤ C*mass D n) : (m:ℝ) ≤ ((B*C+1:ℕ):ℝ)*mass (D+1) n := by
  have e : mass (D+1) n ^ 2 = (n:ℝ)^2 * mass D n := by
    unfold mass; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),← Real.rpow_natCast (n:ℝ) 2,← Real.rpow_add (by exact_mod_cast hn)]
    congr 1; unfold rate; rw [pow_succ]; push_cast; ring_nf
  have pos : 0 ≤ mass (D+1) n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (Nat.cast_nonneg _) pos)
  rw [mul_pow,e]; have hh : (m:ℝ)^2 ≤ B*(n:ℝ)^2*t := by exact_mod_cast h
  apply hh.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
  push_cast; have hp : 0 ≤ (n:ℝ)^2*mass D n := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc _ = (B*C:ℝ)*((n:ℝ)^2*mass D n) := by ring
       _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hp; nlinarith only [sq_nonneg ((B:ℝ)*C),mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (Nat.cast_nonneg (α := ℝ) C)]

end
end PacketStrata
