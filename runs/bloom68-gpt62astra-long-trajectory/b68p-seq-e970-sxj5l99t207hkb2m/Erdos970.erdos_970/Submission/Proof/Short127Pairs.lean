import Submission.Proof.Short127Mean

/-! # Counting distinct numerical products (not slot samples) -/
namespace Erdos970.Research.Short127
open Finset
noncomputable section

/-- For fixed small order `s`, all partners are in one class modulo `D/s`.
Unioning over the positive orders (not over divisors of all possible periods)
costs at most `S + U S²/D`. -/
theorem modular_count {D U S k : ℕ} (dp : 0<D) (s0 : Finset ℕ) (box : s0 ⊆ range U) :
    ((s0.filter fun j => D/D.gcd (k.dist j) ≤ S).card:ℝ) ≤ S + U*(S:ℝ)^2/D := by
  let fiber := fun s => (range U).filter (· ≡ k [MOD D/s])
  let J := Icc 1 S
  -- Only orders dividing D occur; the other labels must not be charged an
  -- interval bound with a rounded-down modulus.
  let js := J.filter (· ∣ D)
  have sub' : (s0.filter fun j => D/D.gcd (k.dist j) ≤ S) ⊆ js.biUnion fiber := by
    intro j hj; have ht := (mem_filter.mp hj).2; let g := D.gcd (k.dist j); let s := D/g
    have sp : 0<s := Nat.div_gcd_pos_of_pos_left _ dp
    have eqn : s*g=D := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have e : D/s=g := by rw [← eqn,Nat.mul_div_cancel_left _ sp]
    refine mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨sp,ht⟩,⟨g,eqn.symm⟩⟩,mem_filter.mpr ⟨box (mem_filter.mp hj).1,?_⟩⟩
    rw [e]; have dv : g ∣ k.dist j := Nat.gcd_dvd_right ..
    rcases le_total k j with le|le
    · rw [Nat.dist_eq_sub_of_le le] at dv; exact ((Nat.modEq_iff_dvd' le).mpr dv).symm
    · rw [Nat.dist_eq_sub_of_le_right le] at dv; exact (Nat.modEq_iff_dvd' le).mpr dv
  have one s (hs : s ∈ js) : ((fiber s).card:ℝ) ≤ 1+(U:ℝ)*S/D := by
    have ⟨hJ,dv⟩ := mem_filter.mp hs; have le := (mem_Icc.mp hJ).2
    have sp := (mem_Icc.mp hJ).1
    have qp := Nat.div_pos (Nat.le_of_dvd dp dv) (mem_Icc.mp hJ).1
    have e : (D/s:ℕ)*(s:ℝ) = D := by exact_mod_cast Nat.div_mul_cancel dv
    dsimp [fiber]; rw [← Nat.count_eq_card_filter_range,Nat.count_modEq_card U qp,Nat.cast_add]
    have ub : ((U/(D/s):ℕ):ℝ) ≤ (U:ℝ)*S/D := calc
      _ ≤ (U:ℝ)/(D/s:ℕ) := Nat.cast_div_le
      _ = (U:ℝ)*s/D := by rw [← e]; field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt sp)]
      _ ≤ _ := by gcongr
    split_ifs <;> push_cast <;> linarith
  calc _ ≤ ((js.biUnion fiber).card:ℝ) := Nat.cast_le.mpr (card_le_card sub')
       _ ≤ ∑ s ∈ js, ((fiber s).card:ℝ) := by exact_mod_cast card_biUnion_le
       _ ≤ ∑ _ ∈ js, (1+(U:ℝ)*S/D) := sum_le_sum one
       _ = (js.card:ℝ)*(1+(U:ℝ)*S/D) := by simp only [sum_const,nsmul_eq_mul]
       _ ≤ (S:ℝ)*(1+(U:ℝ)*S/D) := by gcongr; exact (card_le_card (filter_subset ..)).trans_eq (by simp [J])
       _ = _ := by ring

/-- Count the diagonal too; no continuum approximation to the support. -/
theorem close_count (T : Finset ℕ) (k J : ℕ) : (T.filter (fun j => k.dist j≤J)).card ≤ 2*J+1 := by
  have sub : T.filter (fun j => k.dist j≤J) ⊆ Icc (k-J) (k+J) := by
    intro j hj; have := (mem_filter.mp hj).2; unfold Nat.dist at this; exact mem_Icc.mpr ⟨by omega,by omega⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)

end
end Erdos970.Research.Short127
