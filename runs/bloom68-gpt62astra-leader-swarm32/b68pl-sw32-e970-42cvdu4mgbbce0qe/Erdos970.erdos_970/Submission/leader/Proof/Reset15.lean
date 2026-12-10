import Submission.Proof.Group15
/-! Lower shortcut on the budget reset strip for true bin masses. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.CostPoly15
open Finset
open Erdos970.ShelfGrid15

def lowerCell (j : ℕ) := J+j+1

def shortNum (j : ℕ) := ∑ h ∈ Ico (j/2+1) j, S/(lowerCell h)

private theorem check_reset : ∀ j ∈ Icc 1 J, (parD j - parA j) * S ≤ (shortNum j)*parD j := by
  have hb : ∀ j : Fin (J+1), j.val∈Icc 1 J → (parD j.val-parA j.val)*S ≤ (shortNum j.val)*parD j.val := by
    set_option maxRecDepth 4000 in set_option maxHeartbeats 20000000 in decide +kernel
  intro j hj
  exact hb ⟨j,Nat.lt_succ_iff.mpr (mem_Icc.mp hj).2⟩ hj

private theorem lower_sum (j:ℕ) (hj : j∈Icc 1 J) :
    1-(parA j:ℝ)/parD j ≤ ∑ h ∈ Ico (j/2+1) j, (1:ℝ)/lowerCell h := by
  have hd : 0 < parD j := by dsimp [parD,J]; omega
  have ha : parA j ≤ parD j := Nat.sub_le _ _
  have cn := check_reset j hj
  have half : 1-(parA j:ℝ)/parD j ≤ (shortNum j:ℝ)/S := by
    have c : (((parD j - parA j)*S:ℕ):ℝ) ≤ (((shortNum j)*(parD j):ℕ):ℝ) := by exact_mod_cast cn
    push_cast [Nat.cast_sub ha] at c
    field_simp; norm_num only [S,Nat.cast_pow,Nat.cast_ofNat] at *; linarith
  apply half.trans
  rw [shortNum,Nat.cast_sum, Finset.sum_div]
  apply sum_le_sum; intro h hh
  have lpos : 0 < lowerCell h := by dsimp [lowerCell,J]; omega
  have c : ((S/lowerCell h)*lowerCell h:ℕ) ≤ S := Nat.div_mul_le_self S _
  have c' : (↑(S/lowerCell h):ℝ)*lowerCell h≤S := by exact_mod_cast c
  field_simp; norm_num only [S,Nat.cast_pow,Nat.cast_ofNat] at *; linarith


private theorem block_lower (g : ℕ → ℝ) (cut : ℕ → ℕ) (cmp : Monotone cut) (l : ℕ → ℝ)
    (hl : ∀ h∈Icc 1 J, l h ≤ ∑ i∈Ico (cut (h-1)) (cut h),g i) (a j : ℕ) (ha : a≤j) (hj : j≤J) :
    ∑ h∈Ico (a+1) (j+1),l h ≤ ∑ i∈Ico (cut a) (cut j),g i := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ha; simp [this]
  | succ j ih =>
    by_cases hh : a=j+1
    · simp [hh]
    have ha' : a≤j := by omega
    rw [sum_Ico_succ_top (by omega : a+1 ≤ j+1), ←sum_Ico_consecutive g (cmp ha') (cmp (Nat.le_succ j))]
    exact add_le_add (ih ha' (by omega)) (by simpa using hl (j+1) (mem_Icc.mpr ⟨by omega,hj⟩))

/-- Actual integer-grid moment bound. Inputs only ordinary prime-bin weights, the
array of rounded costs, and a finite integration ceiling. Insert one dummy cost of
mass 0 in a bin if strict monotonicity of the cuts is desired unconditionally. -/
theorem grid_mass (r : ℕ → ℕ) (hr : Monotone r) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (cut : ℕ → ℕ) (c0 : cut 0=0) (cmp : StrictMono cut) (σ : ∑ i∈range (cut J),g i ≤ 1)
    (T : ℕ) (hT : J+1≤T) (hc : ∀ j ∈ Icc 1 J, ∀ i ∈ Ico (cut (j-1)) (cut j), r i=j+1)
    (hmass : ∀ j ∈ Icc 1 J, ∑ i∈range (cut j - cut (j-1)),g (cut (j-1)+i) ≤ 1/(parM j:ℝ))
    (hlow : ∀ j ∈ Icc 1 J, (1:ℝ)/lowerCell j ≤ ∑ i∈Ico (cut (j-1)) (cut j),g i) :
    (∑ t∈range T,(t+1:ℝ)*W r g (cut J) t) / J^2 ≤ 0.758 ∧
      (∑ t∈range T,Real.exp ((2/(J:ℝ))*t)*W r g (cut J) t) / J ≤ 15 := by
  have hn (j : ℕ) (h : 1≤j) : 0<cut j := c0 ▸ cmp (show 0<j by omega)
  have last_r (j : ℕ) (hj : j∈Icc 1 J) : r (cut j - 1) = j+1 := by
    apply hc _ hj _ (mem_Ico.mpr ⟨?_,?_⟩)
    · have hh := cmp (show j-1<j by have := (mem_Icc.mp hj).1; omega); omega
    · have hh := hn j (mem_Icc.mp hj).1; omega
  apply grid r hr g hg cut c0 cmp.monotone σ T hT (fun j hj i hi ↦ hc _ hj _ (mem_Ico.mpr ⟨by omega,by omega⟩)) hmass
  · intro j hj t ht
    have h1 := (mem_Icc.mp hj).1
    by_cases hh : j=1
    · simp [Pbin,hh] at ht
    have h2 : j-1∈Icc 1 J := mem_Icc.mpr ⟨by omega,(Nat.sub_le j 1).trans (mem_Icc.mp hj).2⟩
    have hC := hn (j-1) (mem_Icc.mp h2).1
    conv_rhs => rw [show cut (j-1)=(cut (j-1)-1)+1 by omega,W_step, last_r (j-1) h2,if_pos (by simpa [Pbin,hh,Nat.sub_add_cancel h1] using ht)]
  · intro j hj t ht
    have htlo := (mem_Ico.mp ht).1; have hthi := (mem_Ico.mp ht).2
    obtain ⟨h1,hmax⟩ := mem_Icc.mp hj
    by_cases hh : j=1
    · subst j
      norm_num [parA,parD,J,c0,W,width,eval]
    have h2 : j-1∈Icc 1 J := mem_Icc.mpr ⟨by omega,by omega⟩
    simp only [Pbin,hh,if_false] at htlo
    have htv : t=j := by omega
    have hC := hn (j-1) (mem_Icc.mp h2).1
    let a := j/2
    have ha : 1≤a := by dsimp [a]; omega
    have haj : a≤j-1 := by dsimp [a]; omega
    have hA : a∈Icc 1 J := mem_Icc.mpr ⟨ha,haj.trans (mem_Icc.mp h2).2⟩
    have hnA := hn a ha
    have hw := W_lower r g hg (cut (j-1)) t (fun i hi ↦ (hr (show i≤cut (j-1)-1 by omega)).trans (by rw [last_r (j-1) h2];omega))
    refine (lower_sum j hj).trans (le_trans ?_ hw)
    apply le_trans (by simpa only [Nat.sub_add_cancel h1] using block_lower g cut cmp.monotone (fun h ↦ (1:ℝ)/lowerCell h) hlow a (j-1) haj (mem_Icc.mp h2).2)
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ (hg i).1)
    intro i hi
    obtain ⟨hgi,hli⟩ := mem_Ico.mp hi
    have hP := last_r a hA
    have b1 := hr (show cut a - 1 ≤ i by omega)
    have b2 := hr (show cut a - 1 ≤ i-1 by omega)
    rw [hP] at b1 b2
    exact mem_filter.mpr ⟨mem_range.mpr hli, by dsimp [a] at b1 b2; omega, by dsimp [a] at b1 b2; omega⟩

#print axioms grid_mass
end Erdos970.CostPoly15
