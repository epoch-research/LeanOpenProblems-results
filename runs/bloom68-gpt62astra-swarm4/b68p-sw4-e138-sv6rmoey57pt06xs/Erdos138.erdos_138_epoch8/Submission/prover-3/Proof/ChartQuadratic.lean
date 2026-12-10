import Submission.Proof.ChartDefs

/-! Compression of the squared digit norm. A quadratic sequence is determined
by its three sample values at 0,1,2. Each sample is an integer in [0,m R²];
thus the radial exponent is six, independent of the number of digits. -/
namespace Erdos138.Bootstrap
open Finset

private theorem chartDig_bounds (T R i : ℕ) (hR : 0 < R) :
    0 ≤ dig T R i ∧ dig T R i < (R:ℤ) := by
  have hq : quotient T R (i+1) = quotient T R i / (R:ℤ) := by
    simp only [quotient,pow_succ,←div_div,Int.floor_div_natCast]
  have hd : dig T R i = quotient T R i % (R:ℤ) := by
    unfold dig; rw [hq]; linarith only [Int.emod_add_mul_ediv (quotient T R i) (R:ℤ)]
  rw [hd]; exact ⟨Int.emod_nonneg _ (by exact_mod_cast hR.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hR)⟩

theorem chartNorm_bounds (m R T : ℕ) (hR : 0 < R) :
    digitNorm T R m ∈ Icc (0:ℤ) ((m*R^2:ℕ):ℤ) := by
  apply mem_Icc.mpr
  refine ⟨sum_nonneg (fun _ _ ↦ sq_nonneg _), ?_⟩
  calc digitNorm T R m ≤ ∑ _i ∈ range m, (R:ℤ)^2 := by
         apply sum_le_sum; intro i _; obtain ⟨hl,hu⟩ := chartDig_bounds T R i hR; gcongr
       _ = _ := by simp

/-- On a digit-affine row every norm is the integer quadratic interpolant of
three bounded samples. The finite library is shared by ALL such rows. -/
theorem chartNorm_library (m R k : ℕ) (hR : 0 < R) (hk : 2 < k) :
    ∃ N : Finset (Fin k → ℤ), N.card ≤ (m+1)^3*R^6 ∧
      ∀ s : Fin k → ℕ, (∀ i ∈ range m, ∃ u v : ℤ, ∀ j : Fin k, dig (s j) R i = u+(j.val:ℤ)*v) →
        (fun j : Fin k ↦ digitNorm (s j) R m) ∈ N := by
  classical
  let I := Icc (0:ℤ) ((m*R^2:ℕ):ℤ)
  let f (t : ℤ × ℤ × ℤ) (j : Fin k) :=
    (((j.val:ℤ)-1)*((j.val:ℤ)-2)*t.1 - 2*(j.val:ℤ)*((j.val:ℤ)-2)*t.2.1 +
      (j.val:ℤ)*((j.val:ℤ)-1)*t.2.2)/2
  refine ⟨(I ×ˢ I ×ˢ I).image f, card_image_le.trans ?_, fun s h ↦ ?_⟩
  · have hI : I.card = m*R^2+1 := by rw [Int.card_Icc,sub_zero,←Nat.cast_one,←Nat.cast_add]; rfl
    have h1 : 1 ≤ R^2 := one_le_pow₀ hR
    have hb : I.card ≤ (m+1)*R^2 := by rw [hI,add_mul,one_mul]; omega
    calc (I ×ˢ I ×ˢ I).card = I.card^3 := by simp [pow_succ,mul_assoc]
         _ ≤ ((m+1)*R^2)^3 := Nat.pow_le_pow_left hb _
         _ = _ := by rw [mul_pow, ←pow_mul]
  · let i0 : Fin k := ⟨0,by omega⟩
    let i1 : Fin k := ⟨1,by omega⟩
    let i2 : Fin k := ⟨2,hk⟩
    let S (j : Fin k) := digitNorm (s j) R m
    refine mem_image.mpr ⟨(S i0,S i1,S i2),mem_product.mpr ⟨chartNorm_bounds _ _ _ hR,
      mem_product.mpr ⟨chartNorm_bounds _ _ _ hR,chartNorm_bounds _ _ _ hR⟩⟩,?_⟩
    funext j
    have hsum (i : ℕ) (hi : i ∈ range m) :
        ((j.val:ℤ)-1)*((j.val:ℤ)-2)*dig (s i0) R i ^2 - 2*(j.val:ℤ)*((j.val:ℤ)-2)*dig (s i1) R i ^2 +
          (j.val:ℤ)*((j.val:ℤ)-1)*dig (s i2) R i ^2 = 2*dig (s j) R i ^2 := by
      obtain ⟨u,v,hv⟩ := h i hi
      simp only [hv,i0,i1,i2,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]; ring
    have hh := sum_congr (s₁:=range m) rfl hsum
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum] at hh
    change ((↑j.val-1)*(↑j.val-2)*S i0 - 2*↑j.val*(↑j.val-2)*S i1 + ↑j.val*(↑j.val-1)*S i2)/2 = S j
    change (↑j.val-1)*(↑j.val-2)*S i0 - 2*↑j.val*(↑j.val-2)*S i1 + ↑j.val*(↑j.val-1)*S i2=2*S j at hh
    rw [hh,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]

end Erdos138.Bootstrap
