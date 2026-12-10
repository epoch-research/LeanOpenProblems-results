import Submission.Periodic12

namespace Erdos66.PeriodicTransfer
open Finset

/-- The total variation of the product of a nonnegative decreasing and a
nonnegative increasing sequence is at most twice the product of their suprema. -/
lemma prod_total_variation {L R : ℕ → ℝ} {m : ℕ}
    (hL : AntitoneOn L (Set.Iic m)) (hR : MonotoneOn R (Set.Iic m))
    (hLn : ∀ j ≤ m, 0 ≤ L j) (hRn : ∀ j ≤ m, 0 ≤ R j) :
    ∑ j ∈ range m, |L (j+1)*R (j+1)-L j*R j| ≤ 2*L 0*R m := by
  calc _ ≤ ∑ j ∈ range m, ((L j-L (j+1))*R m + L 0*(R (j+1)-R j)) := by
            apply sum_le_sum; intro j hj
            simp only [mem_range] at hj
            have ha := hL (show j∈Set.Iic m from Nat.le_of_lt hj) (show j+1∈Set.Iic m from hj) (by omega)
            have hb := hR (show j∈Set.Iic m from Nat.le_of_lt hj) (show j+1∈Set.Iic m from hj) (by omega)
            have hc := hL (show 0∈Set.Iic m from Nat.zero_le _) (show j∈Set.Iic m from Nat.le_of_lt hj) (by omega)
            have hd := hR (show j+1∈Set.Iic m from hj) (Set.mem_Iic.mpr (Nat.le_refl m)) hj
            have hdecomp : L (j+1)*R (j+1)-L j*R j = -(L j-L (j+1))*R (j+1)+L j*(R (j+1)-R j) := by ring
            rw [hdecomp]
            refine (abs_add_le ..).trans ?_
            rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (hRn _ hj),
              abs_mul, abs_of_nonneg (hLn _ (Nat.le_of_lt hj)), abs_of_nonneg (sub_nonneg.mpr hb)]
            exact add_le_add (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ha))
              (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hb))
       _ = (L 0-L m)*R m + L 0*(R m-R 0) := by
             rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_range_sub', sum_range_sub]
       _ ≤ _ := by nlinarith [mul_nonneg (hLn m le_rfl) (hRn m le_rfl), mul_nonneg (hLn 0 (Nat.zero_le _)) (hRn 0 (Nat.zero_le _))]

/-- A general partial summation bound for a product envelope. -/
lemma partial_sum_envelope {u L R : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (m : ℕ)
    (hL : AntitoneOn L (Set.Iic m)) (hR : MonotoneOn R (Set.Iic m))
    (hLn : ∀ j ≤ m, 0 ≤ L j) (hRn : ∀ j ≤ m, 0 ≤ R j)
    (hu : ∀ j ≤ m+1, |∑ i ∈ range j, u i| ≤ C) :
    |∑ i ∈ range (m+1), L i*R i*u i| ≤ 3*C*L 0*R m := by
  have hpp := sum_range_by_parts (fun i ↦ L i*R i) u (m+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hpp
  rw [hpp]
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hLn m le_rfl) (hRn m le_rfl))]
  have hleft : L m*R m*|∑ i ∈ range (m+1),u i| ≤ L 0*R m*C :=
    mul_le_mul (mul_le_mul_of_nonneg_right (hL (Set.mem_Iic.mpr (Nat.zero_le m)) (Set.mem_Iic.mpr (Nat.le_refl m)) (Nat.zero_le _)) (hRn m le_rfl))
      (hu _ le_rfl) (abs_nonneg _) (mul_nonneg (hLn 0 (Nat.zero_le _)) (hRn m le_rfl))
  have hright : |∑ k ∈ range m, (L (k+1)*R (k+1)-L k*R k)*∑ i ∈ range (k+1), u i| ≤
      (2*L 0*R m)*C := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc _ ≤ ∑ k ∈ range m, |L (k+1)*R (k+1)-L k*R k| * C := by
              apply sum_le_sum; intro k hk; simp at hk
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu _ (by omega)) (abs_nonneg _)
         _ = (∑ k ∈ range m, |L (k+1)*R (k+1)-L k*R k|)*C := (sum_mul _ _ _).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right (prod_total_variation hL hR hLn hRn) hC
  linarith

/-- Weighted periodic-to-real mean estimate on an interval. Monotonicity of the
two weight envelopes is needed only on this very interval. -/
theorem block_mean_error_envelope {f L R : ℕ → ℝ} {P : ℕ} (hP : 0 < P)
    (hper : Function.Periodic f P) (hf : ∀ j, 0 ≤ f j) (a m : ℕ)
    (hL : AntitoneOn L (Set.Icc a (a+m))) (hR : MonotoneOn R (Set.Icc a (a+m)))
    (hLn : ∀ j, 0 ≤ L j) (hRn : ∀ j, 0 ≤ R j) :
    |block (fun i ↦ L i*R i*f i) a (m+1) - (block f 0 P / P)*block (fun i ↦ L i*R i) a (m+1)| ≤
      3*block f 0 P*L a*R (a+m) := by
  let A := block f 0 P/(P:ℝ)
  have hpre (j : ℕ) : |∑ i ∈ range j, (f (a+i) - A)| ≤ block f 0 P := by
    simpa [block, A, sum_sub_distrib] using block_mean_error hP hper hf a j
  have hbell := partial_sum_envelope (u:=fun i ↦ f (a+i)-A) (L:=fun i ↦ L (a+i))
    (R:=fun i ↦ R (a+i)) (block_nonneg hf 0 P) m
    (fun j hj k hk hjk ↦ hL ⟨Nat.le_add_right .., by simpa using hj⟩ ⟨Nat.le_add_right .., by simpa using hk⟩ (by omega))
    (fun j hj k hk hjk ↦ hR ⟨Nat.le_add_right .., by simpa using hj⟩ ⟨Nat.le_add_right .., by simpa using hk⟩ (by omega))
    (fun j _ ↦ hLn _) (fun j _ ↦ hRn _) (fun j _ ↦ hpre j)
  simp only [Nat.add_zero] at hbell
  convert hbell using 3
  unfold block A
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro i hi; simp only [block, Nat.zero_add]; ring

private noncomputable def ell (n : ℕ) : ℝ := Real.sqrt (Real.log (n+1:ℝ))

private lemma ell_nonneg (n : ℕ) : 0 ≤ ell n := Real.sqrt_nonneg _

private lemma ell_mono : Monotone ell := by
  intro x y hxy; unfold ell; gcongr

private lemma ell_sq (n : ℕ) : ell n * ell n = Real.log (n+1:ℝ) := by
  apply Real.mul_self_sqrt; exact Real.log_nonneg (by simp)

/-- Archimedean 'target coverage' built from a decreasing `1/√n` envelope.
The test sequence in `ArchWeights` satisfies all these envelope assumptions. -/
noncomputable def profile (A : ℕ → ℝ) (x : ℕ) : ℝ := A x * Real.sqrt (Real.log (x+1:ℝ))

/-- Uniform cumulative discrepancy for a single pair of rescaled bins under
the archimedean envelope.  Exact even when the interval contains only one point. -/
theorem block_arch_error {f A : ℕ → ℝ} {P : ℕ}
    (hP : 0 < P) (hper : Function.Periodic f P) (hf : ∀ j, 0 ≤ f j)
    (hA : Antitone A) (hAn : ∀ j, 0 ≤ A j) (hAb : ∀ j, A j ≤ 1/Real.sqrt (j+1:ℝ))
    (a m n : ℕ) (hend : a+m ≤ n) :
    let v := fun i ↦ profile A i * profile A (n-i)
    |block (fun i ↦ v i * f i) a (m+1) - (block f 0 P/P)*block v a (m+1)| ≤
      3*block f 0 P * (Real.log (n+1:ℝ) / (Real.sqrt (a+1:ℝ)*Real.sqrt ((n-(a+m):ℕ)+1:ℝ))) := by
  intro v
  let L := fun i ↦ A i * ell (n-i)
  let R := fun i ↦ A (n-i) * ell i
  have hh : ∀ i, v i = L i * R i := by intro; dsimp [v,L,R,profile,ell]; ring
  have hL : Antitone L := by
    intro x y h; exact mul_le_mul (hA h) (ell_mono (by omega)) (ell_nonneg _) (hAn _)
  have hR : Monotone R := by
    intro x y h; exact mul_le_mul (hA (by omega)) (ell_mono h) (ell_nonneg _) (hAn _)
  have hE := block_mean_error_envelope hP hper hf a m (hL.antitoneOn _) (hR.monotoneOn _)
    (fun i ↦ mul_nonneg (hAn _) (ell_nonneg _)) (fun i ↦ mul_nonneg (hAn _) (ell_nonneg _))
  rw [show v = (fun i ↦ L i * R i) from funext hh]; apply hE.trans
  have h : L a*R (a+m) ≤ (1/Real.sqrt (a+1:ℝ) * ell n) * (1/Real.sqrt ((n-(a+m):ℕ)+1:ℝ) * ell n) :=
    mul_le_mul (mul_le_mul (hAb _) (ell_mono (Nat.sub_le ..)) (ell_nonneg _) (by positivity))
      (mul_le_mul (hAb _) (ell_mono hend) (ell_nonneg _) (by positivity))
      (mul_nonneg (hAn _) (ell_nonneg _)) (by exact mul_nonneg (by positivity) (ell_nonneg _))
  have heq : (1/Real.sqrt (a+1:ℝ) * ell n) * (1/Real.sqrt ((n-(a+m):ℕ)+1:ℝ) * ell n) =
      Real.log (n+1:ℝ) / (Real.sqrt (a+1:ℝ)*Real.sqrt ((n-(a+m):ℕ)+1:ℝ)) := by
    rw [← ell_sq]; ring
  calc _ = (3*block f 0 P)*(L a * R (a+m)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans_eq heq) (mul_nonneg (by norm_num) (block_nonneg hf ..))

/-- Flat modular means convert into ordinary archimedean means, uniformly over
cuts where the two summands are both ≥ `cut`. The template has already been
scaled by the inverse product of its two densities. -/
theorem block_arch_error_normalized {f A : ℕ → ℝ} {P : ℕ} {ρ : ℝ}
    (hP : 0<P) (hper : Function.Periodic f P) (hf : ∀ j, 0 ≤ f j)
    (hflat : |block f 0 P/(P:ℝ)-1| ≤ ρ)
    (hA : Antitone A) (hAn : ∀ j, 0 ≤ A j) (hAb : ∀ j, A j ≤ 1/Real.sqrt (j+1:ℝ))
    {a ℓ n cut : ℕ} (hend : a+ℓ ≤ n+1) (hleft : cut ≤ a) (hright : cut+(a+ℓ) ≤ n+1) :
    let v := fun i ↦ profile A i * profile A (n-i)
    |block (fun i ↦ v i * f i) a ℓ - block v a ℓ| ≤
      ρ*block v a ℓ + 3*(1+ρ)*(P:ℝ)/(cut+1:ℝ)*Real.log (n+1:ℝ) := by
  intro v
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hflat
  have hlog : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by simp)
  have hnn : ∀ i, 0 ≤ v i := by
    intro i; exact mul_nonneg (mul_nonneg (hAn _) (Real.sqrt_nonneg _)) (mul_nonneg (hAn _) (Real.sqrt_nonneg _))
  cases ℓ with
  | zero => simp; positivity
  | succ m =>
    let u := fun i ↦ v i*f i
    have hμ := (div_le_iff₀ (show 0 < (P:ℝ) by exact_mod_cast hP)).mp
      (show block f 0 P / (P:ℝ) ≤ 1+ρ by linarith [(abs_le.mp hflat).2])
    have h1 := block_arch_error hP hper hf hA hAn hAb a m n (by omega)
    change |block u a (m+1) - block f 0 P/P * block v a (m+1)| ≤ _ at h1
    have hcut : (cut+1:ℝ) ≤ Real.sqrt (a+1:ℝ)*Real.sqrt ((n-(a+m):ℕ)+1:ℝ) := by
      calc _ = Real.sqrt (cut+1:ℝ)*Real.sqrt (cut+1:ℝ) := (Real.mul_self_sqrt (by positivity)).symm
           _ ≤ _ := by
              apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              · apply Real.sqrt_le_sqrt; exact_mod_cast (Nat.add_le_add_right hleft 1)
              · apply Real.sqrt_le_sqrt; exact_mod_cast (show cut+1 ≤ n-(a+m)+1 by omega)
    have h2 := mul_le_mul_of_nonneg_right hflat (block_nonneg hnn a (m+1))
    have ht := abs_sub_le (block u a (m+1)) (block f 0 P/P * block v a (m+1)) (block v a (m+1))
    rw [show block f 0 P / P * block v a (m+1) - block v a (m+1) = (block f 0 P / P - 1)*block v a (m+1) by ring,
        abs_mul, abs_of_nonneg (block_nonneg hnn _ _)] at ht
    have hB := mul_le_mul
      (mul_le_mul_of_nonneg_left hμ (by norm_num : (0:ℝ) ≤ 3))
      (div_le_div_of_nonneg_left hlog (by positivity) hcut)
      (div_nonneg hlog (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (by positivity)
    change |block u a (m+1) - block v a (m+1)| ≤ _
    apply ht.trans
    apply (add_le_add (h1.trans hB) h2).trans
    apply le_of_eq; ring

/-- Summing normalized error bounds on finitely many stage-pair intervals.
Each local bin error is either relative or an additive cut-boundary term. -/
lemma sum_bin_errors {ι : Type*} (bins : Finset ι) {x v b : ι → ℝ} {ρ : ℝ}
    (h : ∀ i ∈ bins, |x i - v i| ≤ ρ*v i + b i) :
    |(∑ i ∈ bins, x i) - ∑ i ∈ bins, v i| ≤ ρ*(∑ i ∈ bins,v i) + ∑ i ∈ bins,b i := by
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum h)

end Erdos66.PeriodicTransfer
