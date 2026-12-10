import Submission.CertDataExtra

/-! # Checks of integer data for the quantitative root criterion -/
namespace E97Cert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
private def acc (f : Nat → ℤ) : Nat → ℤ
  | 0 => 0
  | n+1 => acc f n + f n
private def ball (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => ball f n && f n
private theorem of_ball {f : Nat → Bool} {n i : Nat} (hn : ball f n) (hi : i<n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [ball, Bool.and_eq_true] at hn
    by_cases h : i=n
    · simpa [h] using hn.2
    · exact ih hn.1 (by omega)
private theorem acc_fin (f : Nat → ℤ) (n : Nat) : acc f n = ∑ k : Fin n, f k.val := by
  induction n with
  | zero => simp [acc]
  | succ n ih => simp [acc, Fin.sum_univ_castSucc, ih]
private def hh (i : Nat) := acc (fun k => Hz i k * Cz k) 56
private def ll (i : Nat) := acc (fun k => Lz i k * Cz k) 56
private def err (i j : Nat) := (if i=j then ((2^120:ℤ)*2^96) else 0) - acc (fun k => if IJz k j=0 then 0 else Uz i k * IJz k j) 56
def HC (i : Fin 56) := ∑ k, H i k * C k
def LC (i : Fin 56) := ∑ k, L i k * C k
private theorem eqhh (i : Fin 56) : hh i = HC i := acc_fin ..
private theorem eqll (i : Fin 56) : ll i = LC i := acc_fin ..
private theorem ck_h : ball (fun i => decide (acc (fun k => |Hz i k|) 56 ≤ 6)) 56 := by decide +kernel
private theorem ck_l : ball (fun i => decide (acc (fun k => |Lz i k|) 56 ≤ 6)) 56 := by decide +kernel
private theorem ck_u : ball (fun i => decide (acc (fun k => |Uz i k|) 56 ≤ 2^37*(2^120:ℤ))) 56 := by decide +kernel
theorem hIntH (i : Fin 56) : ∑ k, |H i k| ≤ 6 := by
  simpa only [acc_fin, H, L, U, IF] using (of_decide_eq_true (of_ball ck_h i.isLt))
theorem hIntL (i : Fin 56) : ∑ k, |L i k| ≤ 6 := by
  simpa only [acc_fin, H, L, U, IF] using (of_decide_eq_true (of_ball ck_l i.isLt))
theorem hIntK (i : Fin 56) : ∑ k, |U i k| ≤ 2^37*(2^120:ℤ) := by
  simpa only [acc_fin, H, L, U, IF] using (of_decide_eq_true (of_ball ck_u i.isLt))
private theorem ck_f : ball (fun i => decide (IFz i = (hh i)^2+3*(ll i)^2-4*(2^96:ℤ)^2)) 56 := by decide +kernel
private theorem ck_j : ball (fun i => ball (fun j => decide (IJz i j = 2*hh i*Hz i j + 6*ll i*Lz i j)) 56) 56 := by decide +kernel
theorem hIntF (i : Fin 56) : IF i = (HC i)^2 + 3*(LC i)^2-4*(2^96:ℤ)^2 := by
  rw [← eqhh, ← eqll]; exact of_decide_eq_true (of_ball ck_f i.isLt)
theorem hIntJ (i j : Fin 56) : IJ i j = 2*(HC i)*H i j + 6*(LC i)*L i j := by
  rw [← eqhh, ← eqll]
  have h1 : ball (fun j => decide (IJz i j = 2*hh i*Hz i j + 6*ll i*Lz i j)) 56 := of_ball (f := fun i => ball (fun j => decide (IJz i j = 2*hh i*Hz i j + 6*ll i*Lz i j)) 56) ck_j i.isLt
  exact of_decide_eq_true (of_ball h1 j.isLt)
private theorem ck_e : ball (fun i => decide (4*acc (fun j => |err i j|) 56 ≤ (2^120:ℤ)*2^96)) 56 := by decide +kernel
private theorem eqerr (i j : Fin 56) : err i j = (if i=j then ((2^120:ℤ)*2^96) else 0) - ∑ k, U i k * IJ k j := by
  simp only [err, acc_fin, ← Fin.ext_iff, U, IJ]; congr! 2 with k; split_ifs with h <;> simp_all only [mul_zero]
theorem hIntErr (i : Fin 56) : 4*(∑ j, |(if i=j then (2^120:ℤ)*2^96 else 0) - ∑ k, U i k * IJ k j|) ≤ (2^120:ℤ)*2^96 := by
  simp only [← eqerr]; simpa only [acc_fin, H, L, U, IF] using (of_decide_eq_true (of_ball ck_e i.isLt))
private theorem ck_r : ball (fun i => decide (|acc (fun k => Uz i k * IFz k) 56| *2^71 ≤ (2^120:ℤ)*(2^96)^2)) 56 := by decide +kernel
theorem hIntRes (i : Fin 56) : |∑ j, U i j * IF j| *2^71 ≤ (2^120:ℤ)*(2^96)^2 := by
  simpa only [acc_fin, H, L, U, IF] using (of_decide_eq_true (of_ball ck_r i.isLt))
end E97Cert
