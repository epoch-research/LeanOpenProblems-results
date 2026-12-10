import Submission.ExactData

/-! Certification on integer numerators of the inverse Jacobian. -/
namespace E97Cert

def zsum (f : Nat → Int) : Nat → Int
| 0 => 0
| n+1 => zsum f n + f n

lemma zsum_eq (f : Nat → Int) (n : Nat) : zsum f n = ∑ i : Fin n, f ↑i := by
  induction n with
  | zero => simp [zsum]
  | succ n h => rw [zsum, Fin.sum_univ_castSucc, h]; rfl

def zdot (f g : Nat → Int) := zsum (fun j ↦ if f j=0 then 0 else f j*g j) 56
lemma zdot_eq (f g : Nat → Int) : zdot f g = ∑ i : Fin 56, f i * g i := by
  rw [zdot,zsum_eq]; apply Finset.sum_congr rfl; intro j _; split_ifs with h <;> simp [*]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hW : W > 0 := by decide +kernel

theorem hIF : ∀ i, IF i = (zdot (Hz i) Cz)^2+3*(zdot (Lz i) Cz)^2-4*(2^96)^2 := by decide +kernel

theorem hIJ : ∀ i j, IJ i j = 2*zdot (Hz i) Cz * H i j+6*zdot (Lz i) Cz * L i j := by decide +kernel

theorem hJA : ∀ i j : Fin 56, zdot (IJz i) (fun k => Az k j) = (if i=j then W else 0) := by decide +kernel

theorem hrowH : ∀ i : Fin 56, zsum (fun j => |Hz i j|) 56 ≤ 6 := by decide +kernel

theorem hrowL : ∀ i : Fin 56, zsum (fun j => |Lz i j|) 56 ≤ 4 := by decide +kernel

theorem hrowA : ∀ i : Fin 56, 2^96 * zsum (fun j => |Az i j|) 56 ≤ W * 2^37 := by decide +kernel

theorem hAF : ∀ i : Fin 56, 2*2^48 * |zdot (Az i) IFz| ≤ W * 2^96 := by decide +kernel
end E97Cert
