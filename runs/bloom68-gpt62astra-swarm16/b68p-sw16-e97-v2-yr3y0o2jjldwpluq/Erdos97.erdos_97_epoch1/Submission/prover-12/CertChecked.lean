import Submission.CertSparse

/-! # Validation of the integer quadratic-system certificate

All bounds in this module involve literal integers only and are checked by the kernel.
`isum` is a convenient primitive-recursive implementation of summation over `Fin n`.
-/

namespace E97Cert

set_option maxRecDepth 120000
set_option maxHeartbeats 0

def isum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => isum n f + f n

theorem sum_eq_isum (n : ℕ) (f : ℕ → ℤ) : (∑ i : Fin n, f i) = isum n f := by
  induction n with
  | zero => simp [isum]
  | succ n h => simpa [Fin.sum_univ_castSucc, isum] using congrArg (· + f n) h

def HC (i : Fin 56) : ℤ := ∑ j, H i j * C j
def LC (i : Fin 56) : ℤ := ∑ j, L i j * C j

theorem HC_eq (i : Fin 56) : HC i = isum 56 (fun j => Hz i j * Cz j) := sum_eq_isum 56 (fun j => Hz i j * Cz j)
theorem LC_eq (i : Fin 56) : LC i = isum 56 (fun j => Lz i j * Cz j) := sum_eq_isum 56 (fun j => Lz i j * Cz j)

theorem hIntH : ∀ i, (∑ j, |H i j|) ≤ (6:ℤ) := by
  have cert : ∀ i : Fin 56, isum 56 (fun j => |Hz i j|) ≤ (6:ℤ) := by decide +kernel
  intro i
  exact (sum_eq_isum 56 (fun j => |Hz i j|)).le.trans (cert i)

theorem hIntL : ∀ i, (∑ j, |L i j|) ≤ (6:ℤ) := by
  have cert : ∀ i : Fin 56, isum 56 (fun j => |Lz i j|) ≤ (6:ℤ) := by decide +kernel
  intro i
  exact (sum_eq_isum 56 (fun j => |Lz i j|)).le.trans (cert i)

theorem hIntK : ∀ i, (∑ j, |U i j|) ≤ (2:ℤ)^37 * (2^120) := by
  have cert : ∀ i : Fin 56, isum 56 (fun j => |Uz i j|) ≤ (2:ℤ)^37 * (2^120) := by decide +kernel
  intro i
  exact (sum_eq_isum 56 (fun j => |Uz i j|)).le.trans (cert i)

theorem hIntF : ∀ i, IF i = HC i ^ 2 + 3 * LC i ^ 2 - 4 * ((2:ℤ)^96)^2 := by
  simpa only [HC_eq, LC_eq, H, L] using (by decide +kernel : ∀ i : Fin 56,
    IF i = (isum 56 (fun j => Hz i j * Cz j))^2 + 3 * (isum 56 (fun j => Lz i j * Cz j))^2 - 4 * ((2:ℤ)^96)^2)

theorem hIntRaw : ∀ i, |IF i| * (2:ℤ)^92 ≤ ((2:ℤ)^96)^2 := by decide +kernel

theorem hIntRes : ∀ i, |∑ j, U i j * IF j| * (2:ℤ)^71 ≤ 2^120 * ((2:ℤ)^96)^2 := by
  have cert : ∀ i : Fin 56, |isum 56 (fun j => Uz i j * IFz j)| * (2:ℤ)^71 ≤ 2^120 * ((2:ℤ)^96)^2 := by decide +kernel
  intro i
  have he : (∑ j, U i j * IF j) = isum 56 (fun j => Uz i j * IFz j) := sum_eq_isum 56 (fun j => Uz i j * IFz j)
  rw [he]; exact cert i

private theorem hcData : ∀ i : Fin 56, HH i = isum 56 (fun k => Hz i k * Cz k) := by decide +kernel
private theorem lcData : ∀ i : Fin 56, LL i = isum 56 (fun k => Lz i k * Cz k) := by decide +kernel

theorem hIntJ : ∀ i j, IJ i j = 2 * HC i * H i j + 6 * LC i * L i j := by
  simpa only [HC_eq, LC_eq, ← hcData, ← lcData] using (by decide +kernel : ∀ i j : Fin 56,
    IJ i j = 2 * HH i * H i j + 6 * LL i * L i j)

private def scol : List ((Fin 56) × ℤ) → (Fin 56) → ℤ
  | [], _ => 0
  | (r, z) :: l, k => (if k = r then z else 0) + scol l k

private def sdot (f : Fin 56 → ℤ) : List ((Fin 56) × ℤ) → ℤ
  | [] => 0
  | (r, z) :: l => f r * z + sdot f l

private theorem sparse_dot_eq (f : Fin 56 → ℤ) (l : List ((Fin 56) × ℤ)) :
    ∑ k, f k * scol l k = sdot f l := by
  induction l with
  | nil => simp [sdot, scol]
  | cons x l h =>
    rcases x with ⟨r,z⟩
    simp [sdot, scol, mul_add, Finset.sum_add_distrib, h, mul_ite]

private theorem sparseJChecked : ∀ j k : Fin 56, IJ k j = scol (jSparse j) k := by
  decide +kernel

private def ez (i j : ℕ) : ℤ := (if i=j then (2:ℤ)^120*2^96 else 0) - sdot (fun k => Uz i k) (jSparse j)

private theorem hIntErrZ : ∀ i : Fin 56, 4 * isum 56 (fun j => |ez i j|) ≤ (2:ℤ)^120*2^96 := by
  decide +kernel

theorem hIntErr : ∀ i : Fin 56,
    4 * (∑ j : Fin 56, |(if i=j then (2:ℤ)^120*2^96 else 0) - ∑ k, U i k * IJ k j|) ≤ (2:ℤ)^120*2^96 := by
  intro i
  have he (j : Fin 56) : (∑ k, U i k * IJ k j) = sdot (fun k => Uz i k) (jSparse j) := by
    simp_rw [sparseJChecked j]; exact sparse_dot_eq (U i) (jSparse j)
  have h := hIntErrZ i
  rw [← sum_eq_isum 56 (fun j => |ez i j|)] at h
  simpa only [ez, Fin.val_inj, he] using h

end E97Cert
