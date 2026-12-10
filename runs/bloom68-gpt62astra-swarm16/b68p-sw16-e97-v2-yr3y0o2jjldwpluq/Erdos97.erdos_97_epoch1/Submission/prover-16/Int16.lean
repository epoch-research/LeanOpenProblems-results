import Submission.SpData16
/-! Kernel-checked integer bounds for the isolated quadratic system. -/
namespace E97Cert
set_option maxHeartbeats 0
set_option maxRecDepth 50000

/-- Direct recursive integer sum, for checking the inequalities. -/
def isum (f : Nat → Int) : Nat → Int
| 0 => 0
| n + 1 => isum f n + f n

theorem isum_eq (f : Nat → Int) (n : Nat) : isum f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum, ih, Fin.sum_univ_castSucc]; rfl

abbrev n := Fin 56

theorem hHC : ∀ i : n, (∑ j : n, H i j * C j) = HC i := by
  have check : ∀ i : n, isum (fun k => Hz i k * Cz k) 56 = HC i := by decide +kernel
  simpa only [isum_eq, H,L,C,U,IF] using check

theorem hLC : ∀ i : n, (∑ j : n, L i j * C j) = LC i := by
  have check : ∀ i : n, isum (fun k => Lz i k * Cz k) 56 = LC i := by decide +kernel
  simpa only [isum_eq, H,L,C,U,IF] using check

theorem irH : ∀ i : n, ∑ j : n, |H i j| ≤ 6 := by
  have check : ∀ i : n, isum (fun k => |Hz i k|) 56 ≤ 6 := by decide +kernel
  simpa only [isum_eq, H,L,C,U,IF] using check

theorem irL : ∀ i : n, ∑ j : n, |L i j| ≤ 4 := by
  have check : ∀ i : n, isum (fun k => |Lz i k|) 56 ≤ 4 := by decide +kernel
  simpa only [isum_eq, H,L,C,U,IF] using check

theorem irU : ∀ i : n, ∑ j : n, |U i j| ≤ 2^157 := by
  have check : ∀ i : n, isum (fun k => |Uz i k|) 56 ≤ 2^157 := by decide +kernel
  simpa only [isum_eq, H,L,C,U,IF] using check

theorem irF : ∀ i : n, IF i = HC i ^ 2 + 3*LC i^2 - 4*2^192 := by decide +kernel

theorem irJ : ∀ i j : n, IJ i j = 2*HC i*H i j + 6*LC i*L i j := by decide +kernel

theorem irCorr : ∀ i : n, |∑ j : n, U i j * IF j| ≤ 2^241 := by
  have check : ∀ i : n, |isum (fun k => Uz i k * IFz k) 56| ≤ 2^241 := by decide +kernel
  simpa only [isum_eq, H,L,C,U,IF] using check

def jf (i j : n) (k : Fin 4) : Int := if i = IX j k then IW j k else 0

theorem jexpand : ∀ i j : n, IJ i j = ∑ k : Fin 4, jf i j k := by
  have check : ∀ i j : n, IJ i j = jf i j 0 + jf i j 1 + jf i j 2 + jf i j 3 := by decide +kernel
  intro i j; rw [check, Fin.sum_univ_four]

def piece (i j : n) (k : Fin 4) : Int := U i (IX j k) * IW j k

theorem jdote (i j : n) : ∑ l : n, U i l * IJ l j = ∑ k : Fin 4, piece i j k := by
  simp_rw [jexpand, Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
  simp [jf, mul_ite, piece]

theorem irErr : ∀ i j : n, 224 * |(if i=j then 2^216 else 0) - ∑ k : n, U i k * IJ k j| ≤ 2^216 := by
  have check : ∀ i j : n, 224 * |(if i=j then 2^216 else 0) - (piece i j 0 + piece i j 1 + piece i j 2 + piece i j 3)| ≤ 2^216 := by decide +kernel
  intro i j; simpa [jdote, Fin.sum_univ_four, add_assoc] using check i j

end E97Cert
