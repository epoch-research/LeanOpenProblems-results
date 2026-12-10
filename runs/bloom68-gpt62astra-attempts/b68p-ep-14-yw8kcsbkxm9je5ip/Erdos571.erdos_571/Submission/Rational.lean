import Submission.Upper.Threshold
import Submission.Upper.Theta

/-! # Rational parameters for the single-graph witnesses

Write `2 - α = u/b` in lowest terms. Densification reduces `b` to
`u + p`, where `p` is the residue of `b - u` modulo `u`. A second
Euclidean division `u + p = k*p + m` gives exactly the interval-template
parameters. Zero residues correspond to complete bipartite or theta graphs.
-/

namespace Erdos571
open Densify

/-- Realize the exponent given by a reduced positive ratio not exceeding one. -/
theorem realized_ratio {u b : ℕ} (hu : 0 < u) (hb : u ≤ b) (cop : Nat.Coprime u b) :
    Realized (2 - (u : ℚ)/b) := by
  let p := (b-u)%u
  let q := (b-u)/u
  have eq : u + (p + u*q) = b := by
    rw [show p + u*q = b-u from Nat.mod_add_div ..]; omega
  have le : p < u := Nat.mod_lt _ hu
  by_cases zero : p = 0
  · have eq' : b = u*(1+q) := by rw [← eq,zero]; ring
    obtain rfl : u = 1 := cop.eq_one_of_dvd ⟨1+q,eq'⟩
    simpa using realized_two_sub_unit b (by omega)
  have hp : 0 < p := Nat.pos_of_ne_zero zero
  apply Witness.realized _ hu hb
  apply witness_of_residue hb
  change Witness u (u+p)
  let k := (u+p)/p
  let m := (u+p)%p
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hm : m < p := Nat.mod_lt _ hp
  have eq' : k*p+m = u+p := by simpa [Nat.add_comm, Nat.mul_comm, k, m] using Nat.mod_add_div (u+p) p
  by_cases mz : m = 0
  · have dv : p ∣ u+p := Nat.dvd_of_mod_eq_zero mz
    have du : p ∣ u := (Nat.dvd_add_left (dvd_refl p)).mp dv
    have db : p ∣ b := eq ▸ dvd_add du (dvd_add (dvd_refl p) (du.trans (dvd_mul_right ..)))
    have one : p = 1 := Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd du db)
    rw [one]
    exact (show Witness ((u+1)-1) (u+1) from Theta.reciprocal_witness (u+1) (by omega))
  · let h := m-1
    have hm' : h+1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr mz)
    have hpriv : (k-1)*p+(h+1) = u := by
      have hu' := Hub.Farey.inner_add_p (p := p) (h := h) hk
      rw [hm',eq'] at hu'; omega
    have hden : k*p+(h+1) = u+p := hm' ▸ eq'
    simpa only [hpriv,hden] using Hub.Farey.sparse_witness (h := h) (p := p) (by omega) hk

/-- Every rational exponent in the specified range has a single finite
bipartite witness, independent of the size of the host graph. -/
theorem realized_all (α : ℚ) (hl : 1 ≤ α) (hh : α < 2) : Realized α := by
  let β := 2-α
  have hpos : 0 < β := sub_pos.mpr hh
  have hle : β ≤ 1 := by dsimp [β]; linarith
  have hnum : 0 < β.num := Rat.num_pos.mpr hpos
  have he : (β.num.natAbs : ℤ) = β.num := Int.natAbs_of_nonneg hnum.le
  have hcast : ((β.num.natAbs : ℕ) : ℚ) = (β.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ℚ)) he
  have hratio : (β.num.natAbs : ℚ) / β.den = β := hcast ▸ β.num_div_den
  have hn : 0 < β.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  have hb : β.num.natAbs ≤ β.den := by
    exact_mod_cast (div_le_one₀ (Nat.cast_pos.mpr β.pos)).mp (hratio.trans_le hle)
  have halt : 2 - (β.num.natAbs : ℚ) / β.den = α := by rw [hratio]; dsimp [β]; ring
  exact halt ▸ realized_ratio hn hb β.reduced

end Erdos571
