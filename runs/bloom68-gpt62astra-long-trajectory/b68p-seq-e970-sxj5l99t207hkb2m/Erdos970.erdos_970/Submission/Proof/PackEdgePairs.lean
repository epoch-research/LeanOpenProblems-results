import Submission.Proof.BrunDefs

/-! # Charging actual noncoprime ordered pairs to prime rows -/

namespace Erdos970.Research.Brun.Pack
open Finset

/-- The sites, not their absolute values, must be distinct. Coordinates are
ordered: each undirected conflict gives two elements. -/
def conflictPairs (S : Finset ℤ) : Finset (ℤ × ℤ) :=
  (S ×ˢ S).filter (fun ij => ij.1 ≠ ij.2 ∧ ¬ ij.1.natAbs.Coprime ij.2.natAbs)

/-- Number of ordered conflict pairs on `S`. -/
def conflictCount (S : Finset ℤ) : ℕ := (conflictPairs S).card

/-- Witness for a conflict on an arbitrary integer translate. A common prime
divides the *nonzero difference*, so its size is strictly below `m` even
when the translate itself is unbounded. Both sites lie in its actual row. -/
theorem conflict_witness {y m : ℕ} {a i j : ℤ}
    (hi : i ∈ liv (Nat.primesLE y) 1 a m) (hj : j ∈ liv (Nat.primesLE y) 1 a m)
    (hne : i ≠ j) (hbad : ¬ i.natAbs.Coprime j.natAbs) :
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p < m ∧ i ∈ liv (Nat.primesLE y) p a m ∧ j ∈ liv (Nat.primesLE y) p a m := by
  obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  obtain ⟨hiI, -, hiavoid⟩ := mem_filter.mp hi
  obtain ⟨hjI, -, hjavoid⟩ := mem_filter.mp hj
  have hyp : y < p := lt_of_not_ge fun hle => hiavoid p (Nat.mem_primesLE.mpr ⟨hle, hp⟩) hpi
  have hdiff : (p : ℤ) ∣ i-j := dvd_sub (Int.natAbs_dvd_natAbs.mp (by simpa using hpi))
    (Int.natAbs_dvd_natAbs.mp (by simpa using hpj))
  have hpd : p ≤ (i-j).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiff)
  have hdist : (i-j).natAbs < m := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, abs_lt]
    obtain ⟨hi₀, hi₁⟩ := mem_Ico.mp hiI
    obtain ⟨hj₀, hj₁⟩ := mem_Ico.mp hjI
    omega
  exact ⟨p, hp, hyp, hpd.trans_lt hdist, mem_filter.mpr ⟨hiI, hpi, hiavoid⟩,
    mem_filter.mpr ⟨hjI, hpj, hjavoid⟩⟩

/-- Union bound on ordered conflicts by squared actual row counts. No
hypothesis about a modulus, cover, or choice of residue classes. -/
theorem conflict_count_le_rows (y m : ℕ) (a : ℤ) :
    conflictCount (liv (Nat.primesLE y) 1 a m) ≤
      ∑ p ∈ (Nat.primesBelow m).filter (y < ·), (liv (Nat.primesLE y) p a m).card^2 := by
  let P := (Nat.primesBelow m).filter (y < ·)
  let row := fun p => liv (Nat.primesLE y) p a m
  have hsub : conflictPairs (liv (Nat.primesLE y) 1 a m) ⊆ P.biUnion (fun p => row p ×ˢ row p) := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hm, hne, hbad⟩ := mem_filter.mp hij
    obtain ⟨hi, hj⟩ := mem_product.mp hm
    obtain ⟨p, hp, hyp, hpm, hi', hj'⟩ := conflict_witness hi hj hne hbad
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hpm, hp⟩, hyp⟩, mem_product.mpr ⟨hi', hj'⟩⟩
  calc
    _ ≤ (P.biUnion (fun p => row p ×ˢ row p)).card := card_le_card hsub
    _ ≤ ∑ p ∈ P, (row p ×ˢ row p).card := card_biUnion_le
    _ = _ := by simp only [card_product, sq, P, row]

end Erdos970.Research.Brun.Pack
