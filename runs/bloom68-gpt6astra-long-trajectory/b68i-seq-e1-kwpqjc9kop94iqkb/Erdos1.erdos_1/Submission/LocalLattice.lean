import Submission.LocalCarry
import Submission.LocalIndex
import Submission.LocalParity

/-! The full subgroup preimage and its parity-block realization. -/

open scoped BigOperators

namespace Erdos1Disproof.Local

abbrev PairVec (r : ℕ) := (Fin r × Fin 2) → ℤ

/-- The physical labels in paired coordinates. -/
def pairLabel {r : ℕ} (j : Fin r × Fin 2) : Plane :=
  if j.2 = 0 then a j.1.val else -a j.1.val - (2 : ℤ) • prev j.1.val

@[simp] theorem pairLabel_first {r : ℕ} (i : Fin r) : pairLabel (i, 0) = a i.val := by
  simp [pairLabel]

@[simp] theorem pairLabel_second {r : ℕ} (i : Fin r) :
    pairLabel (i, 1) = -a i.val - (2 : ℤ) • prev i.val := by simp [pairLabel]

/-- The syndrome is a homomorphism on the whole integer coordinate group. -/
def syndrome (r : ℕ) : PairVec r →+ Plane where
  toFun z := ∑ j, z j • pairLabel j
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

@[simp] theorem syndrome_single {r : ℕ} (j : Fin r × Fin 2) (m : ℤ) :
    syndrome r (Pi.single j m) = m • pairLabel j := by
  simp [syndrome, Pi.single_apply]

theorem syndrome_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (syndrome (n + 1)) := by
  intro x
  let j0 : Fin (n + 1) × Fin 2 := (0, 0)
  let j1 : Fin (n + 1) × Fin 2 := (⟨1, by omega⟩, 0)
  refine ⟨Pi.single j0 (x 0) + Pi.single j1 (x 1), ?_⟩
  rw [map_add, syndrome_single, syndrome_single]
  ext i
  fin_cases i <;> simp [j0, j1, Pi.add_apply]

/-- No chosen relation alphabet is closed by hand: this is a full subgroup preimage. -/
def lattice (n : ℕ) : AddSubgroup (PairVec (n + 1)) :=
  (period n).comap (syndrome (n + 1))

theorem lattice_index (n : ℕ) (hn : 1 ≤ n) : (lattice n).index = (period n).index :=
  (period n).index_comap_of_surjective (syndrome_surjective hn)

theorem lattice_finiteIndex (n : ℕ) (hn : 1 ≤ n) : (lattice n).FiniteIndex := by
  refine ⟨?_⟩
  rw [lattice_index n hn]
  exact (period_finiteIndex n).index_ne_zero

@[simp] theorem chi_pairLabel {r : ℕ} (j : Fin r × Fin 2) : chi (pairLabel j) = 1 := by
  rcases j with ⟨i, j⟩
  fin_cases j
  · simp
  · change chi (pairLabel (i, 1)) = 1
    rw [pairLabel_second, map_sub, map_neg, map_zsmul, chi_a]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp only [zsmul_eq_mul, Int.cast_ofNat, h2, zero_mul, sub_zero]
    decide

theorem lattice_even (n : ℕ) (z : PairVec (n + 1)) (hz : z ∈ lattice n) :
    (2 : ℤ) ∣ ∑ j, z j := by
  have hh : chi (syndrome (n + 1) z) = 0 := chi_period hz
  change chi (∑ j, z j • pairLabel j) = 0 at hh
  rw [map_sum] at hh
  simp only [map_zsmul, chi_pairLabel] at hh
  have hcast : ((∑ j, z j : ℤ) : ZMod 2) = 0 := by
    simpa only [zsmul_eq_mul, mul_one, Int.cast_sum] using hh
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

/-- Extend a finite coordinate row by zero, to use the natural-number carry equations. -/
def digit {r : ℕ} (z : PairVec r) (j : Fin 2) (i : ℕ) : ℤ :=
  if h : i < r then z (⟨i, h⟩, j) else 0

@[simp] theorem digit_fin {r : ℕ} (z : PairVec r) (j : Fin 2) (i : Fin r) :
    digit z j i.val = z (i, j) := by simp [digit, i.isLt]

@[simp] theorem digit_end {r : ℕ} (z : PairVec r) (j : Fin 2) : digit z j r = 0 := by
  simp [digit]

theorem digit_ternary {r : ℕ} (z : PairVec r) (hz : Ternary z) (j : Fin 2) (i : ℕ) :
    |digit z j i| ≤ 1 := by
  unfold digit
  split_ifs with hi
  · exact hz _
  · norm_num

theorem paired_charge {r : ℕ} (z : PairVec r) :
    (∑ j, z j) = ∑ i ∈ Finset.range r, (digit z 0 i + digit z 1 i) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem syndrome_raw {r : ℕ} (z : PairVec r) :
    syndrome r z = raw r (digit z 0) (digit z 1) := by
  change (∑ j, z j • pairLabel j) = _
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, pairLabel_first, pairLabel_second]
  rw [raw, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [digit_fin]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every nonzero ternary vector of this full lattice has charge exactly `±2`. -/
theorem lattice_short {n : ℕ} (hn : 6 ≤ n) (z : PairVec (n + 1))
    (hz : z ∈ lattice n) (ht : Ternary z) :
    |∑ j, z j| ≤ 2 ∧ ((∑ j, z j) = 0 → z = 0) := by
  obtain ⟨μ, ν, hraw⟩ := (mem_period n (syndrome (n + 1) z)).mp hz
  rw [syndrome_raw] at hraw
  have hh := completed_charge hn (digit z 0) (digit z 1) μ ν
    (fun i _ => digit_ternary z ht 0 i) (fun i _ => digit_ternary z ht 1 i)
    (digit_end z 1) hraw
  rw [← paired_charge] at hh
  refine ⟨hh.1, ?_⟩
  intro hcharge
  have hall := hh.2 hcharge
  funext j
  rcases j with ⟨i, j⟩
  have hi : i.val ≤ n := by omega
  have hh' := hall i.val hi
  fin_cases j
  · simpa using hh'.1
  · simpa using hh'.2

/-- The inverse first pair is a height-one witness. -/
def witness (n : ℕ) : PairVec (n + 1) :=
  Pi.single (0, 0) 1 + Pi.single (0, 1) 1

theorem witness_syndrome (n : ℕ) : syndrome (n + 1) (witness n) = 0 := by
  rw [witness, map_add, syndrome_single, syndrome_single]
  simp

theorem witness_mem (n : ℕ) : witness n ∈ lattice n := by
  change syndrome (n + 1) (witness n) ∈ period n
  rw [witness_syndrome]
  exact (period n).zero_mem

theorem witness_charge (n : ℕ) : (∑ j, witness n j) = 2 := by
  simp [witness, Pi.add_apply, Finset.sum_add_distrib]

/-- The required interface, with the physical coordinates reindexed by `Fin`. -/
noncomputable def block (n : ℕ) (hn : 6 ≤ n) : ParityBlock ((n + 1) * 2) :=
  blockOfData finProdFinEquiv (lattice n) (lattice_finiteIndex n (by omega))
    (lattice_even n) (lattice_short hn) (witness n) (witness_mem n) (witness_charge n)

theorem block_index (n : ℕ) (hn : 6 ≤ n) :
    (block n hn).lattice.index = (period n).index := by
  unfold block
  rw [blockOfData_index, lattice_index n (by omega)]

theorem block_cost (n : ℕ) (hn : 6 ≤ n) :
    2 * latticeDensity (block n hn).lattice =
      1 + ((F (n + 1) : ℝ) + (F n : ℝ)) / (4 : ℝ) ^ n := by
  rw [latticeDensity, block_index, period_index_real]
  have hpow : (2 : ℝ) ^ ((n + 1) * 2) = 4 * (4 : ℝ) ^ n := by
    rw [Nat.mul_comm (n + 1) 2, pow_mul]
    norm_num
    rw [pow_succ]
    ring
  rw [hpow]
  have hne : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

end Erdos1Disproof.Local
