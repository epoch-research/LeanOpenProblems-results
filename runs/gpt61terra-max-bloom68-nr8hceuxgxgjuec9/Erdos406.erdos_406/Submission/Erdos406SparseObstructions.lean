import Submission.Erdos406Normalized

/-!
# Infinite sparse-exponent obstructions from finite tables

The finitely checked tables are used only after congruence and stabilization
lemmas have reduced arbitrarily large valuations and arbitrarily high ternary
positions to those tables. No finite search is mistaken for an unbounded proof.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Erdos406SparseObstructions

open Erdos406Partial Erdos406PrefixCount Erdos406Progressions
open Erdos406SparseExponents Erdos406SparseCertificates Erdos406Normalized

lemma good_iff (n : ℕ) : good n = true ↔ Cantor n := by
  rw [good, List.all_eq_true]
  constructor
  · intro h d hd
    have hle := h d hd
    simp only [decide_eq_true_eq] at hle
    change d ∈ [0,1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · intro h d hd
    have hm := h hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [decide_eq_true_eq]
    omega

/-- `atomIndex R k` is zero when `3^k` vanishes modulo `3^R`. -/
def atomIndex (R k : ℕ) : ℕ := if k < R then k+1 else 0

lemma atomIndex_lt (R k : ℕ) : atomIndex R k < R+1 := by
  unfold atomIndex
  split <;> omega

lemma power_mod_atom (R k : ℕ) : 3^k % 3^R = atom (atomIndex R k) := by
  by_cases h : k < R
  · have hp : 3^k < 3^R := Nat.pow_lt_pow_right (by decide) h
    simp [atomIndex, atom, h, Nat.mod_eq_of_lt hp]
  · have hd : 3^R ∣ 3^k := Nat.pow_dvd_pow 3 (by omega)
    simp [atomIndex, atom, h, Nat.mod_eq_zero_of_dvd hd]

lemma power_modEq_atom (R k : ℕ) : 3^k ≡ atom (atomIndex R k) [MOD 3^R] := by
  change 3^k % 3^R = atom (atomIndex R k) % 3^R
  rw [← power_mod_atom, Nat.mod_mod]

/-- A ternary digit sum at most two has a two-atom representative modulo any
power of three, regardless of how high the original digits occur. -/
lemma sparse_two_atoms (R q : ℕ) (hq : (Nat.digits 3 q).sum ≤ 2) :
    ∃ i < R+1, ∃ j < R+1, q ≡ atom i + atom j [MOD 3^R] := by
  rcases ternary_sum_le_two q hq with rfl | ⟨k,rfl⟩ | ⟨a,b,rfl⟩
  · refine ⟨0, by omega, 0, by omega, ?_⟩
    simp [atom, Nat.ModEq.refl]
  · refine ⟨atomIndex R k, atomIndex_lt R k, 0, by omega, ?_⟩
    simpa [atom] using power_modEq_atom R k
  · exact ⟨atomIndex R a, atomIndex_lt R a, atomIndex R b, atomIndex_lt R b,
      (power_modEq_atom R a).add (power_modEq_atom R b)⟩

lemma sparse_one_atom (R q : ℕ) (hq : (Nat.digits 3 q).sum ≤ 1) :
    ∃ i < R+1, q ≡ atom i [MOD 3^R] := by
  rcases ternary_sum_le_one q hq with rfl | ⟨k,rfl⟩
  · exact ⟨0, by omega, by simp [atom, Nat.ModEq.refl]⟩
  · exact ⟨atomIndex R k, atomIndex_lt R k, power_modEq_atom R k⟩

/-- Exponent residues modulo `3^k` determine the next `k+1` output digits. -/
lemma four_pow_congr {k m n : ℕ} (h : m ≡ n [MOD 3^k]) :
    4^m ≡ 4^n [MOD 3^(k+1)] := by
  change 4^m % 3^(k+1) = 4^n % 3^(k+1)
  rw [four_pow_period k m, four_pow_period k n]
  change m % 3^k = n % 3^k at h
  rw [h]

lemma one_add_three_congr {R q q' : ℕ} (hR : 0 < R)
    (h : q ≡ q' [MOD 3^(R-1)]) :
    1+3*q ≡ 1+3*q' [MOD 3^R] := by
  have h' := (h.mul_left' 3).add_left 1
  have he : R = (R-1)+1 := by omega
  have hmod : 3^R = 3*3^(R-1) := by
    calc
      3^R = 3^((R-1)+1) := by rw [← he]
      _ = 3*3^(R-1) := by rw [pow_succ, Nat.mul_comm]
  rw [hmod]
  exact h'

/-- Transfer an actual admissible power to the finite prefix test at a
congruent atom representative. -/
lemma passing_of_cantor (v a q q' R : ℕ) (hR : 0 < R)
    (hq : q ≡ q' [MOD 3^(R-1)])
    (hc : Cantor (4^(a + 3^v*(1+3*q)))) :
    passing v a q' R = true := by
  have h1 := one_add_three_congr hR hq
  have h2 := ((h1.mul_left' (3^v)).add_left a)
  have h3 : a + 3^v*(1+3*q) ≡ a + 3^v*(1+3*q') [MOD 3^(v+R)] := by
    simpa only [pow_add] using h2
  have h4 := four_pow_congr h3
  have h5 : 4^(a + 3^v*(1+3*q)) % 3^(v+1+R) =
      4^(a + 3^v*(1+3*q')) % 3^(v+1+R) := by
    simpa only [show v+1+R = v+R+1 by omega, Nat.ModEq] using h4
  have hg := cantor_mod_pow (4^(a + 3^v*(1+3*q))) (v+1+R) hc
  rw [h5] at hg
  change good (GKPCarry.powMod 4 (a + 3^v*(1+3*q')) (3^(v+1+R))) = true
  apply (good_iff _).mpr
  simpa only [GKPCarry.powMod_eq_pow_mod] using hg

lemma lowV_table (v i j : ℕ) (hv : 1 ≤ v ∧ v ≤ 13) (hi : i < 21) (hj : j < 21) :
    passing v 0 (atom i+atom j) 21 = false := by
  have htable : lowV v = true := by
    obtain ⟨hlo, hhi⟩ := hv
    interval_cases v
    · exact lowV_1
    · exact lowV_2
    · exact lowV_3
    · exact lowV_4
    · exact lowV_5
    · exact lowV_6
    · exact lowV_7
    · exact lowV_8
    · exact lowV_9
    · exact lowV_10
    · exact lowV_11
    · exact lowV_12
    · exact lowV_13
  have hrow := (List.all_eq_true.mp htable) i (List.mem_range.mpr hi)
  have hcell := (List.all_eq_true.mp hrow) j (List.mem_range.mpr hj)
  simpa only [Bool.not_eq_true'] using hcell

lemma lowShift_table (v i : ℕ) (hv : 2 ≤ v ∧ v ≤ 6) (hi : i < 12) :
    passing v 1 (atom i) 12 = false := by
  have htable : lowShift v = true := by
    obtain ⟨hlo, hhi⟩ := hv
    interval_cases v
    · exact lowShift_2
    · exact lowShift_3
    · exact lowShift_4
    · exact lowShift_5
    · exact lowShift_6
  have hcell := (List.all_eq_true.mp htable) i (List.mem_range.mpr hi)
  simpa only [Bool.not_eq_true'] using hcell

lemma highV_table (i j : ℕ) (hi : i < 15) (hj : j < 15) :
    good ((5769970 * (1+3*(atom i+atom j))) % 3^15) = false := by
  have hrow := (List.all_eq_true.mp highV_checked) i (List.mem_range.mpr hi)
  have hcell := (List.all_eq_true.mp hrow) j (List.mem_range.mpr hj)
  simpa only [Bool.not_eq_true'] using hcell

lemma highShift_table (i : ℕ) (hi : i < 8) :
    good ((4*2851 * (1+3*atom i)) % 3^8) = false := by
  have hcell := (List.all_eq_true.mp highShift_checked) i (List.mem_range.mpr hi)
  simpa only [Bool.not_eq_true'] using hcell

/-- An infinite obstruction: no positive-valuation exponent whose unit part
has the form `1+3q` with ternary digit sum of `q` at most two can work. -/
theorem no_positive_valuation_sparse (v q : ℕ) (hv : 1 ≤ v)
    (hq : (Nat.digits 3 q).sum ≤ 2) :
    ¬ Cantor (4^(3^v*(1+3*q))) := by
  intro hc
  by_cases hvsmall : v ≤ 13
  · obtain ⟨i, hi, j, hj, hrep⟩ := sparse_two_atoms 20 q hq
    have hpass := passing_of_cantor v 0 q (atom i+atom j) 21 (by omega)
      (by simpa using hrep) (by simpa using hc)
    have hfail := lowV_table v i j ⟨hv,hvsmall⟩ (by omega) (by omega)
    exact Bool.noConfusion (hpass.symm.trans hfail)
  · have hvlarge : 14 ≤ v := by omega
    obtain ⟨i, hi, j, hj, hrep⟩ := sparse_two_atoms 14 q hq
    have hunit := one_add_three_congr (R := 15) (by omega) (by simpa using hrep)
    have heq := hunit.mul_left 5769970
    have hgood := cantor_mod_pow (4^(3^v*(1+3*q)) / 3^(v+1)) 15
      (cantor_div_pow _ _ hc)
    rw [high_normalized v (1+3*q) hvlarge] at hgood
    rw [heq] at hgood
    have htrue := (good_iff _).mpr hgood
    have hfalse := highV_table i j (by omega) (by omega)
    exact Bool.noConfusion (htrue.symm.trans hfalse)

/-- The analogous obstruction when a leading exponent 1 is followed by a
valuation at least two and at most one further ternary digit. -/
theorem no_shifted_sparse (v q : ℕ) (hv : 2 ≤ v)
    (hq : (Nat.digits 3 q).sum ≤ 1) :
    ¬ Cantor (4^(1+3^v*(1+3*q))) := by
  intro hc
  by_cases hvsmall : v ≤ 6
  · obtain ⟨i, hi, hrep⟩ := sparse_one_atom 11 q hq
    have hpass := passing_of_cantor v 1 q (atom i) 12 (by omega)
      (by simpa using hrep) hc
    have hfail := lowShift_table v i ⟨hv,hvsmall⟩ (by omega)
    exact Bool.noConfusion (hpass.symm.trans hfail)
  · have hvlarge : 7 ≤ v := by omega
    obtain ⟨i, hi, hrep⟩ := sparse_one_atom 7 q hq
    have hunit := one_add_three_congr (R := 8) (by omega) (by simpa using hrep)
    have heq := hunit.mul_left (4*2851)
    have hgood := cantor_mod_pow (4^(1+3^v*(1+3*q)) / 3^(v+1)) 8
      (cantor_div_pow _ _ hc)
    rw [high_shifted_normalized v (1+3*q) hvlarge] at hgood
    rw [heq] at hgood
    have htrue := (good_iff _).mpr hgood
    have hfalse := highShift_table i (by omega)
    exact Bool.noConfusion (htrue.symm.trans hfalse)

#print axioms sparse_two_atoms
#print axioms no_positive_valuation_sparse
#print axioms no_shifted_sparse

end Erdos406SparseObstructions
