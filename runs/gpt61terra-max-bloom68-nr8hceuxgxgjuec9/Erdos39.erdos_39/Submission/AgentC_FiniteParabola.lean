import Submission.AgentC_DenseOften

/-!
# An elementary supply of quadratic-size finite Sidon blocks

For an odd prime `p`, encode the parabola `(i, i²)` over `ZMod p` as the
integer `2*p*i + (i² mod p) + 1`. The factor `2*p` prevents carries in sums.
This file depends only on Mathlib and the agent's generic block-pasting files,
not on the conjecture or on another agent's construction.
-/

namespace AgentC

/-- A radix encoding of the parabola in the prime field. -/
def parabolaCode (p i : ℕ) : ℕ := 2 * p * i + i ^ 2 % p

def parabolaBlock (p : ℕ) : Finset ℕ :=
  (Finset.range p).image (fun i => parabolaCode p i + 1)

lemma parabola_sum_div {p : ℕ} (hp : 0 < p) (i j : ℕ) :
    (parabolaCode p i + parabolaCode p j) / (2 * p) = i + j := by
  have hrem : i ^ 2 % p + j ^ 2 % p < 2 * p := by
    have hi := Nat.mod_lt (i ^ 2) hp
    have hj := Nat.mod_lt (j ^ 2) hp
    omega
  have hsplit : parabolaCode p i + parabolaCode p j =
      2 * p * (i + j) + (i ^ 2 % p + j ^ 2 % p) := by
    simp only [parabolaCode]
    ring
  rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, Nat.add_zero]

lemma parabola_div {p : ℕ} (hp : 0 < p) (i : ℕ) :
    parabolaCode p i / (2 * p) = i := by
  simpa [parabolaCode] using parabola_sum_div hp i 0

lemma parabolaCode_injective {p : ℕ} (hp : 0 < p) : Function.Injective (parabolaCode p) := by
  intro i j hij
  have h := congrArg (fun n : ℕ => n / (2 * p)) hij
  simpa only [parabola_div hp] using h

lemma parabolaBlock_card {p : ℕ} (hp : 0 < p) : (parabolaBlock p).card = p := by
  unfold parabolaBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact parabolaCode_injective hp (Nat.add_right_cancel h)

lemma parabolaBlock_interval {p : ℕ} (hp : 0 < p) :
    parabolaBlock p ⊆ Finset.Icc 1 (2 * p ^ 2) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' : i < p := Finset.mem_range.mp hi
  have hmod := Nat.mod_lt (i ^ 2) hp
  apply Finset.mem_Icc.mpr
  simp only [parabolaCode]
  constructor
  · omega
  · nlinarith

/-- The radix encoding has unique unordered two-term sums. -/
theorem parabolaBlock_isSidon {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    IsSidon (parabolaBlock p : Set ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h
    exact (Nat.not_dvd_of_pos_of_lt (by norm_num : 0 < 2) hodd) hp2
  intro a ha b hb c hc d hd hsum
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
  have hi' : i < p := Finset.mem_range.mp hi
  have hj' : j < p := Finset.mem_range.mp hj
  have hk' : k < p := Finset.mem_range.mp hk
  have hl' : l < p := Finset.mem_range.mp hl
  have hcode : parabolaCode p i + parabolaCode p k =
      parabolaCode p j + parabolaCode p l := by omega
  have hs_nat : i + k = j + l := by
    have h := congrArg (fun n : ℕ => n / (2 * p)) hcode
    simpa only [parabola_sum_div hp.pos] using h
  have hs : (i : ZMod p) + k = j + l := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hs_nat
  have hsquares : (i : ZMod p) ^ 2 + (k : ZMod p) ^ 2 =
      (j : ZMod p) ^ 2 + (l : ZMod p) ^ 2 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hcode
    simpa [parabolaCode] using h
  have hprod2 : (2 : ZMod p) * ((i : ZMod p) - j) * ((i : ZMod p) - l) = 0 := by
    linear_combination hsquares - ((k : ZMod p) + j + l - i) * hs
  have hprod : ((i : ZMod p) - j) * ((i : ZMod p) - l) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left htwo
    simpa only [mul_assoc] using hprod2
  rcases mul_eq_zero.mp hprod with hij | hil
  · have hij' : (i : ZMod p) = j := sub_eq_zero.mp hij
    have hn : i = j := by
      have h := congrArg ZMod.val hij'
      simpa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using h
    have hn' : k = l := by omega
    exact Or.inl ⟨by simp [hn], by simp [hn']⟩
  · have hil' : (i : ZMod p) = l := sub_eq_zero.mp hil
    have hn : i = l := by
      have h := congrArg ZMod.val hil'
      simpa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hl'] using h
    have hn' : k = j := by omega
    exact Or.inr ⟨by simp [hn], by simp [hn']⟩

/-- Bertrand's postulate turns the prime-indexed parabola into blocks at
any desired scale. -/
theorem quadraticSidonBlocks : QuadraticSidonBlocks := by
  intro m hm
  obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp2 : 2 < p := by omega
  have hpbound : 2 * p ^ 2 ≤ 8 * m ^ 2 := by
    have hh := Nat.pow_le_pow_left hpm 2
    nlinarith
  refine ⟨parabolaBlock p, ?_, ?_, parabolaBlock_isSidon hp hp2⟩
  · simpa only [parabolaBlock_card hp.pos] using hmp
  · exact (parabolaBlock_interval hp.pos).trans (Finset.Icc_subset_Icc (by rfl) hpbound)

end AgentC
