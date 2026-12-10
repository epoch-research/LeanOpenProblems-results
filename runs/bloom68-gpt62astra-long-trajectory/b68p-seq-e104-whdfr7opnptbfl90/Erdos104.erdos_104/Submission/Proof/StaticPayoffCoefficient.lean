import Submission.Proof.StaticPayoffGraph

/-! # A polynomial majorant for the complete first-jet price

Keep `k` symbolic in the arithmetic: neither the dyadic powers of two nor
any coefficient from the rank theorem needs to be evaluated.
-/
namespace StaticPayoff
noncomputable section
open PacketBlock PacketBlock.Seven

/-- The inhomogeneous part of the block coefficient can be absorbed since
`t ≥ 1`. -/
private theorem coefficient_scale {B b k C t : ℕ} (ht : 0<t) (h : price 12 B ≤ price 12 b*t) :
    coefficient B k C ≤ coefficient b k C*t^(depth k+1) := by
  have hpow : (8192*price 12 B)^depth k ≤ (8192*(price 12 b*t))^depth k := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _
  have light := Nat.mul_le_mul (Nat.mul_le_mul_right (17^14) h) hpow
  have heavy : 4*(C+1) ≤ 4*(C+1)*t^(depth k+1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos ht)
  apply (Nat.mul_le_mul_right (2^scalePower k) (Nat.add_le_add (Nat.mul_le_mul_left 28 light) heavy)).trans_eq
  rw [← mul_assoc 8192,mul_pow,pow_succ t]; unfold coefficient; ring

/-- Complete price, including the diameter and both reflected exclusions,
before replacing it by a single monomial in `1+D`. -/
def fullPriceAt (k C D : ℕ) := coefficient (formatBudget D) k C + 2 + 2*D*(1+2*(D+1))
def exponentAt (k : ℕ) := 42*(depth k+1)
def constantAt (k C : ℕ) := coefficient 49 k C+8

abbrev fullPrice := fullPriceAt k0 packetConstant
abbrev degreeExponent := exponentAt k0
abbrev degreeConstant := constantAt k0 packetConstant

theorem format_majorant (D : ℕ) : formatBudget D+1 ≤ 50*(D+1)^3 := by
  have dm : max 2 (2*D) ≤ 2*(D+1) := max_le (by omega) (by omega)
  unfold formatBudget; nlinarith only [Nat.mul_le_mul_left (2*D^2+12*D+10) dm,Nat.zero_le D,Nat.zero_le (D^2),Nat.zero_le (D^3)]

private theorem price_scale {B b t : ℕ} (h : B+1 ≤ (b+1)*t) : price 12 B ≤ price 12 b*t^14 := calc
  _ ≤ (100*(12+2)*(12+2)*((b+1)*t))^(12+2) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _
  _ = _ := by rw [← mul_assoc (100*(12+2)*(12+2)) (b+1) t,mul_pow]; rfl

private theorem block_majorant (D k C : ℕ) : coefficient (formatBudget D) k C ≤ coefficient 49 k C*(D+1)^(42*(depth k+1)) := by
  have hp := price_scale (b := 49) (t := (D+1)^3) (format_majorant D)
  rw [← pow_mul (D+1) 3 14] at hp
  have h := coefficient_scale (k := k) (C := C) (t := (D+1)^(3*14)) (Nat.pow_pos (Nat.succ_pos D)) hp
  rw [← pow_mul (D+1) (3*14)] at h; exact h

theorem fullPriceAt_poly (k C D : ℕ) : fullPriceAt k C D ≤ constantAt k C*(D+1)^exponentAt k := by
  unfold fullPriceAt constantAt exponentAt
  let e := 42*(depth k+1); have deg : 2 ≤ e := by dsimp [e]; omega
  have cheap : 2+2*D*(1+2*(D+1)) ≤ 8*(D+1)^e := calc
    _ ≤ 8*(D+1)^2 := by nlinarith only [Nat.zero_le D,Nat.zero_le (D^2)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos D) deg)
  rw [add_assoc,add_mul]; exact Nat.add_le_add (block_majorant D k C) cheap

theorem fullPrice_poly (D : ℕ) : fullPrice D ≤ degreeConstant*(D+1)^degreeExponent :=
  fullPriceAt_poly k0 packetConstant D

end
end StaticPayoff
