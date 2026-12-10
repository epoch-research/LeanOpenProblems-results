import Submission.ABBAData

/-! # Lifting from a single tagged pair

The reference pair supplies an integral step at every digit. The same Whitney
estimate is used twice: at the digits to obtain valid radix words, and at the
whole interval to ensure that the words evaluate to canonical representatives.
-/

namespace Erdos66.ABBA

/-- Moving the reference points in opposite directions by `(u + v) * k` stays
in the interval, provided their difference is `2 * v * k`. -/
private theorem shifted_bounds {n K u v : ℕ} {a b : Fin n} {k : ℤ}
    (hu : 0 < u) (huK : u ≤ K) (hv : 0 < v) (hvK : v ≤ K)
    (hbin : bin (K + 1) n a = bin (K + 1) n b)
    (hk : (a.val : ℤ) - b.val = 2 * (v : ℤ) * k) :
    (0 ≤ (a.val : ℤ) - ((u : ℤ) + v) * k ∧ (a.val : ℤ) - ((u : ℤ) + v) * k < n) ∧
    (0 ≤ (b.val : ℤ) + ((u : ℤ) + v) * k ∧ (b.val : ℤ) + ((u : ℤ) + v) * k < n) := by
  have hcoef : (u : ℤ) + v ≤ ((K + 1 : ℕ) : ℤ) * (2 * (v : ℤ)) := calc
    (u : ℤ) + v ≤ (K : ℤ) * 2 := by omega
    _ ≤ ((K + 1 : ℕ) : ℤ) * (2 * (v : ℤ)) := by gcongr <;> omega
  have hdist : |(a.val : ℤ) - b.val| = (Nat.dist a.val b.val : ℤ) := by
    rw [abs_eq_max_neg, Nat.dist]
    omega
  have hd : |((u : ℤ) + v) * k| ≤ (((K + 1) * Nat.dist a.val b.val : ℕ) : ℤ) := calc
    |((u : ℤ) + v) * k| = ((u : ℤ) + v) * |k| := by rw [abs_mul, abs_of_pos (by omega)]
    _ ≤ (((K + 1 : ℕ) : ℤ) * (2 * (v : ℤ))) * |k| :=
      mul_le_mul_of_nonneg_right hcoef (abs_nonneg k)
    _ = ((K + 1 : ℕ) : ℤ) * |(a.val : ℤ) - b.val| := by
      rw [hk, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (v : ℤ)), mul_assoc]
    _ = _ := by rw [hdist, Nat.cast_mul]
  obtain ⟨ha, hb⟩ := bin_spec hbin
  obtain ⟨hm, hp⟩ := abs_le.mp hd
  have ha' := a.isLt
  have hb' := b.isLt
  omega

private def intFin {n : ℕ} (a : ℤ) (ha : 0 ≤ a ∧ a < n) : Fin n := ⟨a.toNat, by omega⟩

private theorem intFin_val {n : ℕ} (a : ℤ) (ha : 0 ≤ a ∧ a < n) :
    ((intFin a ha).val : ℤ) = a := Int.toNat_of_nonneg ha.1

private theorem digit_candidates {n K u v : ℕ} {a b : Fin n}
    (hu : 0 < u) (huK : u ≤ K) (hv : 0 < v) (hvK : v ≤ K)
    (hbin : bin (K + 1) n a = bin (K + 1) n b)
    (hr : a.val ≡ b.val [MOD 2 * K.factorial]) :
    ∃ (k : ℤ) (s t : Fin n),
      (a.val : ℤ) - b.val = 2 * (v : ℤ) * k ∧
      (a.val : ℤ) - s.val = ((u : ℤ) + v) * k ∧ (t.val : ℤ) - b.val = ((u : ℤ) + v) * k := by
  have hdiv : 2 * v ∣ 2 * K.factorial := Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial hv hvK)
  obtain ⟨k, hk⟩ := (hr.symm.of_dvd hdiv).dvd
  push_cast at hk
  obtain ⟨hs, ht⟩ := shifted_bounds hu huK hv hvK hbin hk
  refine ⟨k, intFin _ hs, intFin _ ht, hk, ?_, ?_⟩ <;> rw [intFin_val] <;> abel

/-- The same step equations hold for the weighted sums, without a carry. -/
private theorem eval_step {B L : ℕ} {A C : Fin L → Fin B} {k : Fin L → ℤ} {d : ℤ}
    (h : ∀ j, ((A j).val : ℤ) - (C j).val = d * k j) :
    (evalNat A : ℤ) - evalNat C = d * ∑ j, (B : ℤ) ^ j.val * k j := by
  rw [cast_evalNat_sub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h j]
  ring

private theorem affine_eqns {x y z w u v k : ℤ}
    (hxy : x - y = 2 * v * k) (hxz : x - z = (u + v) * k) (hwy : w - y = (u + v) * k) :
    x + y = z + w ∧ u * (x - y) = -(v * (z - w)) := by
  constructor
  · linear_combination hxz - hwy
  · linear_combination (u + v) * hxy - v * hxz - v * hwy

/-- A single tagged reference pair suffices to lift both signed affine equations
at every radix digit. No bin or residue hypotheses are made on `z` or `w`. -/
theorem onePairLift (B L P K u v : ℕ) [Fact P.Prime]
    (hB : 2 ≤ B) (hp : P ≤ B ^ L) (hK : 0 < K)
    (hu : 0 < u) (huK : u ≤ K) (hv : 0 < v) (hvK : v ≤ K) (hP : 2 * K < P)
    (x y z w : ZMod P) (hs : x + y = z + w)
    (hsign : (u : ZMod P) * (x - y) = -((v : ZMod P) * (z - w)))
    (hscalar : bin (K + 1) P ⟨x.val, ZMod.val_lt x⟩ = bin (K + 1) P ⟨y.val, ZMod.val_lt y⟩)
    (hdigit : ∀ j, bin (K + 1) B (word B L P hB hp x j) = bin (K + 1) B (word B L P hB hp y j))
    (hres : ∀ j, (word B L P hB hp x j).val ≡ (word B L P hB hp y j).val [MOD 2 * K.factorial]) :
    ∀ j : Fin L,
      ((word B L P hB hp x j).val : ℤ) + (word B L P hB hp y j).val =
        ((word B L P hB hp z j).val : ℤ) + (word B L P hB hp w j).val ∧
      (u : ℤ) * (((word B L P hB hp x j).val : ℤ) - (word B L P hB hp y j).val) =
        -((v : ℤ) * (((word B L P hB hp z j).val : ℤ) - (word B L P hB hp w j).val)) := by
  classical
  let X := word B L P hB hp x
  let Y := word B L P hB hp y
  have hc (j : Fin L) := digit_candidates (a := X j) (b := Y j) hu huK hv hvK (hdigit j) (hres j)
  choose k S T hXY hXS hTY using hc
  let q : ℤ := ∑ j, (B : ℤ) ^ j.val * k j
  have eXY : (x.val : ℤ) - y.val = 2 * (v : ℤ) * q := by
    simpa only [X, Y, eval_word, q] using eval_step hXY
  have eXS : (x.val : ℤ) - evalNat S = ((u : ℤ) + v) * q := by
    simpa only [X, eval_word, q] using eval_step hXS
  have eTY : (evalNat T : ℤ) - y.val = ((u : ℤ) + v) * q := by
    simpa only [Y, eval_word, q] using eval_step hTY
  -- The digits fit in base B, but the evaluations must also fit in [0,P).
  obtain ⟨⟨_, hslt⟩, ⟨_, htlt⟩⟩ := shifted_bounds hu huK hv hvK hscalar eXY
  change (x.val : ℤ) - ((u : ℤ) + v) * q < P at hslt
  change (y.val : ℤ) + ((u : ℤ) + v) * q < P at htlt
  have hSP : evalNat S < P := by omega
  have hTP : evalNat T < P := by omega
  -- Identify the evaluations modulo P by canceling the nonzero determinant 2v.
  obtain ⟨es, et⟩ := affine_eqns eXY eXS eTY
  have esP := congrArg (fun a : ℤ => (a : ZMod P)) es
  have etP := congrArg (fun a : ℤ => (a : ZMod P)) et
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
    ZMod.natCast_zmod_val] at esP etP
  have cast_ne {a : ℕ} (h₀ : 0 < a) (hlt : a < P) : (a : ZMod P) ≠ 0 := fun h =>
    (not_le_of_gt hlt) (Nat.le_of_dvd h₀ ((ZMod.natCast_eq_zero_iff a P).mp h))
  have h₂P : 2 < P := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left 2 hK) hP
  have h₂v : 2 * (v : ZMod P) ≠ 0 := mul_ne_zero
    (by simpa using cast_ne (a := 2) (by decide) h₂P) (cast_ne hv (by omega))
  have hSz : (evalNat S : ZMod P) = z := by
    apply mul_left_cancel₀ h₂v
    linear_combination (v : ZMod P) * (hs - esP) + etP - hsign
  have hTw : (evalNat T : ZMod P) = w := by linear_combination hs - esP - hSz
  have recover (A : Fin L → Fin B) (a : ZMod P) (hlt : evalNat A < P) (he : (evalNat A : ZMod P) = a) :
      word B L P hB hp a = A := by
    apply evalNat_injective hB
    rw [eval_word, ← he, ZMod.val_natCast_of_lt hlt]
  rw [recover S z hSP hSz, recover T w hTP hTw]
  exact fun j => affine_eqns (hXY j) (hXS j) (hTY j)

end Erdos66.ABBA
