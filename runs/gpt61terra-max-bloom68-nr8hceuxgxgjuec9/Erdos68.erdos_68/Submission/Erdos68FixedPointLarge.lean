import Submission.Erdos68FixedPointBatch01
import Submission.Erdos68FixedPointBatch02
import Submission.Erdos68FixedPointBatch03
import Submission.Erdos68FixedPointBatch04
import Submission.Erdos68FixedPointBatch05
import Submission.Erdos68FixedPointBatch06
import Submission.Erdos68FixedPointBatch07
import Submission.Erdos68FixedPointBatch08

/-!
# A kernel-checked 100001st ceiling obstruction

The fixed-point calculation is split into chunks. Each proposed checkpoint is
verified by kernel reduction, and `roundedAdvance_proves_loop` composes the
proofs. The large numerical definitions are marked noncomputable only to avoid
emitting enormous C code; their bodies are fully reduced by `decide +kernel`.
No external computation is trusted. These are finite exclusions, not an
irrationality proof.

For a fresh target-specific build, for example:
`ulimit -s 65536; lake build Submission.Erdos68FixedPointLarge`.
The two interleaved batch-import chains limit peak build-time parallelism.
-/

namespace Erdos68FixedPoint

open Erdos68Window Erdos68Carry
open Cert100001

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

/-- Chaining all verified chunks gives the exact final loop state. -/
theorem verified_loop_100001 : roundedLoop weight modulus 99999 = state40 := by
  have h0 : roundedLoop weight modulus 0 = state0 := rfl
  have h1 : roundedLoop weight modulus 2500 = state1 :=
    roundedAdvance_proves_loop weight modulus 0 2500 state0 state1 h0 chunk1
  have h2 : roundedLoop weight modulus 5000 = state2 :=
    roundedAdvance_proves_loop weight modulus 2500 2500 state1 state2 h1 chunk2
  have h3 : roundedLoop weight modulus 7500 = state3 :=
    roundedAdvance_proves_loop weight modulus 5000 2500 state2 state3 h2 chunk3
  have h4 : roundedLoop weight modulus 10000 = state4 :=
    roundedAdvance_proves_loop weight modulus 7500 2500 state3 state4 h3 chunk4
  have h5 : roundedLoop weight modulus 12500 = state5 :=
    roundedAdvance_proves_loop weight modulus 10000 2500 state4 state5 h4 chunk5
  have h6 : roundedLoop weight modulus 15000 = state6 :=
    roundedAdvance_proves_loop weight modulus 12500 2500 state5 state6 h5 chunk6
  have h7 : roundedLoop weight modulus 17500 = state7 :=
    roundedAdvance_proves_loop weight modulus 15000 2500 state6 state7 h6 chunk7
  have h8 : roundedLoop weight modulus 20000 = state8 :=
    roundedAdvance_proves_loop weight modulus 17500 2500 state7 state8 h7 chunk8
  have h9 : roundedLoop weight modulus 22500 = state9 :=
    roundedAdvance_proves_loop weight modulus 20000 2500 state8 state9 h8 chunk9
  have h10 : roundedLoop weight modulus 25000 = state10 :=
    roundedAdvance_proves_loop weight modulus 22500 2500 state9 state10 h9 chunk10
  have h11 : roundedLoop weight modulus 27500 = state11 :=
    roundedAdvance_proves_loop weight modulus 25000 2500 state10 state11 h10 chunk11
  have h12 : roundedLoop weight modulus 30000 = state12 :=
    roundedAdvance_proves_loop weight modulus 27500 2500 state11 state12 h11 chunk12
  have h13 : roundedLoop weight modulus 32500 = state13 :=
    roundedAdvance_proves_loop weight modulus 30000 2500 state12 state13 h12 chunk13
  have h14 : roundedLoop weight modulus 35000 = state14 :=
    roundedAdvance_proves_loop weight modulus 32500 2500 state13 state14 h13 chunk14
  have h15 : roundedLoop weight modulus 37500 = state15 :=
    roundedAdvance_proves_loop weight modulus 35000 2500 state14 state15 h14 chunk15
  have h16 : roundedLoop weight modulus 40000 = state16 :=
    roundedAdvance_proves_loop weight modulus 37500 2500 state15 state16 h15 chunk16
  have h17 : roundedLoop weight modulus 42500 = state17 :=
    roundedAdvance_proves_loop weight modulus 40000 2500 state16 state17 h16 chunk17
  have h18 : roundedLoop weight modulus 45000 = state18 :=
    roundedAdvance_proves_loop weight modulus 42500 2500 state17 state18 h17 chunk18
  have h19 : roundedLoop weight modulus 47500 = state19 :=
    roundedAdvance_proves_loop weight modulus 45000 2500 state18 state19 h18 chunk19
  have h20 : roundedLoop weight modulus 50000 = state20 :=
    roundedAdvance_proves_loop weight modulus 47500 2500 state19 state20 h19 chunk20
  have h21 : roundedLoop weight modulus 52500 = state21 :=
    roundedAdvance_proves_loop weight modulus 50000 2500 state20 state21 h20 chunk21
  have h22 : roundedLoop weight modulus 55000 = state22 :=
    roundedAdvance_proves_loop weight modulus 52500 2500 state21 state22 h21 chunk22
  have h23 : roundedLoop weight modulus 57500 = state23 :=
    roundedAdvance_proves_loop weight modulus 55000 2500 state22 state23 h22 chunk23
  have h24 : roundedLoop weight modulus 60000 = state24 :=
    roundedAdvance_proves_loop weight modulus 57500 2500 state23 state24 h23 chunk24
  have h25 : roundedLoop weight modulus 62500 = state25 :=
    roundedAdvance_proves_loop weight modulus 60000 2500 state24 state25 h24 chunk25
  have h26 : roundedLoop weight modulus 65000 = state26 :=
    roundedAdvance_proves_loop weight modulus 62500 2500 state25 state26 h25 chunk26
  have h27 : roundedLoop weight modulus 67500 = state27 :=
    roundedAdvance_proves_loop weight modulus 65000 2500 state26 state27 h26 chunk27
  have h28 : roundedLoop weight modulus 70000 = state28 :=
    roundedAdvance_proves_loop weight modulus 67500 2500 state27 state28 h27 chunk28
  have h29 : roundedLoop weight modulus 72500 = state29 :=
    roundedAdvance_proves_loop weight modulus 70000 2500 state28 state29 h28 chunk29
  have h30 : roundedLoop weight modulus 75000 = state30 :=
    roundedAdvance_proves_loop weight modulus 72500 2500 state29 state30 h29 chunk30
  have h31 : roundedLoop weight modulus 77500 = state31 :=
    roundedAdvance_proves_loop weight modulus 75000 2500 state30 state31 h30 chunk31
  have h32 : roundedLoop weight modulus 80000 = state32 :=
    roundedAdvance_proves_loop weight modulus 77500 2500 state31 state32 h31 chunk32
  have h33 : roundedLoop weight modulus 82500 = state33 :=
    roundedAdvance_proves_loop weight modulus 80000 2500 state32 state33 h32 chunk33
  have h34 : roundedLoop weight modulus 85000 = state34 :=
    roundedAdvance_proves_loop weight modulus 82500 2500 state33 state34 h33 chunk34
  have h35 : roundedLoop weight modulus 87500 = state35 :=
    roundedAdvance_proves_loop weight modulus 85000 2500 state34 state35 h34 chunk35
  have h36 : roundedLoop weight modulus 90000 = state36 :=
    roundedAdvance_proves_loop weight modulus 87500 2500 state35 state36 h35 chunk36
  have h37 : roundedLoop weight modulus 92500 = state37 :=
    roundedAdvance_proves_loop weight modulus 90000 2500 state36 state37 h36 chunk37
  have h38 : roundedLoop weight modulus 95000 = state38 :=
    roundedAdvance_proves_loop weight modulus 92500 2500 state37 state38 h37 chunk38
  have h39 : roundedLoop weight modulus 97500 = state39 :=
    roundedAdvance_proves_loop weight modulus 95000 2500 state38 state39 h38 chunk39
  have h40 : roundedLoop weight modulus 99999 = state40 :=
    roundedAdvance_proves_loop weight modulus 97500 2499 state39 state40 h39 chunk40
  exact h40

/-- The data's factorial component is checked, rather than trusted. -/
theorem checked_factorial_100001 : (100001 : ℕ).factorial = candidateFactorial := by
  have h := (roundedLoop_correct weight modulus 99999).1
  rw [verified_loop_100001] at h
  change candidateFactorial = (100001 : ℕ).factorial at h
  exact h.symm

/-- A symbolic checkpoint-to-residue bridge avoids re-evaluating the large
    closed loop while applying the verified checkpoint. -/
lemma residue_of_checkpoint (n F k z : ℕ) (hf : n.factorial = F)
    (hk : n - 2 = k)
    (hstate : roundedLoop (gridScale * F) (gridScale * n) k = (F, z)) :
    roundedResidue n = z := by
  unfold roundedResidue
  rw [hf, hk, hstate]

/-- Substitute a checked residue into the purely numerical certificate. -/
lemma certificate_of_residue (n r : ℕ) (hr : roundedResidue n = r)
    (h : 0 < r % gridScale ∧ r % gridScale + n < gridScale ∧
      (r / gridScale + 1) % n ≠ 0) : HasCertificate n := by
  unfold HasCertificate
  rw [hr]
  exact h

/-- The exact modular fixed-point residue, computed by the verified chunks. -/
theorem roundedResidue_100001 :
    roundedResidue 100001 = 1344642519985379169520715 := by
  apply residue_of_checkpoint 100001 candidateFactorial 99999
    1344642519985379169520715 checked_factorial_100001 (by decide +kernel)
  exact verified_loop_100001

/-- The interval and nondivisibility checks at 100001 are kernel verified. -/
theorem certificate_100001 : HasCertificate 100001 := by
  apply certificate_of_residue 100001 1344642519985379169520715 roundedResidue_100001
  decide +kernel

/-- The exact residue of the ceiling, not only its nondivisibility. -/
theorem C_100001_mod : C 100001 % (100001 : ℤ) = 72894 := by
  calc
    C 100001 % (100001 : ℤ) =
        (((roundedResidue 100001 / gridScale + 1) % 100001 : ℕ) : ℤ) :=
      certificate_C_mod 100001 (by norm_num) certificate_100001
    _ = (((1344642519985379169520715 / gridScale + 1) % 100001 : ℕ) : ℤ) :=
      congrArg (fun r : ℕ => (((r / gridScale + 1) % 100001 : ℕ) : ℤ))
        roundedResidue_100001
    _ = 72894 := by decide +kernel

/-- A kernel-checked finite failure of the ceiling divisibility test. -/
theorem C_100001_not_dvd : ¬ ((100001 : ℤ) ∣ C 100001) :=
  certificate_not_dvd 100001 (by norm_num) certificate_100001

/-- If `q` equals the series, its reduced denominator does not divide `100000!`. -/
theorem denominator_not_dvd_factorial_100000 (q : ℚ) (hq : series = (q : ℝ)) :
    ¬ q.den ∣ (100000 : ℕ).factorial := by
  simpa only [show (100001 : ℕ) - 1 = 100000 by norm_num] using
    certificate_excludes_factorial_denominators 100001 (by norm_num) certificate_100001 q hq

/-- The individual denominator `100000!` is therefore excluded as well. -/
theorem denominator_ne_factorial_100000 (q : ℚ) (hq : series = (q : ℝ)) :
    q.den ≠ (100000 : ℕ).factorial := by
  intro heq
  apply denominator_not_dvd_factorial_100000 q hq
  rw [heq]

/-- The excluded structured family extends well beyond `10^80`. -/
theorem factorial_100000_gt_pow80 : 10 ^ 80 < (100000 : ℕ).factorial := by
  exact factorial_4999_gt_pow80.trans_le (Nat.factorial_le (by norm_num : 4999 ≤ 100000))

/-- Even the single excluded denominator `100000!` is larger than the
    cutoff-20000 uniform bound `10^38668`. -/
theorem factorial_100000_gt_pow38668 : 10 ^ 38668 < (100000 : ℕ).factorial := by
  have h : (10 : ℕ) ^ 38668 < (12000 : ℕ).factorial := by
    decide +kernel
  exact h.trans_le (Nat.factorial_le (by norm_num : 12000 ≤ 100000))

#print axioms verified_loop_100001
#print axioms checked_factorial_100001
#print axioms roundedResidue_100001
#print axioms certificate_100001
#print axioms C_100001_mod
#print axioms C_100001_not_dvd
#print axioms denominator_not_dvd_factorial_100000
#print axioms denominator_ne_factorial_100000
#print axioms factorial_100000_gt_pow38668

end Erdos68FixedPoint
