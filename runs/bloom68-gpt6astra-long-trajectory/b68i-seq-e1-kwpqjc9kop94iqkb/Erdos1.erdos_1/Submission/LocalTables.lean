import Submission.Basic

/-! Kernel-checked finite transition certificates for local integer carries. -/

open scoped BigOperators

namespace Erdos1Disproof.Local

abbrev State := ℤ × ℤ × ℤ

/-- States used in the alternating-sign exclusion invariant. -/
def D : Finset State :=
  {(0, 0, 0), (0, 0, -1), (0, -1, 0), (0, -1, 1),
    (1, -1, 1), (1, 0, -1), (1, 0, 0)}

def digits : Finset ℤ := {-1, 0, 1}

lemma mem_digits (z : ℤ) : z ∈ digits ↔ |z| ≤ 1 := by
  simp only [digits, Finset.mem_insert, Finset.mem_singleton, abs_le]
  omega

/-- All possible negated next states, computed with exact integer division. -/
def flipNext (S : Finset State) : Finset State :=
  S.biUnion fun s => digits.biUnion fun p => digits.biUnion fun t =>
    let v := p - s.2.2 - 2 * t - s.2.1 + s.1
    if v % 4 = 0 then {(-s.2.1, -(v / 4), -t)} else ∅

/-- A coarse, but uniform, set of possible positive initial residuals. -/
def initial : Finset State :=
  (Finset.Icc (1 : ℤ) 20).biUnion fun d => digits.image fun q => (d, 0, q)

def escape : ℕ → Finset State
  | 0 => initial
  | n + 1 => flipNext (escape n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The original seven-state certificate. -/
theorem flipNext_D : flipNext D ⊆ D := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Six steps suffice even for residuals as large as twenty. -/
theorem escape_six : escape 6 ⊆ D := by decide

lemma mem_flipNext {S : Finset State} {a b q p t h : ℤ}
    (hs : (a, b, q) ∈ S) (hp : |p| ≤ 1) (ht : |t| ≤ 1)
    (he : p - q - 2 * t = 4 * h + b - a) :
    (-b, -h, -t) ∈ flipNext S := by
  apply Finset.mem_biUnion.mpr
  refine ⟨(a, b, q), hs, ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨p, (mem_digits p).mpr hp, ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨t, (mem_digits t).mpr ht, ?_⟩
  have hv : p - q - 2 * t - b + a = 4 * h := by omega
  simp only [hv]
  have hm : (4 * h) % 4 = 0 := by omega
  have hd : 4 * h / 4 = h := by omega
  simp [hm, hd]

/-- The seven states for raw-zero relations. -/
def ZStates : Finset State :=
  {(0, 0, 0), (0, 0, 1), (0, 0, -1), (0, 1, -1),
    (0, -1, 1), (1, 0, 0), (-1, 0, 0)}

set_option maxHeartbeats 3000000 in
/-- Closure and the charge potential `-a`. -/
theorem zero_step {a b q p t h : ℤ}
    (hs : (a, b, q) ∈ ZStates) (hp : |p| ≤ 1) (ht : |t| ≤ 1)
    (he : p - q - 2 * t = 4 * h + b - a) :
    (b, h, t) ∈ ZStates ∧
    ((a, b, q) = (0, 0, 0) → p = 0 ∧ q = 0 ∧ (b, h, t) = (0, 0, 0)) ∧
    ((a, b, q) ≠ (0, 0, 0) →
      (((b, h, t) = (0, 0, 0) → p + q - a = 2 ∨ p + q - a = -2) ∧
       ((b, h, t) ≠ (0, 0, 0) → p + q - a = -b))) := by
  simp [ZStates, ne_eq, Prod.mk.injEq] at hs ⊢
  have hp' := abs_le.mp hp
  have ht' := abs_le.mp ht
  omega

lemma initial_zero_state (q : ℤ) (hq : |q| ≤ 1) : (0, 0, q) ∈ ZStates := by
  have hq' := abs_le.mp hq
  simp [ZStates, Prod.mk.injEq]
  omega

lemma zero_state_bound {a b q : ℤ} (hs : (a, b, q) ∈ ZStates) : |b| ≤ 1 := by
  simp [ZStates, Prod.mk.injEq] at hs
  rw [abs_le]
  omega

/-- Terminal exclusion does not need a separate bound on the completion multipliers. -/
lemma terminal_D {a q p μ ν k : ℤ}
    (hs : (-a, -ν, -q) ∈ D) (hp : |p| ≤ 1)
    (hk : k = 2 * μ - ν) (hkpos : 0 < k)
    (he : p - q = 2 * μ + ν - a) : False := by
  simp only [D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hs
  have := abs_le.mp hp
  omega

end Erdos1Disproof.Local
