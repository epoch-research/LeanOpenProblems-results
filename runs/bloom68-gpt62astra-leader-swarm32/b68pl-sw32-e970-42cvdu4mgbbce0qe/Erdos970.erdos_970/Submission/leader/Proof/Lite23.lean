import Submission.Proof.HostFreeze29
import Submission.Proof.L23
import Submission.Proof.NonDirect4

/-! Import-light target for the dyadic host bill. The summation shape and modulus
function match `Dyad27.shell_cells`; this declaration does not estimate that sum. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Lite23
open Finset Real Filter HostFreeze29 CRT23
open scoped Classical
noncomputable section

abbrev safe (Y : ℕ) := ⌊√(Y:ℝ)⌋₊
abbrev upper (rad : ℝ) (Y : ℕ) := ⌊√(Y:ℝ)*(log Y)^rad⌋₊
abbrev cut (rad : ℝ) (Y : ℕ) := ⌊√(Y:ℝ)/(log Y)^(rad+2)⌋₊
abbrev tr (rad : ℝ) (Y : ℕ) := ⌊(log Y)^(2*rad+8)⌋₊
abbrev idx (rad : ℝ) (Y : ℕ) := upper rad Y/(cut rad Y+1)
abbrev gr (rad : ℝ) (Y : ℕ) := Icc 1 (min (upper rad Y) (tr rad Y)) ×ˢ Icc 1 (min (upper rad Y) (tr rad Y))

/-- One true signed frozen sum for each possible second arm. -/
def Sum (Y : ℕ) (rad al : ℝ) (A : ℤ) (v : ℕ) (C : Palette) (s : ℤ) (rightTag : Bool) : ℝ :=
  let B := safe Y; let X := cut rad Y; let R := upper rad Y; let J := idx rad Y
  let A0 := Arm.D0 X R B (↑B.primesLE); let A1 := Arm.D1 X R B ⌊(Y:ℝ)^(al/200)⌋₊ (↑B.primesLE)
  ∑ x∈gr rad Y, ∑ j∈Icc 1 J, ∑ k∈Icc 1 J,
    shellBlock C A1 (if rightTag then A1 else A0) R x.1 x.2 j k (fun q ↦ Masked23.clippedErr 1 Y (anchor 1 A v) q s)

/-- Uniform one-sided aggregate at the genuine input height and tag bank. Both the
compatibility and numerator/denominator information are explicit in `Data`. -/
def Bill : Prop := ∀ (al ah rad : ℝ), 0<al → al<ah → ah≤1/10000 → 0<rad →
  ∃ Ω : ℝ, ∀ᶠ Y : ℕ in atTop, ∀ (C : Palette) (v : ℕ) (A b : ℤ), 0<v →
    (v:ℝ)≤(Y:ℝ)^(al/1000) → |(A:ℝ)|≤(v:ℝ)*(Y:ℝ)^(1+al/1000) → On C.Fᶜ v →
    (∀p∈C.T, p∈(safe Y).primesLE ∧ (Y:ℝ)^al≤p ∧ (p:ℝ)≤(Y:ℝ)^ah) → (∑p∈C.T,(p:ℝ)⁻¹)≤2 →
    ∀ L : Lift ((upper rad Y)^2) v A b (safe Y).primesLE C.F,
      Data v A b (safe Y).primesLE C.F → ∀ rightTag : Bool, Sum Y rad al A v C L.c rightTag ≤ Ω*Y

end
end Erdos970.Lite23
