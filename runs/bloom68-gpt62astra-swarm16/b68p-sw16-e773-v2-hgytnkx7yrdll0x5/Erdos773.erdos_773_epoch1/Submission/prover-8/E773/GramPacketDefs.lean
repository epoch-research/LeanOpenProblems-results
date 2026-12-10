import Submission.E773.GramDefs

/-!
# Packet definitions for the E773 Gram estimates

This module defines palette averages, rational readout and its packet, the mean and dense
packet correlations, finite chirp expansions, and the parity-restricted wave average.
-/

noncomputable section
namespace E773.Gram
open Finset Complex

def avgOff (Y : ℕ) (f : ℕ → ℕ → ℂ) : ℂ :=
  (∑ m ∈ palette Y, ∑ n ∈ (palette Y).erase m, f m n) / ((palette Y).card : ℂ)^2

def avgAll (Y : ℕ) (f : ℕ → ℕ → ℂ) : ℂ :=
  (∑ m ∈ palette Y, ∑ n ∈ palette Y, f m n) / ((palette Y).card : ℂ)^2

noncomputable def readout (Y H : ℕ) (b : Pair) : Option Rat3 := by
  classical
  exact if h : ∃ r, fits Y H b r then some (Classical.choose h) else none

def packet (Y H m : ℕ) (b : Pair) (x y : ℤ) : ℂ :=
  match readout Y H b with
  | none => 0
  | some r => liftAt Y m b r x y

def pMean (Y H m : ℕ) (b : Pair) : ℂ :=
  (∑ x ∈ paramBox Y, ∑ y ∈ bigBox Y, packet Y H m b x y) / (rootN Y : ℂ)^2

def pDense (Y H m n : ℕ) (b c : Pair) : ℂ :=
   (∑ x ∈ paramBox Y, ∑ y ∈ bigBox Y, packet Y H m b x y * star (packet Y H n c x y)) /
      ((longU Y:ℂ)^2*m*n)

/-- A finite chirp expansion, with the actual physical support clipped. -/
structure Expansion where
  idx : Type
  terms : Finset idx
  coef : idx → ℂ
  loc : idx → Atom

def Expansion.size (p : Expansion) : ℝ := ∑ i ∈ p.terms, ‖p.coef i‖
def Expansion.wave (p : Expansion) (Y : ℕ) (x : ℤ) : ℂ :=
  ∑ i ∈ p.terms, p.coef i * val Y (p.loc i) x

def waveParity (Y : ℕ) (g k : Wave) : ℂ :=
    (∑ a ∈ rootBox Y, ∑ c ∈ rootBox Y, if a % 2 = c % 2 then g a * k c else 0) / (rootN Y:ℂ)^2

end E773.Gram
