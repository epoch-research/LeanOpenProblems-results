import Submission.Proof.PacketStrataCarriers
import Submission.Proof.PacketStrataAnchored

/-! # Physical seven-packet power from a single pair-independent packet
The optional two-sided preliminary pruning is not needed. There are 30 live
Cartesian state coordinates, regardless of the occupation of the lists. -/
namespace PacketStrata
noncomputable section
open Finset Audit104
open scoped Classical

def denominator (D : ℕ) := 6 * 2^D

theorem denominator_pos (D : ℕ) : 0 < denominator D := by unfold denominator; positivity

theorem mass_pow (D n : ℕ) : (mass D n)^(denominator D) = (n:ℝ)^(2*denominator D-1) := by
  have pos := denominator_pos D
  have realpos : 0 < ((denominator D:ℕ):ℝ) := by exact_mod_cast pos
  have eq : rate D = 2-1/(denominator D:ℝ) := by simp [rate,denominator]
  unfold mass; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),← Real.rpow_natCast (n:ℝ) (2*denominator D-1)]
  congr 1; rw [eq,Nat.cast_sub (show 1 ≤ 2*denominator D by omega)]; push_cast; field_simp

namespace Physical

/-- A caller can formulate the classification on ordinary tuples without
handling chart surjectivity. The fourth block of slots is exactly the
specified vector of actual chosen centers. -/
theorem pack_surj {k : ℕ} (j₀ : Fin k) (w : Row k) :
    pack (pin w 0) (pin w 1) (pin w 2 j₀) (hub w) = w := by
  funext s; rcases s with ⟨a,j,q⟩|q
  · fin_cases a <;> fin_cases q <;> rfl
  · fin_cases q <;> rfl

/-- Direct contract on a single tuple, tuple, decoration and their seven
centers. `IndependentStates` means *each* of the three pairs of coordinate
bases is jointly independent over the finite parameter field. -/
def SevenCorner := ∀ {b : Type} [Fintype b] (p : b → ℝ) (x y : Fin 7 → ℂ) (c : ℂ) (h : Fin 7 → ℂ),
  let w := pack x y c h
  Proper w → IndependentStates (full 7) p w → Classified (Base p) w

theorem unrestricted_of_corner (h : SevenCorner) : Unrestricted 7 := by
  intro b _ p w ok _ indep
  have e := pack_surj 0 w
  exact e ▸ h p (pin w 0) (pin w 1) (pin w 2 0) (hub w) (e ▸ ok) (e ▸ indep)

/-- Exactly the pair of inputs `packet,rate` used by `first_jet_power`.
`A` is absolute: quantified before the physical table. -/
theorem seven_power (corner : SevenCorner) :
    ∃ A : ℕ, ∀ M : VelocityReflect.Table, ∃ N : ℕ, PacketBlock.Seven.PacketCap M N ∧
      N^(denominator 30) ≤ A*M.pins.card^(2*denominator 30-1) := by
  obtain ⟨C,hC⟩ := packetCap_of_generic (unrestricted_of_corner corner)
  refine ⟨C^(denominator 30),fun M ↦ ⟨_,hC M,?_⟩⟩
  have pos : 0 ≤ (C:ℝ)*mass 30 M.pins.card := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le pos) (denominator 30)
  rw [mul_pow,mass_pow] at h; exact_mod_cast h

end Physical
end
end PacketStrata
