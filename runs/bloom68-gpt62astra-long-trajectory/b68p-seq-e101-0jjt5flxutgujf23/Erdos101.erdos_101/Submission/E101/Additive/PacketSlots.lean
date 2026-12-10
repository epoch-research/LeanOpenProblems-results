import Submission.E101.Additive.PivotPhysical

/-! Five actual surviving low slots, starting with the zero key, and their
fourth-generator mates in each designated bank. All checks are on *formal
keys* and use kernel reduction, independently of the real specialization. -/
namespace E101.Terminal.Packet
open Pivot Pivot.Role

/-- The first three banks. -/
abbrev Bank := Fin 3
def role (b : Bank) : Role := ![A,B,C] b
private def idx (b : Bank) (i : Fin 5) := if b=2 then (![0,1,4,8,9] : Fin 5 → Nat) i
  else (![0,1,4,7,8] : Fin 5 → Nat) i
private def mateIdx (b : Bank) (i : Fin 5) := if b=2 then (![2,3,6,10,11] : Fin 5 → Nat) i
  else (![2,3,6,9,10] : Fin 5 → Nat) i

def low (b : Bank) (i : Fin 5) : Slot (role b) := ⟨idx b i,by revert b i; decide +kernel⟩
def high (b : Bank) (i : Fin 5) : Slot (role b) := ⟨mateIdx b i,by revert b i; decide +kernel⟩

theorem low_injective (b : Bank) : Function.Injective (low b) := by intro i j; revert b i j; decide +kernel
theorem low_moved (b : Bank) : low b 0 ≠ high b 0 := by revert b; decide +kernel
theorem low_zero (b : Bank) (f : Factor) : key (role b) (low b 0) f = .zero := by revert b f; decide +kernel

private theorem key_pair (b : Bank) (i : Fin 5) (f : Factor) :
    if f=3 then key (role b) (low b i) f = .zero ∧ key (role b) (high b i) f = .one
    else key (role b) (low b i) f = key (role b) (high b i) f := by revert b i f; decide +kernel

theorem phi_low (p : Point ℝ) (b : Bank) (f : Factor) : p.eval (phi (role b) (low b 0) f)=0 := by
  rw [phi,low_zero]; rfl

theorem phi_pair (p : Point ℝ) (b : Bank) (i : Fin 5) (f : Factor) :
    p.eval (phi (role b) (high b i) f) = p.eval (phi (role b) (low b i) f) + if f=3 then 1 else 0 := by
  have h := key_pair b i f
  by_cases e : f=3
  · rw [if_pos e] at h; rw [if_pos e,phi,phi,h.1,h.2]; exact (zero_add _).symm
  · rw [if_neg e] at h; rw [if_neg e,add_zero,phi,phi,h]

theorem level_low (p : Point ℝ) (b : Bank) : p.eval (level (role b) (low b 0)) = p.eval (start (role b)) := by
  simp [level,levelAt,sum5,phi_low]

end E101.Terminal.Packet
