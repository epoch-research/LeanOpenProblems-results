import FormalConjecturesUtil

/-!
# Orientation of two matchings

The union of two fixed-point-free involutions is two-colourable.  The orbits of their
product are exchanged in pairs by either involution, and give the two colour classes.
-/

namespace Erdos184

open Equiv Equiv.Perm

/-- Two fixed-point-free involutions admit a common two-colouring on which both reverse colours. -/
theorem exists_bool_alternating {α : Type*} (a b : Perm α)
    (ha : Function.Involutive a) (hb : Function.Involutive b)
    (ha' : ∀ x, a x ≠ x) (hb' : ∀ x, b x ≠ x) :
    ∃ c : α → Bool, (∀ x, c (a x) = !c x) ∧ (∀ x, c (b x) = !c x) := by
  classical
  let r := a * b
  have haa : a * a = 1 := Perm.ext ha
  have hbb : b * b = 1 := Perm.ext hb
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_left haa
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
  have hconj : SemiconjBy a r r⁻¹ := by
    change a * (a * b) = (a * b)⁻¹ * a
    rw [mul_inv_rev, hai, hbi, ← mul_assoc, haa, one_mul, mul_assoc, haa, mul_one]
  have hrev (k : ℤ) (x : α) : a ((r ^ k) x) = (r ^ (-k)) (a x) := by
    have h := congrArg (fun p : Perm α => p x) (hconj.zpow_right k).eq
    simpa only [mul_apply, inv_zpow, zpow_neg] using h
  have hpow (k j : ℤ) (x : α) : (r ^ k) ((r ^ j) x) = (r ^ (k+j)) x := by
    rw [zpow_add, mul_apply]
  have hne (x : α) : ¬ r.SameCycle x (a x) := by
    rintro ⟨k, hk⟩
    let j := k / 2
    have hor : k = j + j ∨ k = j + j + 1 := by dsimp [j]; omega
    rcases hor with he | ho
    · apply ha' ((r ^ j) x)
      rw [hrev, ←hk, hpow]
      congr 2
      omega
    · have h : a ((r ^ j) x) = r ((r ^ j) x) := by
        rw [hrev, ←hk, hpow]
        conv_rhs => lhs; rw [← zpow_one r]
        rw [hpow]
        congr 2
        omega
      apply hb' ((r ^ j) x)
      exact a.injective h.symm
  let Q := Quotient (SameCycle.setoid r)
  let key : α → Q := Quotient.mk _
  have hd (x : α) : key x ≠ key (a x) := fun h => hne x (Quotient.exact h)
  have hkey (x : α) : key (r x) = key x := Quotient.sound (SameCycle.rfl.apply_left)
  let : LinearOrder Q := linearOrderOfSTO WellOrderingRel
  let c : α → Bool := fun x => decide (key x < key (a x))
  have hflip (x : α) : decide (key (a x) < key x) = !decide (key x < key (a x)) := by
    rcases lt_or_gt_of_ne (hd x) with h | h
    · simp [h, h.asymm]
    · simp [h, h.asymm]
  refine ⟨c, ?_, ?_⟩
  · intro x
    simpa only [c, ha x] using hflip x
  · intro x
    have h1 : key (b x) = key (a x) := by
      have h := hkey (b x)
      simpa only [r, mul_apply, hb x] using h.symm
    have h2 : key (a (b x)) = key x := hkey x
    simpa only [c, h1, h2] using hflip x

end Erdos184
