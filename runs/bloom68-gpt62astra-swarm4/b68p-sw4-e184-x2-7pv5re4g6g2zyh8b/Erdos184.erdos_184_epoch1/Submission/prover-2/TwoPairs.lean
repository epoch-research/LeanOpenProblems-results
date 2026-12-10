import FormalConjecturesUtil

/-! # Simultaneously coloring two perfect matchings -/

namespace Erdos184.Turns

/-- Two fixed-point-free involutions on a finite type admit a common two-coloring:
traversing an edge of either involution negates the color. -/
theorem exists_toggle_coloring {E : Type*} [Finite E] (p q : Equiv.Perm E)
    (hp : Function.Involutive p) (hq : Function.Involutive q)
    (hpf : ∀ x, p x ≠ x) (hqf : ∀ x, q x ≠ x) :
    ∃ c : E → Bool, ∀ x, c (p x) = !(c x) ∧ c (q x) = !(c x) := by
  classical
  let h := q * p
  have reflect (x : E) : h (p (h x)) = p x := by
    change q (p (p (q (p x)))) = p x
    rw [hp, hq]
  -- If h^(n+2) x = p x, cancel an h on each side to get the same
  -- equation with exponent n at the new point h x.
  have sep (n : ℕ) (x : E) : (h ^ n) x ≠ p x := by
    induction n using Nat.twoStepInduction generalizing x with
    | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using (hpf x).symm
    | one => simpa only [pow_one, h, Equiv.Perm.mul_apply] using hqf (p x)
    | more n ih _ =>
      intro he
      apply ih (h x)
      apply h.injective
      rw [reflect, ← he, pow_succ' h (n + 1), pow_succ h n]
      rfl
  -- Compare the two distinct h-cycles incident to a matching edge.
  let O := Quotient (Equiv.Perm.SameCycle.setoid h)
  let orb (x : E) : O := Quotient.mk _ x
  have distinct (x : E) : orb x ≠ orb (p x) := by
    intro he
    have hs : h.SameCycle x (p x) := Quotient.exact he
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    exact sep n x hn
  have orb_h (x : E) : orb (h x) = orb x := Quotient.sound
    (show h.SameCycle (h x) x from Equiv.Perm.SameCycle.rfl.apply_left)
  have orb_q (x : E) : orb (q x) = orb (p x) := by
    simpa only [h, Equiv.Perm.mul_apply, hp x] using orb_h (p x)
  have orb_pq (x : E) : orb (p (q x)) = orb x := by
    simpa only [h, Equiv.Perm.mul_apply, hp (q x), hq x] using (orb_h (p (q x))).symm
  let : LinearOrder O := linearOrderOfSTO WellOrderingRel
  refine ⟨fun x ↦ decide (orb x < orb (p x)), fun x ↦ ?_⟩
  have flip : decide (orb (p x) < orb x) = !(decide (orb x < orb (p x))) := by
    rcases lt_or_gt_of_ne (distinct x) with hlt | hgt
    · simp [hlt, hlt.asymm]
    · simp [hgt, hgt.asymm]
  constructor
  · simpa only [hp x] using flip
  · simpa only [orb_q x, orb_pq x] using flip

end Erdos184.Turns
