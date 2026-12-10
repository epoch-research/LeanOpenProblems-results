import Submission.EG.Basic

/-! # Orienting paired incidences

An alternating circuit of two matchings can be oriented in either direction.
We use this on graph darts to choose a balanced orientation with prescribed
pairs of opposite signs at each vertex.
-/

namespace EG184
open SimpleGraph
open scoped Classical

/-- The union of two fixed-point-free matchings is two-colorable.  The orbits of
`g ∘ f` are the two possible directions around each alternating circuit. -/
theorem alternating_sides {A : Type*} [Finite A] (f g : A → A)
    (hf : Function.Involutive f) (hg : Function.Involutive g)
    (nf : ∀ x, f x ≠ x) (ng : ∀ x, g x ≠ x) :
    ∃ C : A → Prop, (∀ x, C (f x) ↔ ¬ C x) ∧ (∀ x, C (g x) ↔ ¬ C x) := by
  classical
  let p : Equiv.Perm A := (hf.toPerm f).trans (hg.toPerm g)
  have hpf (x : A) : p (f (p x)) = f x := by
    change g (f (f (g (f x)))) = f x
    rw [hf, hg]
  -- A circuit cannot contain its own reversal: removing a step at either
  -- end would eventually exhibit a fixed point of one of the matchings.
  have noPow (n : ℕ) : ∀ x : A, (p ^ n) x ≠ f x := by
    induction n using Nat.twoStepInduction with
    | zero => exact fun x => (nf x).symm
    | one =>
      intro x
      rw [pow_one]
      exact ng (f x)
    | more n ih _ =>
      intro x hx
      apply ih (p x)
      apply p.injective
      rw [hpf]
      simpa only [pow_succ' p (n + 1), pow_succ p n, Equiv.Perm.mul_apply] using hx
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : A → Q := Quotient.mk _
  have hne (x : A) : q x ≠ q (f x) := by
    intro heq
    have h : p.SameCycle x (f x) := Quotient.exact heq
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact noPow n x hn
  have hq (x : A) : q (p x) = q x :=
    Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := x))
  have hgf (x : A) : q (g x) = q (f x) := by
    simpa only [show p (f x) = g x by change g (f (f x)) = g x; rw [hf]] using hq (f x)
  let : LinearOrder Q := linearOrderOfSTO WellOrderingRel
  refine ⟨fun x => q x < q (f x), ?_, ?_⟩
  · intro x
    dsimp only
    rw [hf, not_lt, le_iff_lt_or_eq]
    simp [hne x |>.symm]
  · intro x
    dsimp only
    rw [hgf x, ← hgf (g x), hg, not_lt, le_iff_lt_or_eq]
    simp [hne x |>.symm]

end EG184
