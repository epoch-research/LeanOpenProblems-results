import Submission.Proof66.Work66.Protected

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Slot


/-- Physical properties for one slot realizing one signed coefficient word. -/
structure ForWord {J : ℕ} (b : Fin J → Bool) (T S D r : ℕ) (l : E66.Slot) : Prop where
  prime : l.p.Prime
  spacer_eq : l.S = S
  prime_gt : 2*(T+J) < l.p
  signs : ∀ i, @legendreSym l.p ⟨prime⟩ ((T+i.val : ℕ) : ℤ) = if b i then 1 else -1
  log_colors : Real.log l.C ≤ 3/(D:ℝ) * Real.log l.p
  protect : E66.Slot.IsProtected T J r l
  parabola : let _ : Fact l.p.Prime := ⟨prime⟩; ∀ u x : ℕ,
             l.val u x = ((x:ZMod l.p)^2/(↑(T+u):ZMod l.p)).val

end E66.Slot
