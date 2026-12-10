import Submission.Indexed

open SimpleGraph Filter Asymptotics Fintype

namespace Erdos571.Rooted
/-- A rooted graph with `a` interior vertices and `b` edges, whose powers are contained in
connected oriented hosts with extremal upper exponent `2-a/b`. The upper hosts need not be
identical to the powers: unused isolated roots are allowed. -/
def Scheme (a b : ℕ) : Prop :=
  ∃ (R A B : Type) (_ : Fintype R) (_ : Fintype A) (_ : Fintype B) (T : OG (R ⊕ A) B)
      (ht : T.Touches), card A = a ∧ card B = b ∧
      ∀ t : ℕ, 0 < t → ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (H : OG V E),
        Nonempty E ∧ H.G.Connected ∧ Nonempty (OMap (T.blow (Fin t) ht) H) ∧
        (fun n : ℕ => (extremalNumber n H.G : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^(2-(a:ℝ)/b))
end Erdos571.Rooted
