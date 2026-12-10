import Submission.Defs
import Submission.LightHeavy
import Submission.LightColors

/-! Many light, position-colored paths in an almost regular graph with small moments. -/

namespace Erdos571

open LightPathCount
open scoped Classical

/-- With the moment bounds through length `k+1`, some color and endpoint fiber
retains a constant fraction (up to endpoint averaging) of the simple length-`k+3` paths. -/
theorem light_paths (k K C : ℕ) (hK : 0 < K) (hC : 0 < C) :
    ∃ M A : ℕ, 0 < A ∧
      ∀ (X : Type) [Fintype X] [Nonempty X] (G : SimpleGraph X) [DecidableRel G.Adj] (d : ℕ),
        2*(k+4) ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
        (∀ j, 1 ≤ j → j ≤ k+1 → moment G j ≤ C * Fintype.card X * (K*d)^j) →
        ∃ (col : X → Fin (k+4)) (a b : X),
          d^(k+3) ≤ A * Fintype.card X * Fintype.card (GoodSeq G k M col a b) := by
  let Q := 2^(k+3)
  let H := (k+4)^2 * C * K^(k+3)
  let M := (H*Q)*2
  let A := 2*Q*(k+4)^(k+4)
  refine ⟨M,A,?_,?_⟩
  · dsimp only [A,Q]; positivity
  intro X _ _ G _ d hd hdeg hm
  let S := Fintype.card (SimpleSeq G (k+3))
  let B := Fintype.card (BadSeq G k M)
  let T := Fintype.card (Survivor G k M)
  have hs : Fintype.card X * d^(k+3) ≤ Q * S :=
    simple_count (k+3) d hd (fun v => (hdeg v).1)
  have hHQ : 0 < H * Q := by dsimp only [H,Q]; positivity
  have hb : (H*Q) * (2*B) ≤ (H*Q) * S := calc
    _ = M * B := by dsimp only [M]; ac_rfl
    _ ≤ (k+4)^2 * (C * Fintype.card X * (K*d)^(k+3)) :=
      bad_count k M C (K*d) (fun v => (hdeg v).2) hm
    _ = H * (Fintype.card X * d^(k+3)) := by dsimp only [H]; rw [mul_pow]; ring
    _ ≤ H * (Q * S) := Nat.mul_le_mul_left _ hs
    _ = _ := (mul_assoc ..).symm
  have hhalf : 2*B ≤ S := Nat.le_of_mul_le_mul_left hb hHQ
  have hsplit : S ≤ T+B := split_simple G k M
  have hkeep : S ≤ 2*T := by omega
  obtain ⟨col,a,b,hcg⟩ := color_count G k M
  refine ⟨col,a,b,?_⟩
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card X) _ Fintype.card_pos
  calc
    _ ≤ Q * S := hs
    _ ≤ Q * (2*T) := Nat.mul_le_mul_left _ hkeep
    _ = (Q*2) * T := (mul_assoc ..).symm
    _ ≤ (Q*2) * ((k+4)^(k+4) * Fintype.card X ^ 2 * Fintype.card (GoodSeq G k M col a b)) :=
      Nat.mul_le_mul_left _ hcg
    _ = _ := by dsimp only [A]; rw [pow_two]; ac_rfl

end Erdos571
