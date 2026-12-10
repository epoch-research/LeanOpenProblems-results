import Submission.E713.PHSSelect
import Submission.E713.PHSBlocks

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PHS

/-- With `L` blocks the degree cap need only be `⌊2*T*L/n⌋+1`. In the
nonattainment case, smaller-order extremal numbers bound the edge deficit. -/
theorem budget {n L : ℕ} (hn : 0 < n) (hL : 0 < L) (G : SimpleGraph (Fin n))
    (hG : J.Free G) (T : ℕ) {B : ℝ}
    (bound : ∀ m ≤ 2*(n/L+1), (extremalNumber m J : ℝ) ≤ B) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ n * Dmax H ≤ 2*T*L+n ∧
      (H.edgeFinset.card = T ∨ (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + (L:ℝ)*B) ∧
      H.edgeFinset.card ≤ T := by
  let D := 2*T*L/n + 1
  obtain ⟨H, hHG, hT, hd, h⟩ := select G T D
  refine ⟨H, hHG, ?_, ?_, hT⟩
  · apply (Nat.mul_le_mul_left n hd).trans
    dsimp only [D]; rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) n
  · rcases h with he | ⟨U,hU,meet⟩
    · exact Or.inl he
    have hs : U.card * L ≤ n := by
      apply Nat.le_of_mul_le_mul_right (c := D) _ (Nat.succ_pos _)
      calc
        U.card * L * D = U.card * D * L := by ac_rfl
        _ ≤ 2*T*L := Nat.mul_le_mul_right L hU
        _ ≤ n*D := (Nat.lt_mul_div_succ _ hn).le
    have hk : U.card ≤ n/L+1 := ((Nat.le_div_iff_mul_le hL).mpr hs).trans (Nat.le_succ _)
    exact Or.inr (cover_bound (Nat.succ_pos _) (Nat.lt_mul_div_succ n hL).le hG hk meet bound)

end Erdos713Partial.Prism.PHS
