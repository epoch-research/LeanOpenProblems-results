import Submission.BlockChart
import Submission.Compression
import Submission.SelectCopies

/-! # A generic evaluation graph excludes all sufficiently large block certificates -/

namespace Erdos571.LBGraph
open Function SimpleGraph

abbrev blockL (A B : Type) [Fintype A] [Fintype B] (s : ℕ) : ℕ :=
  Fintype.card A * (Fintype.card B + s) + 2

abbrev blockM (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (s : ℕ) : ℕ :=
  blockL A B s * Fintype.card C

/-- For the indicated base field, sufficiently generic coefficients exclude the specified
block certificate, uniformly in the sufficiently large number `p` of blocks. -/
theorem noBlocks (F A B C : Type) [Field F] [Fintype F] [Fintype A] [Fintype B]
    [Fintype C] [Nonempty B] (s : ℕ) (hb : Fintype.card C = Fintype.card B + s)
    (hF : blockM A B C s ^ 2 * (Fintype.card B + s + s) < Nat.card F) :
    ∃ D Q : ℕ, ∀ {K : Type} [Field K] [Algebra F K]
      (c : LB.Coeff (Fintype.card B) F (blockM A B C s) → K) {p : ℕ},
      Q ≤ p → GenericUpTo F D c → ∀ _b : Blocks (host (LB.form (s := s) c)) (Fin p) A B C, False := by
  classical
  let a := Fintype.card B
  let l := blockL A B s
  let m := blockM A B C s
  let U := A ⊕ Fin l × B
  have hcount : Fintype.card U * (a+s) + 1 < a*m+l := by
    simp only [U,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin, m, blockM, hb]
    change (Fintype.card A + l*a)*(a+s)+1 < a*(l*(a+s))+l
    have hla : l = Fintype.card A * (a+s) + 2 := rfl
    calc (Fintype.card A + l*a)*(a+s)+1 = a*(l*(a+s))+(Fintype.card A*(a+s)+1) := by ring
      _ < a*(l*(a+s))+l := Nat.add_lt_add_left (by omega) _
  obtain ⟨D, hD⟩ := LB.compression F (a:=a) (l:=l) (m:=m) (s:=s) U hcount hF
  obtain ⟨Q, hQ⟩ := LB.select_coords F (LB.Coeff a F m) D (a+s) l
  refine ⟨D,Q,?_⟩
  intro K _ _ c p hp hc b
  let b₀ : B := Classical.ofNonempty
  let v : Fin p ↪ ((Fin (a+s) → K) ⊕ (Fin (a+s) → K)) :=
    ⟨fun i => b.label (.inr (i,b₀)), fun i i' h =>
      congrArg (Prod.fst : Fin p × B → Fin p) (Sum.inr.inj (b.label.injective h))⟩
  obtain ⟨i,j,hg⟩ := hQ v c hp hc
  let e : Fin m ↪ Fin l × C := (Fintype.equivFinOfCardEq (by simp [m,blockM,l])).symm.toEmbedding
  obtain ⟨rows,cols,hrel,hinj⟩ := chart b i e
  exact hD (pointMap b i) c rows cols (fun t => .inr (t,b₀)) j hrel hinj hg

end Erdos571.LBGraph
