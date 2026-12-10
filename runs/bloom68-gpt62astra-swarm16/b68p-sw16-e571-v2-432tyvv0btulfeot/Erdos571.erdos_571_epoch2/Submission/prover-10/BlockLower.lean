import Submission.NoBlocks
import Submission.TransferOmega
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Lower bounds for graphs carrying many blocks

Choose a sufficiently large prime once, depending only on the three label sets. Generic
coefficients over its extensions produce hosts avoiding the specified graph, and interpolation
between the resulting geometric sample sizes gives the lower bound for all large `n`.
-/

namespace Erdos571.LBGraph
open SimpleGraph Filter Asymptotics Fintype

/-- A uniform threshold for the number of disjoint petals needed in a lower-bound certificate. -/
theorem lower_bound (A B C : Type) [Fintype A] [Fintype B] [Fintype C] [Nonempty B]
    (hbc : card B ≤ card C) :
    ∃ Q : ℕ, ∀ {p : ℕ}, Q ≤ p → ∀ {V : Type} (H : SimpleGraph V), H.Connected →
      Blocks H (Fin p) A B C →
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - (card B : ℝ) / card C)) =O[atTop]
        (fun n ↦ (extremalNumber n H : ℝ)) := by
  classical
  let s := card C - card B
  have hb : card C = card B + s := by dsimp [s]; omega
  let m := blockM A B C s
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (m^2 * (card B + s + s) + 1)
  let _ : Fact q.Prime := ⟨hprime⟩
  have hqF : m^2 * (card B + s + s) < Nat.card (ZMod q) := by
    rw [Nat.card_zmod]; omega
  obtain ⟨D,Q,hQ⟩ := noBlocks (ZMod q) A B C s hb hqF
  refine ⟨Q, ?_⟩
  intro p hp V H hconn blocks
  apply TransferOmega.isBigO_extremalNumber_of_connected hprime.one_lt
    ((Fintype.card_pos (α := B)).trans_le hbc) hbc hconn
  let σ := LB.Coeff (card B) (ZMod q) m
  let M := genericBound (ZMod q) σ D
  filter_upwards [eventually_ge_atTop (max 1 M)] with j hj
  have hj0 : j ≠ 0 := by omega
  let K := GaloisField q j
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Nat.card K = q^j := GaloisField.card q j hj0
  have hK' : card K = q^j := Nat.card_eq_fintype_card.symm.trans hK
  have hM : M < Nat.card K := by
    rw [hK]; exact ((le_max_right 1 M).trans hj).trans_lt (Nat.lt_pow_self hprime.one_lt)
  obtain ⟨c,hc⟩ := exists_genericUpTo_of_lt_card (ZMod q) σ D hM
  let g := LB.form (s := s) c
  have hf : H.Free (host g) := by
    rintro ⟨f⟩
    exact hQ c hp hc (blocks.map f)
  have he := card_edgeFinset_le_extremalNumber hf
  have he' := card_edges g
  have hv : Fintype.card ((Fin (card B+s) → K) ⊕ (Fin (card B+s) → K)) =
      2*(q^j)^(card C) := by
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, hK', ← hb, two_mul]
  have hpow : card B + s + s = 2*card C - card B := by omega
  rw [he', hK', hpow, hv] at he
  exact he

end Erdos571.LBGraph
