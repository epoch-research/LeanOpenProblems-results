import Submission.Base
import Submission.LowerHostPacking

/-! Sharp finite hosts for the single disjoint power of a rooted template.
The characteristic, power, and exceptional parameter polynomial are all fixed
before choosing the extension degree. -/

namespace E571
open LowerHost

/-- For every sufficiently large extension degree there is a power-free host
on `2*q^|E|` vertices with `q^(2*|E|-|U|)` edges, where `q = b^t`. -/
theorem RP.lowerHost (P : RP) (hb : P.Bip) (hs : P.Simple) (hr : P.RootIndependent)
    (hu : 0 < Fintype.card P.U) (ha : Fintype.card P.U ≤ Fintype.card P.E) :
    ∃ p b t₀ : ℕ, 1 < b ∧ ∀ t : ℕ, t₀ ≤ t →
      (b ^ t) ^ (2 * Fintype.card P.E - Fintype.card P.U) ≤
        SimpleGraph.extremalNumber (2 * (b ^ t) ^ Fintype.card P.E) (P.power p).graph := by
  classical
  obtain ⟨b, hlarge, hbprime⟩ := Nat.exists_infinite_primes (sites P * sites P * width P + 1)
  let : Fact b.Prime := ⟨hbprime⟩
  have hk : sites P * sites P * width P < Fintype.card (ZMod b) := by
    rw [ZMod.card]; exact hlarge
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hu
  obtain ⟨p, G, hG, hfree⟩ := forbidden P hb hs hr ha hk x
  refine ⟨p, b, G.totalDegree + 1, hbprime.one_lt, ?_⟩
  intro t ht
  let K := GaloisField b t
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = b ^ t := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card b t (by omega)
  have hdeg : G.totalDegree < Fintype.card K := by
    rw [hq]; exact lt_trans ht (Nat.lt_pow_self hbprime.one_lt)
  obtain ⟨c, hc⟩ := BCGrid.exists_good_parameters G hG hdeg
  calc
    (b ^ t) ^ (2 * Fintype.card P.E - Fintype.card P.U) = (host P ha c).edgeFinset.card := by
      rw [← hq]; exact (card_edges (layout ha) (values P c)).symm
    _ ≤ _ := by
      simpa only [card_vertex, hq] using SimpleGraph.card_edgeFinset_le_extremalNumber (hfree c hc)

end E571
