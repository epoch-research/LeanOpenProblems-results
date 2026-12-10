import Submission.LowerFree
import Mathlib.FieldTheory.Finite.GaloisField

/-! Finite-field lower bound for powers of rooted bipartite templates. -/

namespace Ex571
open SimpleGraph MvPolynomial Lower
open scoped Classical
noncomputable section

/-- On two tagged copies of `𝔽_(2^m)^b`, a heaviest level of a certified system of `a`
polynomials has the required density and avoids a fixed clean power of `T`. -/
theorem tpl_lower_finite (T : Tpl) (ha : 0 < T.a) (hb : T.a ≤ T.b) :
    ∃ t m0 : ℕ, 0 < t ∧ ∀ m ≥ m0, ∃ G : SimpleGraph (Fin (2 * (2 ^ m) ^ T.b)),
      (T.power t).Free G ∧ (2 ^ m) ^ (2 * T.b - T.a) ≤ G.edgeFinset.card := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp ha
  obtain ⟨g, t, hg, ht, hfree⟩ := free_certificate T u
  refine ⟨t, g.totalDegree + 1, ht, ?_⟩
  intro m hm
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ m :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 m (by omega))
  have hdeg : g.totalDegree < Fintype.card K := by
    rw [hcard]; exact (Nat.lt_of_succ_le hm).trans Nat.lt_two_pow_self
  obtain ⟨c, hc⟩ := exists_good_specialization (L := K) hg hdeg
  obtain ⟨l, hl⟩ := dense_level (a := T.a) (b := T.b) (by omega) (system T c)
  apply transport_graph (levelGraph (system T c) l) (T.power t) _ (hfree c hc l)
  · rw [← hcard]; exact hl.trans (levelGraph_edges _ _)
  · simp [Host, hcard]

end
end Ex571
