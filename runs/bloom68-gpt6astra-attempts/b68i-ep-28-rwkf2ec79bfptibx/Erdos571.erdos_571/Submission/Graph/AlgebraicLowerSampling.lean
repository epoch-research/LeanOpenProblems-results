import Submission.Graph.AlgebraicLowerGraph

/-!
# Characteristic-two finite samples of a polynomial certificate

The exceptional polynomial and its degree are fixed before the field varies.
`GaloisField 2 ℓ` carries its canonical `ZMod 2` algebra; its cardinality is
`2^ℓ` for positive `ℓ`. The sampling theorem is used over this extension, not
by evaluating the base-field polynomial only over `ZMod 2`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof

open SimpleGraph PolynomialSampling

namespace HasPolynomialCertificate

open Classical in
/-- The certificate gives dense graphs at every sufficiently large dyadic field
size. The hosts are actual graphs on `Fin (2 * (2^ℓ)^b)` and the density estimate
is integral, avoiding rounding of the half-mean. -/
theorem exists_dense_dyadic_graphs {V : Type*} {H : SimpleGraph V} {a b : ℕ}
    (hcert : HasPolynomialCertificate H a b) (hab : a ≤ b) (hb : 0 < b) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      ∃ G : SimpleGraph (Fin (2 * (2 ^ ℓ) ^ b)),
        H.Free G ∧ (2 ^ ℓ) ^ (2 * b - a) ≤ 2 * G.edgeFinset.card := by
  classical
  obtain ⟨d, hd, Δ, hΔ, hfree⟩ := hcert
  let ℓ₀ := 16 + 4 * Δ.totalDegree
  refine ⟨ℓ₀, by dsimp [ℓ₀]; omega, ?_⟩
  intro ℓ hℓ
  have hℓpos : 0 < ℓ := by dsimp [ℓ₀] at hℓ; omega
  let K := GaloisField 2 ℓ
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2 ^ ℓ := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 ℓ hℓpos.ne'
  have hℓq : ℓ ≤ 2 ^ ℓ := Nat.lt_two_pow_self.le
  have h16 : 16 ≤ Fintype.card K := by rw [hq]; dsimp [ℓ₀] at hℓ; omega
  have hdeg : 4 * Δ.totalDegree ≤ Fintype.card K := by
    rw [hq]; dsimp [ℓ₀] at hℓ; omega
  obtain ⟨c, hc, hedge⟩ := exists_dense_avoiding_map (algebraMap (ZMod 2) K)
    hab hb hd Δ hΔ h16 hdeg
  have hcard : Fintype.card (PolynomialGraph.Vertex K b) = 2 * (2 ^ ℓ) ^ b := by
    rw [PolynomialGraph.card_vertex, hq]
  let e := Fintype.equivFinOfCardEq hcard
  let G := (PolynomialGraph.graph c).map e
  let iso : PolynomialGraph.graph c ≃g G := SimpleGraph.Iso.map e _
  refine ⟨G, (SimpleGraph.free_congr_right iso).mp (hfree K c hc), ?_⟩
  calc
    (2 ^ ℓ) ^ (2 * b - a) ≤ 2 * (PolynomialGraph.graph c).edgeFinset.card := by
      rw [PolynomialGraph.card_edgeFinset_eq_zeroSet]
      simpa only [hq] using hedge
    _ = 2 * G.edgeFinset.card := by
      congr 1
      convert! iso.card_edgeFinset_eq
    _ ≤ _ := by convert! le_refl (2 * G.edgeFinset.card)

end HasPolynomialCertificate

end Erdos571Proof
