import FormalConjecturesUtil

/-! Finite-field size choices and dyadic relabeling for algebraic lower bounds. -/
namespace Erdos571FiniteFieldParameters

lemma field_le_mean {q : ℝ} (hq : 1 ≤ q) {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) :
    q ≤ q ^ (2 * b) / q ^ a := by
  have hq0 : 0 < q := by linarith
  rw [le_div_iff₀ (pow_pos hq0 a)]
  calc
    q * q ^ a = q ^ (a + 1) := by rw [pow_succ]; ring
    _ ≤ q ^ (2 * b) := pow_le_pow_right₀ hq (by omega)

lemma certificate_plus_lower_tail_lt_one {q : ℝ} {D a b : ℕ}
    (hq : 16 ≤ q) (hD : 2 * (D : ℝ) ≤ q) (hb : 0 < b) (hab : a ≤ b) :
    (D : ℝ) / q + 4 / (q ^ (2 * b) / q ^ a) < 1 := by
  have hq0 : 0 < q := by linarith
  have hm : 16 ≤ q ^ (2 * b) / q ^ a :=
    hq.trans (field_le_mean (by linarith) hb hab)
  have hm0 : 0 < q ^ (2 * b) / q ^ a := by positivity
  have hpD : (D : ℝ) / q ≤ 1 / 2 := (div_le_iff₀ hq0).mpr (by linarith)
  have hp4 : 4 / (q ^ (2 * b) / q ^ a) ≤ 1 / 4 :=
    (div_le_iff₀ hm0).mpr (by linarith)
  linarith

lemma dyadic_parameters (D a b k : ℕ) (hb : 0 < b) (hab : a ≤ b)
    (hk : 2 * D + 16 ≤ k) :
    k ≠ 0 ∧ 2 * D ≤ 2 ^ k ∧ (8 : ℝ) < (2 : ℝ) ^ (k * (2 * b)) / (2 : ℝ) ^ (k * a) ∧
      (D : ℝ) / (2 : ℝ) ^ k +
        4 / ((2 : ℝ) ^ (k * (2 * b)) / (2 : ℝ) ^ (k * a)) < 1 := by
  have hkpow : k < 2 ^ k := Nat.lt_two_pow_self
  have hq16 : (16 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (show 16 ≤ 2 ^ k by omega)
  have hqD : 2 * (D : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (show 2 * D ≤ 2 ^ k by omega)
  have hmean : (2 : ℝ) ^ k ≤ (2 ^ k : ℝ) ^ (2 * b) / (2 ^ k : ℝ) ^ a :=
    field_le_mean (by linarith) hb hab
  have hgood := certificate_plus_lower_tail_lt_one hq16 hqD hb hab
  rw [← pow_mul, ← pow_mul] at hmean hgood
  exact ⟨by omega, by omega, by linarith, hgood⟩

theorem exists_field_of_dyadic_card (k : ℕ) (hk : k ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K),
      Fintype.card K = 2 ^ k := by
  let K := GaloisField 2 k
  letI : Fintype K := Fintype.ofFinite K
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 k hk

open SimpleGraph Classical in
theorem dyadic_constructions_of_finite_fields {W : Type*} (H : SimpleGraph W)
    (b c N : ℕ) (D : ℝ)
    (h : ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      N ≤ Fintype.card K →
        ∃ G : SimpleGraph ((Fin b → K) ⊕ (Fin b → K)), H.Free G ∧
          (Fintype.card K : ℝ) ^ c ≤ D * (G.edgeFinset.card : ℝ)) :
    ∀ k : ℕ, N + 1 ≤ k →
      ∃ G : SimpleGraph (Fin (2 * (2 ^ k) ^ b)), H.Free G ∧
        (2 : ℝ) ^ (k * c) ≤ D * (G.edgeFinset.card : ℝ) := by
  classical
  intro k hk
  obtain ⟨K, hK, hfin, halg, hcard⟩ := exists_field_of_dyadic_card k (by omega)
  letI := hK
  letI := hfin
  letI := halg
  have hN : N ≤ Fintype.card K := by
    rw [hcard]
    have hpow : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  obtain ⟨G, hfree, he⟩ := h K hN
  have hc : Fintype.card ((Fin b → K) ⊕ (Fin b → K)) = 2 * (2 ^ k) ^ b := by
    simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, hcard]
    ring
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨G.map e, (SimpleGraph.free_congr_right (SimpleGraph.Iso.map e G)).mp hfree, ?_⟩
  have hq : (Fintype.card K : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast hcard
  rw [hq, ← pow_mul] at he
  have heq : (G.map e).edgeFinset.card = G.edgeFinset.card := by
    have hEq := (SimpleGraph.Iso.map e G).card_edgeFinset_eq
    simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hEq.symm
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at he heq ⊢
  rwa [heq]

end Erdos571FiniteFieldParameters
