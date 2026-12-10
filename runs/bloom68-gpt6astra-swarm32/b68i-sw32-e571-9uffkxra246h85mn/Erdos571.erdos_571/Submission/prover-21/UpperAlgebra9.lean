import FormalConjecturesUtil

/-!
# Real-power algebra for extremal upper bounds

Cancellation and root-taking steps after a good-path count, together with a
maximum-degree-to-edge-count estimate.
-/

open scoped BigOperators

namespace Erdos571UpperAlgebra

lemma rpow_le_of_count_bound {m : ℕ} {α A C n K d : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hK : 0 ≤ K)
    (hcount : A * d ^ m ≤ C * n * (K * d) ^ α) :
    d ^ ((m : ℝ) - α) ≤ (C * K ^ α / A) * n := by
  rw [Real.rpow_sub hd, Real.rpow_natCast,
    div_le_iff₀ (Real.rpow_pos_of_pos hd α)]
  apply (mul_le_mul_iff_right₀ hA).mp
  calc
    A * d ^ m ≤ C * n * (K * d) ^ α := hcount
    _ = A * ((C * K ^ α / A * n) * d ^ α) := by
      rw [Real.mul_rpow hK hd.le]
      field_simp

lemma le_mul_rpow_of_rpow_le {d B n σ : ℝ}
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hn : 0 ≤ n) (hσ : 0 < σ)
    (hpow : d ^ σ ≤ B * n) :
    d ≤ B ^ (1 / σ) * n ^ (1 / σ) := by
  rw [← Real.mul_rpow hB hn, one_div]
  exact (Real.le_rpow_inv_iff_of_pos hd (mul_nonneg hB hn) hσ).mpr hpow

/-- The final cancellation/root-taking step in an anchored-subdivision count. -/
theorem degree_bound_of_count_bound {m : ℕ} {α A C n K d : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hK : 0 ≤ K) (hC : 0 ≤ C) (hn : 0 ≤ n)
    (hα : α < m)
    (hcount : A * d ^ m ≤ C * n * (K * d) ^ α) :
    d ≤ (C * K ^ α / A) ^ (1 / ((m : ℝ) - α)) *
      n ^ (1 / ((m : ℝ) - α)) := by
  apply le_mul_rpow_of_rpow_le hd.le (by positivity) hn (by linarith)
  exact rpow_le_of_count_bound hA hd hK hcount

open scoped Classical in
/-- The handshaking lemma with a real maximum-degree bound. -/
theorem card_edges_le_half_card_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) {D : ℝ} (hdeg : ∀ v, (G.degree v : ℝ) ≤ D) :
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * D / 2 := by
  have hs : (∑ v, (G.degree v : ℝ)) ≤ (Fintype.card V : ℝ) * D := by
    calc
      (∑ v, (G.degree v : ℝ)) ≤ ∑ _v : V, D := Finset.sum_le_sum fun v hv => hdeg v
      _ = _ := by simp
  have he : (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  linarith

open scoped Classical in
/-- A positive-power bound for a reference degree gives the corresponding edge exponent. -/
theorem card_edges_rpow_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {d B K σ : ℝ}
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hK : 0 ≤ K) (hσ : 0 < σ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ K * d)
    (hpow : d ^ σ ≤ B * (Fintype.card V : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ (K * B ^ (1 / σ) / 2) *
      (Fintype.card V : ℝ) ^ (1 + 1 / σ) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hdb := le_mul_rpow_of_rpow_le hd hB hn.le hσ hpow
  calc
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (K * d) / 2 :=
      card_edges_le_half_card_mul G hdeg
    _ ≤ (Fintype.card V : ℝ) *
        (K * (B ^ (1 / σ) * (Fintype.card V : ℝ) ^ (1 / σ))) / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdb hK) hn.le) (by norm_num)
    _ = (K * B ^ (1 / σ) / 2) * (Fintype.card V : ℝ) ^ (1 + 1 / σ) := by
      rw [Real.rpow_add hn, Real.rpow_one]
      ring

open scoped Classical in
/-- Combined anchored-path count and maximum-degree bound. -/
theorem card_edges_bound_of_count_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {m : ℕ} {α A C K d : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hK : 0 ≤ K) (hC : 0 ≤ C) (hα : α < m)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ K * d)
    (hcount : A * d ^ m ≤ C * (Fintype.card V : ℝ) * (K * d) ^ α) :
    (G.edgeFinset.card : ℝ) ≤
      (K * (C * K ^ α / A) ^ (1 / ((m : ℝ) - α)) / 2) *
        (Fintype.card V : ℝ) ^ (1 + 1 / ((m : ℝ) - α)) := by
  apply card_edges_rpow_bound G hd.le (by positivity) hK (by linarith) hdeg
  exact rpow_le_of_count_bound hA hd hK hcount

end Erdos571UpperAlgebra
