import Submission.Graph.AlgebraicLowerSampling
import Submission.Graph.AlgebraicLowerArithmetic

/-!
# Algebraic lower bounds from polynomial certificates

`lower_of_polynomial_certificate` is the final interface: for a forbidden graph
without isolated vertices, `a ≤ b`, and `b > 0`, a polynomial certificate implies
`Lower H (2 - a/b)`. There are no generic-fiber, specialization, sampling, or
asymptotic hypotheses left in this theorem.

The proof first constructs dense free graphs on `Fin (2 * (2^ℓ)^b)` over the
finite fields `GaloisField 2 ℓ`. It then selects the preceding dyadic scale and
adds isolated vertices. `HasPolynomialCertificate.exists_dense_graphs` records
the resulting actual graphs on every sufficiently large `Fin n`, with the
explicit constant `2^(-1-(b+1)*(2-a/b))`.

The padding/asymptotic lemmas are independent of how the dyadic graphs were
constructed. The forbidden vertex type need not itself be finite, so the final
interface in particular applies to every finite target requested here.
-/

noncomputable section

namespace Erdos571Proof

open SimpleGraph

namespace AlgebraicLower

open Classical in
/-- A dense sequence at dyadic field sizes gives graphs of every sufficiently
large order with the explicit padding loss. -/
theorem dense_dyadic_graphs_all_orders {V : Type*} {H : SimpleGraph V}
    {a b ℓ₀ : ℕ} (hH : ∀ v, ∃ w, H.Adj v w) (hab : a ≤ b) (hb : 0 < b)
    (hseq : ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      ∃ G : SimpleGraph (Fin (2 * (2 ^ ℓ) ^ b)),
        H.Free G ∧ (2 ^ ℓ) ^ (2 * b - a) ≤ 2 * G.edgeFinset.card) :
    ∀ n : ℕ, 2 * (2 ^ ℓ₀) ^ b ≤ n →
      ∃ G : SimpleGraph (Fin n), H.Free G ∧
        (2 : ℝ) ^ (-1 - ((b : ℝ) + 1) * (2 - (a : ℝ) / (b : ℝ))) *
          (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ)) ≤ (G.edgeFinset.card : ℝ) := by
  intro n hn
  obtain ⟨ℓ, hℓ, hfit, hnext⟩ := exists_dyadic_scale hb hn
  obtain ⟨G, hfree, hedge⟩ := hseq ℓ hℓ
  obtain ⟨G', hfree', hcount⟩ := exists_free_graph_on_fin hH hfree
    (by simpa only [Fintype.card_fin] using hfit)
  refine ⟨G', hfree', ?_⟩
  rw [hcount]
  apply density_after_padding hab hb (q := 2 ^ ℓ) ?_ hedge
  simpa only [pow_succ, Nat.mul_comm] using hnext.le

open Classical in
/-- Actual finite graphs with an eventual positive density constant imply the
project's `Lower` predicate, using the extremal-number comparison on `Fin n`. -/
theorem lower_of_eventual_dense_graphs {V : Type*} {H : SimpleGraph V} {r c : ℝ}
    (hc : 0 < c)
    (hgraphs : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ G : SimpleGraph (Fin n), H.Free G ∧ c * (n : ℝ) ^ r ≤ (G.edgeFinset.card : ℝ)) :
    Lower H r := by
  obtain ⟨n₀, hgraphs⟩ := hgraphs
  apply Asymptotics.IsBigO.of_bound c⁻¹
  apply Filter.eventually_atTop.mpr
  refine ⟨n₀, ?_⟩
  intro n hn
  obtain ⟨G, hfree, hdense⟩ := hgraphs n hn
  have hext : (G.edgeFinset.card : ℝ) ≤ (extremalNumber n H : ℝ) := by
    exact_mod_cast (show G.edgeFinset.card ≤ extremalNumber n H by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree)
  have h := mul_le_mul_of_nonneg_left (hdense.trans hext) (inv_nonneg.mpr hc.le)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r),
    abs_of_nonneg (show (0 : ℝ) ≤ extremalNumber n H by positivity)]
  simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h

open Classical in
/-- A general sequence-padding lemma, with no polynomial-certificate input. -/
theorem lower_of_dense_dyadic_graphs {V : Type*} {H : SimpleGraph V}
    {a b ℓ₀ : ℕ} (hH : ∀ v, ∃ w, H.Adj v w) (hab : a ≤ b) (hb : 0 < b)
    (hseq : ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      ∃ G : SimpleGraph (Fin (2 * (2 ^ ℓ) ^ b)),
        H.Free G ∧ (2 ^ ℓ) ^ (2 * b - a) ≤ 2 * G.edgeFinset.card) :
    Lower H (2 - (a : ℝ) / (b : ℝ)) :=
  lower_of_eventual_dense_graphs (by positivity)
    ⟨2 * (2 ^ ℓ₀) ^ b, dense_dyadic_graphs_all_orders hH hab hb hseq⟩

end AlgebraicLower

namespace HasPolynomialCertificate

open Classical in
/-- The actual `H`-free graphs after padding, with the explicit constant and no
external mathematical assumptions other than the certificate. -/
theorem exists_dense_graphs {V : Type*} {H : SimpleGraph V} {a b : ℕ}
    (hcert : HasPolynomialCertificate H a b) (hH : ∀ v, ∃ w, H.Adj v w)
    (hab : a ≤ b) (hb : 0 < b) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ G : SimpleGraph (Fin n), H.Free G ∧
        (2 : ℝ) ^ (-1 - ((b : ℝ) + 1) * (2 - (a : ℝ) / (b : ℝ))) *
          (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ)) ≤ (G.edgeFinset.card : ℝ) := by
  obtain ⟨ℓ₀, _, hseq⟩ := hcert.exists_dense_dyadic_graphs hab hb
  exact ⟨2 * (2 ^ ℓ₀) ^ b, AlgebraicLower.dense_dyadic_graphs_all_orders hH hab hb hseq⟩

/-- A polynomial certificate implies the complete extremal lower bound. -/
theorem lower {V : Type*} {H : SimpleGraph V} {a b : ℕ}
    (hcert : HasPolynomialCertificate H a b) (hH : ∀ v, ∃ w, H.Adj v w)
    (hab : a ≤ b) (hb : 0 < b) : Lower H (2 - (a : ℝ) / (b : ℝ)) :=
  AlgebraicLower.lower_of_eventual_dense_graphs (by positivity)
    (hcert.exists_dense_graphs hH hab hb)

end HasPolynomialCertificate

/-- **Algebraic lower-bound assembly.** The only hypotheses are a polynomial
certificate, absence of isolated target vertices, `a ≤ b`, and `b > 0`. -/
theorem lower_of_polynomial_certificate {V : Type*} {H : SimpleGraph V} {a b : ℕ}
    (hH : ∀ v, ∃ w, H.Adj v w) (hab : a ≤ b) (hb : 0 < b)
    (hcert : HasPolynomialCertificate H a b) : Lower H (2 - (a : ℝ) / (b : ℝ)) :=
  hcert.lower hH hab hb

namespace RootedGraph

/-- Rooted-power form. The padding hypothesis follows from the elementary
construction APIs, not from the algebraic certificate. -/
theorem lower_power_of_polynomial_certificate (F : RootedGraph)
    (hF : F.graph.Connected) (hc : F.BothColors) (hr : 0 < F.roots)
    {t a b : ℕ} (ht : 0 < t) (hab : a ≤ b) (hb : 0 < b)
    (hcert : HasPolynomialCertificate (F.power t) a b) :
    Lower (F.power t) (2 - (a : ℝ) / (b : ℝ)) :=
  hcert.lower (F.power_no_isolated hF hc hr ht) hab hb

end RootedGraph

end Erdos571Proof
