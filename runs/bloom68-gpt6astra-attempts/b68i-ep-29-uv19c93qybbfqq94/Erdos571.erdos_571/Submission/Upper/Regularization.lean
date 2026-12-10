import Submission.Upper.Regularization.Peeling
import Submission.Upper.Regularization.Maximal

/-! Density-preserving almost-regularization, proved from finite counting.
The output is an induced subgraph. No logarithmic loss, asymptotic oracle,
or assumed regularization theorem is used. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
open Finset Function SimpleGraph
open scoped Classical
namespace Regularization
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact finite regularization at a prescribed cutoff. The normalized edge
density loses at most a factor four; the almost-regularity constant is `8*K`
and is independent of the host order and its normalized density. -/
theorem regularize_density (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : ℕ) (hK : 2 ≤ K) (hKpow : (20 : ℝ) ≤ (K : ℝ)^α)
    (C : ℝ) (hC : 0 < C) (hn : 0 < Fintype.card V)
    (hdensity : C*(Fintype.card V : ℝ)^(1+α) ≤ (G.edgeFinset.card : ℝ)) :
    ∃ (S : Finset V) (d : ℕ), S.Nonempty ∧ 1 ≤ d ∧
      (∀ v : S, d ≤ (G.induce (S : Set V)).degree v ∧
        (G.induce (S : Set V)).degree v ≤ (8*K)*d) ∧
      (C/4)*(S.card : ℝ)^(1+α) ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
  have hnR : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hnPow : 0 < (Fintype.card V : ℝ)^(1+α) := Real.rpow_pos_of_pos hnR _
  have hedge : 0 < (G.edgeFinset.card : ℝ) := (mul_pos hC hnPow).trans_le hdensity
  have hmass : 0 < mass G univ := by
    rw [mass_univ]
    have : 0 < G.edgeFinset.card := by exact_mod_cast hedge
    omega
  obtain ⟨U, hU, hE, hwhole, hmax⟩ := maximal_density G (1+α) hmass
  obtain ⟨S, d, hSU, hS, hd, hkeep, hdeg⟩ := regular_subset G U hU hE α hα hα1 K hK hKpow hmax
  refine ⟨S, d, hS, hd, fun v => by simpa only [degree_induce] using hdeg v.val v.property, ?_⟩
  have hp : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr hU
  have hpPow : 0 < (U.card : ℝ)^(1+α) := Real.rpow_pos_of_pos hp _
  have hnormalized : 2*C ≤ (mass G univ : ℝ)/(Fintype.card V : ℝ)^(1+α) := by
    apply (le_div_iff₀ hnPow).mpr
    rw [mass_univ]
    push_cast
    nlinarith
  have hUdense : (2*C)*(U.card : ℝ)^(1+α) ≤ (mass G U : ℝ) :=
    (le_div_iff₀ hpPow).mp (hnormalized.trans hwhole)
  have hScard : (S.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card hSU
  have hpmono : (S.card : ℝ)^(1+α) ≤ (U.card : ℝ)^(1+α) :=
    Real.rpow_le_rpow (by positivity) hScard (by linarith)
  have heS := mass_eq_twice_edges G S
  have heSR : (mass G S : ℝ) = 2*((G.induce (S : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast heS
  have hh := mul_le_mul_of_nonneg_left hpmono hC.le
  nlinarith

end Regularization

/-- Uniform density-preserving regularization. It is deliberately formulated
for arbitrary hosts: the shared PathNegligible interface does not require a
bipartite host, so an unnecessary extra maximum-cut loss is avoided. -/
theorem almost_regularization (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : ℝ),
        0 < n → 0 < C → C*(n : ℝ)^(1+α) ≤ (G.edgeFinset.card : ℝ) →
        ∃ (S : Finset (Fin n)) (d : ℕ), S.Nonempty ∧ 1 ≤ d ∧
          (∀ v : S, d ≤ (G.induce (S : Set (Fin n))).degree v ∧
            (G.induce (S : Set (Fin n))).degree v ≤ K*d) ∧
          (C/4)*(S.card : ℝ)^(1+α) ≤ ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) := by
  obtain ⟨K, hK, hKpow⟩ := Regularization.exists_cutoff α hα
  refine ⟨8*K, by omega, ?_⟩
  intro n G _ C hn hC hden
  exact Regularization.regularize_density G α hα hα1 K hK hKpow C hC
    (by simpa using hn) (by simpa using hden)

end Erdos571.Upper
