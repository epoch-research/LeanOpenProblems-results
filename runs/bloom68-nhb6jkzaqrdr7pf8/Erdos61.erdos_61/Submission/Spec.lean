import FormalConjecturesUtil
import Submission.SemiPureTree

/-!
# Erdős Problem 61 -- Erdős–Hajnal Conjecture

*Reference:* [erdosproblems.com/61](https://erdosproblems.com/61)
-/

open Filter
open SimpleGraph
open Real

namespace Erdos61

/-
For a graph $H$, consider all graphs $G$ that do not contain $H$ as an induced subgraph.
We would like to find a lower bound $f(n)$ such that every such $G$ on $n$ vertices
has a clique or independent set of size $\ge f(n)$ for sufficiently large $n$.
-/
def IsErdosHajnalLowerBound {α : Type*} [Fintype α] [DecidableEq α]
  (H : SimpleGraph α) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
    (¬∃ g : α ↪ Fin n, H = G.comap g) → G.indepNum ≥ f n ∨ G.cliqueNum ≥ f n

/-- Reduction of `IsErdosHajnalLowerBound` to a polynomial capacity bound `n ≤ C * K ^ M`. -/
theorem isErdosHajnalLowerBound_of_poly_bound {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) {C M : ℕ} (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hpoly : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬∃ g : α ↪ Fin n, H = G.comap g) →
      n ≤ C * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ M) :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨c, hc, hbound⟩ := erdos_hajnal_of_poly_bound H hC hM hpoly
  exact ⟨c, hc, Filter.eventually_atTop.mpr ⟨C + 1, hbound⟩⟩

/-- Unconditional proof of the Erdős–Hajnal Conjecture for all pattern graphs `H`
with `Fintype.card α ≤ 3`. -/
theorem erdos_61_of_card_le_three {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (hcard : Fintype.card α ≤ 3) :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) := by
  classical
  exact isErdosHajnalLowerBound_of_poly_bound H (by decide : 1 ≤ 6) (by decide : 1 ≤ 4)
    (poly_bound_of_card_le_three H hcard)

/-- Unconditional proof of the Erdős–Hajnal Conjecture for all threshold graphs `H` on `Fin r`
(graphs constructible by iteratively adding isolated or dominating vertices). -/
theorem erdos_61_of_isThresholdGraph {r : ℕ} (H : SimpleGraph (Fin r))
    (hth : IsThresholdGraph H) :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) := by
  have hC : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by omega)
  have hM : 1 ≤ 3 * r + 1 := by omega
  refine isErdosHajnalLowerBound_of_poly_bound H hC hM (fun n G hfree => ?_)
  have hsub : ¬HasSubsetCopy H G Finset.univ := by
    rintro ⟨g, _, hgeq⟩
    exact hfree ⟨g, hgeq⟩
  simpa using subset_poly_bound_of_isThresholdGraph hth G Finset.univ hsub

/-- Unconditional proof of the Erdős–Hajnal Conjecture for all graphs `H` isomorphic to a
threshold graph on `Fin r`. -/
theorem erdos_61_of_equiv_isThresholdGraph {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (H : SimpleGraph α) (e : Fin r ≃ α)
    (hth : IsThresholdGraph (H.comap e.toEmbedding)) :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) := by
  have hC : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by omega)
  have hM : 1 ≤ 3 * r + 1 := by omega
  exact isErdosHajnalLowerBound_of_poly_bound H hC hM
    (poly_bound_of_equiv_isThresholdGraph H e hth)

/-- Hereditary closure of the Erdős–Hajnal property under induced subgraphs (`H₁ = H₂.comap e`). -/
theorem isErdosHajnalLowerBound_of_comap {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {H₁ : SimpleGraph α} {H₂ : SimpleGraph β}
    (e : α ↪ β) (he : H₁ = H₂.comap e) {f : ℕ → ℝ}
    (hEH : IsErdosHajnalLowerBound H₂ f) :
    IsErdosHajnalLowerBound H₁ f := by
  refine hEH.mono (fun n hn G hfree => hn G ?_)
  rintro ⟨g, rfl⟩
  exact hfree ⟨e.trans g, he⟩

/-- Unconditional proof of the Erdős–Hajnal Conjecture for any induced subgraph of a
threshold graph. -/
theorem erdos_61_of_comap_isThresholdGraph {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (H : SimpleGraph α) {H₀ : SimpleGraph (Fin r)}
    (e : α ↪ Fin r) (he : H = H₀.comap e) (hth : IsThresholdGraph H₀) :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨c, hc, hEH⟩ := erdos_61_of_isThresholdGraph H₀ hth
  exact ⟨c, hc, isErdosHajnalLowerBound_of_comap e he hEH⟩

/-- Unconditional proof of the Erdős–Hajnal Conjecture for the 4-cycle `cycleFour` (`C₄`). -/
theorem erdos_61_cycleFour :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound cycleFour (fun n : ℕ => (n : ℝ) ^ c) := by
  refine isErdosHajnalLowerBound_of_poly_bound cycleFour (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)
    (fun n G hfree => ?_)
  have hsub : ¬HasSubsetCopy cycleFour G Finset.univ := by
    rintro ⟨g, _, hgeq⟩
    exact hfree ⟨g, hgeq⟩
  simpa using subset_poly_bound_cycleFour G Finset.univ hsub

/-- Unconditional proof of the Erdős–Hajnal Conjecture for `2K₂` (`cycleFourᶜ`). -/
theorem erdos_61_compl_cycleFour :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound cycleFourᶜ (fun n : ℕ => (n : ℝ) ^ c) := by
  refine isErdosHajnalLowerBound_of_poly_bound cycleFourᶜ (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)
    (poly_bound_compl (fun n G hfree => ?_))
  have hsub : ¬HasSubsetCopy cycleFour G Finset.univ := by
    rintro ⟨g, _, hgeq⟩
    exact hfree ⟨g, hgeq⟩
  simpa using subset_poly_bound_cycleFour G Finset.univ hsub

/-- Inductive class of pattern graphs on `Fin r` closed under `IsThresholdGraph`, `cycleFour`,
and universal/isolated vertex extensions (`snoc`). -/
inductive HasSubsetPolyBound : ∀ {r : ℕ}, SimpleGraph (Fin r) → Prop
  | of_isThresholdGraph {r : ℕ} {H : SimpleGraph (Fin r)} (hth : IsThresholdGraph H) :
      HasSubsetPolyBound H
  | cycleFour : HasSubsetPolyBound cycleFour
  | snoc {r : ℕ} (H : SimpleGraph (Fin (r + 1))) [DecidableRel H.Adj] (b : Bool)
      (hb : ∀ i : Fin r, decide (H.Adj i.castSucc (Fin.last r)) = b)
      (hprev : HasSubsetPolyBound (H.comap Fin.castSuccEmb)) : HasSubsetPolyBound H

/-- Every pattern graph `H` in `HasSubsetPolyBound` satisfies a uniform subset polynomial
capacity bound `U.card ≤ C * K ^ M`. -/
theorem exists_subset_poly_bound_of_hasSubsetPolyBound {r : ℕ} {H : SimpleGraph (Fin r)}
    (h : HasSubsetPolyBound H) :
    ∃ C M : ℕ, 1 ≤ C ∧ 1 ≤ M ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (U : Finset V), ¬HasSubsetCopy H G U →
        U.card ≤ C * (max (alphaSet G U) (omegaSet G U)) ^ M := by
  induction h with
  | @of_isThresholdGraph r₀ H₀ hth =>
    refine ⟨6 ^ r₀, 3 * r₀ + 1, Nat.one_le_pow r₀ 6 (by omega), by omega,
      fun G U hfree => subset_poly_bound_of_isThresholdGraph hth G U hfree⟩
  | cycleFour =>
    refine ⟨3, 3, by decide, by decide, fun G U hfree => subset_poly_bound_cycleFour G U hfree⟩
  | @snoc r' H' _ b hb _ ih =>
    obtain ⟨C, M, hC, hM, hIH⟩ := ih
    refine ⟨6 * C, M + 3, by omega, by omega,
      fun G U hfree => subset_poly_bound_snoc hC H' b hb G (hIH G) U hfree⟩

/-- Unconditional proof of the Erdős–Hajnal Conjecture for any `H` in `HasSubsetPolyBound`. -/
theorem erdos_61_of_hasSubsetPolyBound {r : ℕ} {H : SimpleGraph (Fin r)}
    (h : HasSubsetPolyBound H) :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨C, M, hC, hM, hpoly⟩ := exists_subset_poly_bound_of_hasSubsetPolyBound h
  refine isErdosHajnalLowerBound_of_poly_bound H hC hM (fun n G hfree => ?_)
  have hsub : ¬HasSubsetCopy H G Finset.univ := by
    rintro ⟨g, _, hgeq⟩
    exact hfree ⟨g, hgeq⟩
  simpa using hpoly G Finset.univ hsub

/-- Unconditional proof of the Erdős–Hajnal Conjecture for the complement `Hᶜ` of any `H`
in `HasSubsetPolyBound`. -/
theorem erdos_61_of_compl_hasSubsetPolyBound {r : ℕ} {H : SimpleGraph (Fin r)}
    (h : HasSubsetPolyBound H) :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound Hᶜ (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨C, M, hC, hM, hpoly⟩ := exists_subset_poly_bound_of_hasSubsetPolyBound h
  refine isErdosHajnalLowerBound_of_poly_bound Hᶜ hC hM (poly_bound_compl (fun n G hfree => ?_))
  have hsub : ¬HasSubsetCopy H G Finset.univ := by
    rintro ⟨g, _, hgeq⟩
    exact hfree ⟨g, hgeq⟩
  simpa using hpoly G Finset.univ hsub

/--
The Erdős–Hajnal Conjecture states that there is a constant $c(H) > 0$ for each
$H$ such that we can take $f(n) = n^{c(H)}$ in the above formulation.
-/
theorem erdos_61 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) := by
  intro α _ _ H
  by_cases hcard : Fintype.card α ≤ 3
  · exact erdos_61_of_card_le_three H hcard
  · by_cases hth : ∃ (r : ℕ) (H₀ : SimpleGraph (Fin r)) (e : α ↪ Fin r),
        H = H₀.comap e ∧ IsThresholdGraph H₀
    · obtain ⟨r, H₀, e, he, hth₀⟩ := hth
      exact erdos_61_of_comap_isThresholdGraph H e he hth₀
    · by_cases hc4 : ∃ e : α ↪ Fin 4, H = cycleFour.comap e
      · obtain ⟨e, he⟩ := hc4
        obtain ⟨c, hc, hEH⟩ := erdos_61_cycleFour
        exact ⟨c, hc, isErdosHajnalLowerBound_of_comap e he hEH⟩
      · by_cases h2k2 : ∃ e : α ↪ Fin 4, H = cycleFourᶜ.comap e
        · obtain ⟨e, he⟩ := h2k2
          obtain ⟨c, hc, hEH⟩ := erdos_61_compl_cycleFour
          exact ⟨c, hc, isErdosHajnalLowerBound_of_comap e he hEH⟩
        · by_cases hsp : ∃ (r : ℕ) (H₀ : SimpleGraph (Fin r)) (e : α ↪ Fin r),
              (H = H₀.comap e ∨ H = H₀ᶜ.comap e) ∧ HasSubsetPolyBound H₀
          · obtain ⟨r, H₀, e, he | he, hsp₀⟩ := hsp
            · obtain ⟨c, hc, hEH⟩ := erdos_61_of_hasSubsetPolyBound hsp₀
              exact ⟨c, hc, isErdosHajnalLowerBound_of_comap e he hEH⟩
            · obtain ⟨c, hc, hEH⟩ := erdos_61_of_compl_hasSubsetPolyBound hsp₀
              exact ⟨c, hc, isErdosHajnalLowerBound_of_comap e he hEH⟩
          · sorry

end Erdos61

theorem Erdos61.erdos_61.disproof : ¬ (type_of% @Erdos61.erdos_61) := sorry
