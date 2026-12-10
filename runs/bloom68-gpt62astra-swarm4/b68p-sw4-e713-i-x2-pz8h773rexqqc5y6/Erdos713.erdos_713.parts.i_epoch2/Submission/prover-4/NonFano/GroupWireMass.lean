import Submission.NonFano.GroupWirePacking

/-! # Strict codegree tails in the absence of a uniform group wiring

`richMass` and the neighborhood double count are exactly those of `Mass`.
Only the obstruction to dense rich pairs changes. The local-to-global step
below also works for any other obstruction giving the same sparsity estimate.
-/

namespace NonFano
open Finset ThickUI
universe u

/-- Small neighborhoods are harmless by the trivial pair count. In large
neighborhoods it suffices to rule out density `1/a` of rich pairs. -/
theorem richMass_bound_of_sparse_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L a : ℕ)
    (hsparse : ∀ X : Finset V, 0 < X.card → G.maxDegree ≤ a * X.card →
      a * (richPairs G X L).card ≤ X.card * X.card) :
    a * richMass G L ≤ Fintype.card V * G.maxDegree ^ 2 := by
  have hloc (y : V) (_ : y ∈ univ) : a * (richPairs G (G.neighborFinset y) L).card ≤ G.maxDegree ^ 2 := by
    let X := G.neighborFinset y
    have hd : X.card ≤ G.maxDegree := by simpa [X] using G.degree_le_maxDegree y
    change a * (richPairs G X L).card ≤ _
    rw [sq]
    by_cases h : a * X.card ≤ G.maxDegree
    · have hp : (richPairs G X L).card ≤ X.card * X.card := (card_filter_le ..).trans (card_product ..).le
      calc
        _ ≤ a * (X.card * X.card) := Nat.mul_le_mul_left a hp
        _ = (a * X.card) * X.card := (Nat.mul_assoc ..).symm
        _ ≤ _ := Nat.mul_le_mul h hd
    · have hs : 0 < X.card := by
        by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at h
      exact (hsparse X hs (lt_of_not_ge h).le).trans (Nat.mul_le_mul hd hd)
  rw [richMass_eq_sum_neighborhoods, mul_sum]
  simpa only [sum_const, card_univ, smul_eq_mul] using sum_le_sum hloc

/-- Arbitrarily small coefficients of `n*Δ²`, uniformly over all cutoffs `L ≥ B`
and all hosts (no cap and no lower bound on `n`). -/
theorem exists_mass_bound_groupwire (r b T₀ a : ℕ) (ha : 0 < a) :
    ∃ B : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], NoGroupWire r b T₀ G → ∀ L ≥ B,
      a * richMass G L ≤ Fintype.card V * G.maxDegree ^ 2 := by
  obtain ⟨T,hT⟩ := exists_groupwire_nat.{u} r b a a ha
  refine ⟨max T T₀, ?_⟩
  intro V _ _ G _ hG L hL
  apply richMass_bound_of_sparse_pairs G L a
  intro X hs hdeg
  exact (lt_of_not_ge fun hdense => hG.forbid ((le_max_right ..).trans hL) X
    (hT G X L ((le_max_left ..).trans hL) hs hdeg hdense)).le

/-- For capped hosts the unscaled off-diagonal tail *strictly* above `B` is at
most `ε*n²`. The order threshold in this legacy-compatible signature can be zero. -/
theorem codegree_uniform_integrability_groupwire (r b T₀ : ℕ) (K ε : ℝ) (hε : 0 < ε) :
    ∃ B N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → NoGroupWire r b T₀ G →
      (G.maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card V) →
      (richMass G (B+1) : ℝ) ≤ ε * (Fintype.card V : ℝ)^2 := by
  let a := ⌈K^2/ε⌉₊ + 1
  have ha : 0 < a := Nat.succ_pos _
  have hscale : K^2 ≤ (a : ℝ) * ε := (div_le_iff₀ hε).mp <|
    (Nat.le_ceil _).trans (by simp [a])
  obtain ⟨B,hB⟩ := exists_mass_bound_groupwire.{u} r b T₀ a ha
  refine ⟨B,0,?_⟩; intro V _ _ G _ _ hG hD
  have hs := hB G hG (B+1) (by omega)
  have hs' : (a : ℝ) * richMass G (B+1) ≤ Fintype.card V * (G.maxDegree : ℝ)^2 := by
    exact_mod_cast hs
  have hd := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) G.maxDegree) hD 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hd
  apply (mul_le_mul_iff_right₀ (show 0 < (a : ℝ) by exact_mod_cast ha)).mp
  calc
    _ ≤ _ := hs'
    _ ≤ (Fintype.card V : ℝ) * (K^2 * Fintype.card V) := by gcongr
    _ ≤ (Fintype.card V : ℝ) * ((a * ε) * Fintype.card V) := by gcongr
    _ = _ := by ring

/-- Cauchy–Schwarz form used for the unrestricted edge bound. -/
theorem exists_edge_sq_bound_groupwire (r b T₀ a : ℕ) (ha : 0 < a) :
    ∃ B : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], NoGroupWire r b T₀ G →
      a * (2 * G.edgeFinset.card)^2 ≤
        a * (B+1) * Fintype.card V ^ 3 + Fintype.card V ^ 2 * G.maxDegree ^ 2 := by
  obtain ⟨B,hB⟩ := exists_mass_bound_groupwire.{u} r b T₀ a ha
  refine ⟨B,?_⟩; intro V _ _ G _ hG
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v : V => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges, card_univ] at hcs
  calc
    _ ≤ a * (Fintype.card V * ∑ v, G.degree v ^ 2) := Nat.mul_le_mul_left _ hcs
    _ ≤ a * (Fintype.card V * ((B+1)*Fintype.card V ^ 2 + richMass G B)) := by
      gcongr; exact sum_sq_degrees_le G B
    _ = a * (B+1)*Fintype.card V ^ 3 + Fintype.card V * (a * richMass G B) := by ring
    _ ≤ a * (B+1)*Fintype.card V ^ 3 + Fintype.card V * (Fintype.card V * G.maxDegree ^ 2) := by
      gcongr _ + (_ * ?_); exact hB G hG B le_rfl
    _ = _ := by ring

end NonFano
