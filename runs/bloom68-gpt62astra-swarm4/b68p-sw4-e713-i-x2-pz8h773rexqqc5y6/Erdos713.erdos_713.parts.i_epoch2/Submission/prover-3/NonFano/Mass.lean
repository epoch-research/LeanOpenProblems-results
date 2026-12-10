import Submission.NonFano.ThickUI

/-! # Unscaled codegree mass of graphs without a thick wiring

All pairs are ordered, and `richMass` excludes the diagonal. Its cutoff is inclusive:
`richMass G (B+1)` is precisely the mass of codegrees strictly greater than `B`.
-/

namespace NonFano
open Finset SimpleGraph ThickUI
universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No copy of the prescribed wiring on *any* candidate set. -/
def NoWire (t T₀ : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ X : Finset V, ¬ Nonempty (Wiring G X T₀ t)

theorem NoWire.forbid {t T₀ L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : NoWire t T₀ G) (hL : T₀ ≤ L) (X : Finset V) : ¬ Nonempty (Wiring G X L t) := by
  rintro ⟨w⟩
  exact h X ⟨{ w with rich := fun r b => hL.trans (w.rich r b) }⟩

/-- Total unscaled codegree on ordered, off-diagonal pairs with codegree at least `L`. -/
def richMass (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) : ℕ :=
  ∑ p ∈ richPairs G univ L, codeg G p.1 p.2

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Rewrite the inclusive mass at `B+1` as the strict, unscaled off-diagonal tail. -/
theorem richMass_succ_eq_sum_strict (B : ℕ) :
    richMass G (B+1) = ∑ p : V × V with p.1 ≠ p.2 ∧ B < codeg G p.1 p.2, codeg G p.1 p.2 := by
  simp only [richMass, richPairs, univ_product_univ, Nat.succ_le_iff]

/-- Sum codegrees over any set of ordered pairs by counting their middle vertices. -/
theorem sum_codeg_eq (P : Finset (V × V)) :
    (∑ p ∈ P, codeg G p.1 p.2) = ∑ y, (P.filter fun p => G.Adj y p.1 ∧ G.Adj y p.2).card := by
  have h (p : V × V) : G.neighborFinset p.1 ∩ G.neighborFinset p.2 =
      univ.filter (fun y => G.Adj y p.1 ∧ G.Adj y p.2) := by
    ext y; simp [G.adj_comm y]
  simp only [codeg, h]
  exact Aux.transpose_count P univ (fun p y => G.Adj y p.1 ∧ G.Adj y p.2)

/-- The neighborhood mass identity; the richness test still uses codegrees in `G`. -/
theorem richMass_eq_sum_neighborhoods (L : ℕ) :
    richMass G L = ∑ y, (richPairs G (G.neighborFinset y) L).card := by
  rw [richMass, sum_codeg_eq]
  apply sum_congr rfl; intro y _; congr 1; ext p; simp [richPairs]; tauto

/-- Sum of squared degrees counts all ordered length-two walks, including the diagonal. -/
theorem sum_sq_degrees_eq_codeg :
    (∑ y, G.degree y ^ 2) = ∑ p : V × V, codeg G p.1 p.2 := by
  rw [sum_codeg_eq]
  apply sum_congr rfl; intro y _
  have h : univ.filter (fun p : V × V => G.Adj y p.1 ∧ G.Adj y p.2) =
      G.neighborFinset y ×ˢ G.neighborFinset y := by ext p; simp
  simp [h, sq]

/-- Pairs below cutoff contribute at most `L*n²`, and the diagonal at most `n²`. -/
theorem sum_sq_degrees_le (L : ℕ) :
    (∑ y, G.degree y ^ 2) ≤ (L+1) * Fintype.card V ^ 2 + richMass G L := by
  classical
  let n := Fintype.card V
  let R := fun p : V × V => p.1 ≠ p.2 ∧ L ≤ codeg G p.1 p.2
  have ht (p : V × V) (_ : p ∈ univ) : codeg G p.1 p.2 ≤
      L + (if p.1 = p.2 then n else 0) + (if R p then codeg G p.1 p.2 else 0) := by
    rcases p with ⟨x,y⟩; by_cases hxy : x = y
    · subst y; simp [codeg, R]; have := G.degree_lt_card_verts x; dsimp [n]; omega
    · by_cases h : L ≤ codeg G x y <;> simp [R, hxy, h]; omega
  have hdiag : (∑ p : V × V, if p.1 = p.2 then n else 0) = n*n := by
    simp [Fintype.sum_prod_type, n]
  have hr : richMass G L = ∑ p : V × V, if R p then codeg G p.1 p.2 else 0 := by
    simp only [richMass, richPairs, univ_product_univ, sum_filter, R]
  rw [sum_sq_degrees_eq_codeg, hr]
  have hh := sum_le_sum ht
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, smul_eq_mul, hdiag] at hh
  dsimp [n] at hh
  exact hh.trans_eq (by ring)

/-- Uniform quantitative tightness: increasing the cutoff makes the coefficient of
`n*Δ²` as small as desired. No lower bound on the order of the host is necessary. -/
theorem exists_mass_bound (t T₀ a : ℕ) (ha : 0 < a) :
    ∃ B : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], NoWire t T₀ G → ∀ L ≥ B,
      a * richMass G L ≤ Fintype.card V * G.maxDegree ^ 2 := by
  obtain ⟨T,hT⟩ := exists_wiring_nat.{u} t a a ha
  refine ⟨max T T₀, ?_⟩
  intro V _ _ G _ hG L hL
  have hloc (y : V) (_ : y ∈ univ) :
      a * (richPairs G (G.neighborFinset y) L).card ≤ G.maxDegree ^ 2 := by
    let X := G.neighborFinset y
    have hd : X.card ≤ G.maxDegree := by simpa [X] using G.degree_le_maxDegree y
    have hp : (richPairs G X L).card ≤ X.card * X.card :=
      (card_filter_le ..).trans (card_product ..).le
    change a * (richPairs G X L).card ≤ _
    by_cases hs : 0 < X.card
    · by_cases hm : G.maxDegree ≤ a * X.card
      · by_contra! h
        apply hG.forbid ((le_max_right ..).trans hL) X
        exact hT G X L ((le_max_left ..).trans hL) hs hm <|
          (Nat.mul_le_mul hd hd).trans (by simpa [sq] using h.le)
      · have h₂ : a * X.card ≤ G.maxDegree := by omega
        calc
          _ ≤ a * (X.card * X.card) := Nat.mul_le_mul_left a hp
          _ = (a * X.card) * X.card := (Nat.mul_assoc ..).symm
          _ ≤ G.maxDegree ^ 2 := by rw [sq]; exact Nat.mul_le_mul h₂ hd
    · have h₁ : X.card = 0 := by omega
      simp [h₁] at hp; simp [hp]
  rw [richMass_eq_sum_neighborhoods, mul_sum]
  simpa only [sum_const, card_univ, smul_eq_mul] using sum_le_sum hloc

/-- In the usual normalization, the tail above the *strict* cutoff `B` is at most
`ε*n²` for every graph of maximum degree at most `K*sqrt n`. -/
theorem codegree_uniform_integrability (t T₀ : ℕ) (K ε : ℝ) (hε : 0 < ε) :
    ∃ B N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → NoWire t T₀ G →
      (G.maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card V) →
      (richMass G (B+1) : ℝ) ≤ ε * (Fintype.card V : ℝ)^2 := by
  let a := ⌈K^2/ε⌉₊ + 1
  have ha : 0 < a := Nat.succ_pos _
  have hscale : K^2 ≤ (a : ℝ) * ε := (div_le_iff₀ hε).mp <|
    (Nat.le_ceil _).trans (by simp [a])
  obtain ⟨B,hB⟩ := exists_mass_bound.{u} t T₀ a ha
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

/-- A useful scale-free consequence, combining the tail bound with Cauchy-Schwarz.
It remains useful when `Δ/sqrt n` is not a priori bounded by a fixed constant. -/
theorem exists_edge_sq_bound (t T₀ a : ℕ) (ha : 0 < a) :
    ∃ B : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], NoWire t T₀ G →
      a * (2 * G.edgeFinset.card)^2 ≤
        a * (B+1) * Fintype.card V ^ 3 + Fintype.card V ^ 2 * G.maxDegree ^ 2 := by
  obtain ⟨B,hB⟩ := exists_mass_bound.{u} t T₀ a ha
  refine ⟨B,?_⟩; intro V _ _ G _ hG
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v : V => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges, card_univ] at hcs
  calc
    _ ≤ a * (Fintype.card V * ∑ v, G.degree v ^ 2) := Nat.mul_le_mul_left _ hcs
    _ ≤ a * (Fintype.card V * ((B+1)*Fintype.card V ^ 2 + richMass G B)) := by
      gcongr; exact sum_sq_degrees_le G B
    _ = a * (B+1)*Fintype.card V ^ 3 + Fintype.card V * (a * richMass G B) := by ring
    _ ≤ a * (B+1)*Fintype.card V ^ 3 + Fintype.card V * (Fintype.card V * G.maxDegree ^ 2) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hB G hG B le_rfl)) _
    _ = _ := by ring

end NonFano
