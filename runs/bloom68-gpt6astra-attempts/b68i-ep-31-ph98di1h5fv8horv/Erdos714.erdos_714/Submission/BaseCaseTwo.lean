import Submission.AffineIncidence

/-!
# The exponent-three-halves lower bound for `K₂,₂`

Pad affine-incidence graphs by isolated vertices, and select prime field sizes
with Bertrand's postulate. This gives the explicit constant `1/32` for every
natural number `n ≥ 8`.
-/

namespace Erdos714BaseCase

open SimpleGraph Filter

/-- Adding isolated vertices preserves the rectangle-exclusion property. -/
theorem HasNoRectangle.map {V W : Type*} {G : SimpleGraph V}
    (h : HasNoRectangle G) (f : V ↪ W) : HasNoRectangle (G.map f) := by
  intro a b c d hac had hbc hbd
  obtain ⟨a', c', hac', rfl, rfl⟩ := (SimpleGraph.map_adj f G a c).mp hac
  obtain ⟨b', d', hbd', rfl, rfl⟩ := (SimpleGraph.map_adj f G b d).mp hbd
  have had' : G.Adj a' d' := SimpleGraph.map_adj_apply.mp had
  have hbc' : G.Adj b' c' := SimpleGraph.map_adj_apply.mp hbc
  exact (h hac' had' hbc' hbd').imp (congrArg f) (congrArg f)

/-- Padding gives an extremal lower bound at every larger vertex count. -/
theorem HasNoRectangle.card_edges_le_extremalNumber
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : HasNoRectangle G) {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  classical
  obtain ⟨f⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have hb := SimpleGraph.card_edgeFinset_le_extremalNumber (h.map f).free
  simpa only [Fintype.card_fin, SimpleGraph.card_edgeFinset_map] using hb

/-- The prime-field construction, padded to any `n ≥ 2q²`. -/
theorem prime_cubic_le_extremalNumber (q n : ℕ) (hq : q.Prime) (hqn : 2 * q ^ 2 ≤ n) :
    q ^ 3 ≤ extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  have hcard : Fintype.card (AffineIncidence.Vertex (ZMod q)) ≤ n := by
    simpa only [AffineIncidence.card_vertex, ZMod.card] using hqn
  have hb := (AffineIncidence.noRectangle (ZMod q)).card_edges_le_extremalNumber hcard
  simpa only [AffineIncidence.card_edges, ZMod.card] using hb

/-- Bertrand's postulate supplies a field size whose graph fits, without losing
more than a constant factor in the square of the field size. -/
theorem exists_prime_size (n : ℕ) (hn : 8 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ 2 * q ^ 2 ≤ n ∧ n < 8 * q ^ 2 := by
  let m := Nat.sqrt (n / 8)
  have hmpos : 0 < m := Nat.sqrt_pos.mpr (Nat.div_pos hn (by norm_num))
  obtain ⟨q, hq, hmq, hqm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨q, hq, ?_, ?_⟩
  · have hsq : m ^ 2 ≤ n / 8 := Nat.sqrt_le' (n / 8)
    have hdiv : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
    have hsq' : q ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hqm 2
    nlinarith
  · have hdiv : n / 8 < q ^ 2 := Nat.sqrt_lt'.mp hmq
    have hlt : n < q ^ 2 * 8 := (Nat.div_lt_iff_lt_mul (by norm_num)).mp hdiv
    simpa [Nat.mul_comm] using hlt

/-- A real-variable estimate with a deliberately simple rational constant. -/
theorem rpow_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 8 * y ^ 2) :
    (1 / 32 : ℝ) * x ^ ((2 : ℝ) - 1 / (2 : ℝ)) ≤ y ^ 3 := by
  have hsqrt : Real.sqrt x ≤ 4 * y := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg y]
  have hpow : x ^ ((2 : ℝ) - 1 / (2 : ℝ)) = x * Real.sqrt x := by
    rw [show (2 : ℝ) - 1 / (2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_one_add' hx (by norm_num), ← Real.sqrt_eq_rpow]
  rw [hpow]
  have hm : x * Real.sqrt x ≤ (8 * y ^ 2) * (4 * y) :=
    mul_le_mul hxy hsqrt (Real.sqrt_nonneg x) (by positivity)
  nlinarith

/-- An explicit lower bound for all `n ≥ 8`, not merely for a subsequence. -/
theorem lower_bound_two (n : ℕ) (hn : 8 ≤ n) :
    (1 / 32 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) := by
  obtain ⟨q, hq, hfit, hsize⟩ := exists_prime_size n hn
  have hreal : (n : ℝ) ≤ 8 * (q : ℝ) ^ 2 := by exact_mod_cast hsize.le
  calc
    (1 / 32 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ)) ≤ (q : ℝ) ^ 3 :=
      rpow_bound (by positivity) (by positivity) hreal
    _ ≤ (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) := by
      exact_mod_cast prime_cubic_le_extremalNumber q n hq hfit

/-- The `r = 2` base case, with the explicit positive constant `c = 1/32`. -/
theorem base_case_two :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ)) ≤
        (SimpleGraph.extremalNumber n
          (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) := by
  refine ⟨1 / 32, by norm_num, ?_⟩
  exact Filter.eventually_atTop.mpr ⟨8, fun n hn => lower_bound_two n hn⟩

end Erdos714BaseCase
