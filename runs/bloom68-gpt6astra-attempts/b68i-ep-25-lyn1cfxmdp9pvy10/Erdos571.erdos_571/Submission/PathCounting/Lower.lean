import Submission.PathCounting.Basic

/-!
# Lower bounds for injective sequence paths

Extend a path by a neighbor outside its already used vertices. A length-`l` path
uses `l + 1` vertices, so this excludes at most `l + 1` neighbors. Iterating this
estimate proves `card V * (δ - L)^L` as a lower bound for length-`L` paths.
Natural subtraction makes the statement valid without a positivity assumption.
-/

namespace Erdos571Proof

open scoped BigOperators

variable {V : Type*}

namespace Path

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- There are at least `degree(terminal) - (l+1)` fresh neighbors with which to
extend a path. No restriction on the size of the path is required. -/
theorem card_fresh_neighbors_ge {l : ℕ} (p : Path G l) :
    G.degree p.terminal - (l + 1) ≤
      Nat.card {v : V // G.Adj p.terminal v ∧ v ∉ Set.range p} := by
  classical
  let used : Finset V := Finset.univ.image p
  have hused : used.card = l + 1 := by
    dsimp [used, SimpleGraph.mem_neighborFinset]
    rw [Finset.card_image_of_injective _ p.injective]
    simp
  have hcard : Nat.card {v : V // G.Adj p.terminal v ∧ v ∉ Set.range p} =
      (G.neighborFinset p.terminal \ used).card := by
    apply Nat.subtype_card
    intro v
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, used,
      Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  rw [hcard, ← hused, ← G.card_neighborFinset_eq_degree]
  exact Finset.le_card_sdiff used (G.neighborFinset p.terminal)

/-- The one-step lower counting inequality for injective paths. -/
theorem card_succ_ge (δ : ℕ) (hδ : ∀ v, δ ≤ G.degree v) (l : ℕ) :
    Nat.card (Path G l) * (δ - (l + 1)) ≤ Nat.card (Path G (l + 1)) := by
  let f : (Σ p : Path G l, {v : V // G.Adj p.terminal v ∧ v ∉ Set.range p}) →
      Path G (l + 1) := fun x => x.1.snoc x.2.1 x.2.2.1 x.2.2.2
  have hf : Function.Injective f := by
    rintro ⟨p, v, hv⟩ ⟨q, w, hw⟩ hpq
    have heq : p = q := by
      have hh := congrArg (fun r : Path G (l + 1) => r.init) hpq
      simpa [f] using hh
    have hvertex : v = w := by
      have hh := congrArg (fun r : Path G (l + 1) => r.terminal) hpq
      simpa [f] using hh
    subst q
    subst w
    rfl
  calc
    Nat.card (Path G l) * (δ - (l + 1)) = ∑ _p : Path G l, (δ - (l + 1)) := by simp
    _ ≤ ∑ p : Path G l, Nat.card {v : V // G.Adj p.terminal v ∧ v ∉ Set.range p} := by
      apply Finset.sum_le_sum
      intro p _
      exact (Nat.sub_le_sub_right (hδ p.terminal) _).trans (card_fresh_neighbors_ge p)
    _ = Nat.card (Σ p : Path G l,
        {v : V // G.Adj p.terminal v ∧ v ∉ Set.range p}) := Nat.card_sigma.symm
    _ ≤ Nat.card (Path G (l + 1)) := Nat.card_le_card_of_injective f hf

/-- Minimum degree `δ` gives at least `card V * (δ-L)^L` oriented simple paths.
This includes `L = 0`, empty graphs, and `δ < L` (natural subtraction).
In particular it applies under the frequently used hypothesis `2 * L ≤ δ`. -/
theorem card_ge (δ : ℕ) (hδ : ∀ v, δ ≤ G.degree v) (L : ℕ) :
    Fintype.card V * (δ - L) ^ L ≤ Nat.card (Path G L) := by
  have main : ∀ n, n ≤ L → Fintype.card V * (δ - L) ^ n ≤ Nat.card (Path G n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [pow_zero, Nat.mul_one, Nat.card_congr (zeroEquiv G), Nat.card_eq_fintype_card]
    | succ n ih =>
      intro hn
      calc
        Fintype.card V * (δ - L) ^ (n + 1) =
            (Fintype.card V * (δ - L) ^ n) * (δ - L) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ Nat.card (Path G n) * (δ - (n + 1)) :=
          Nat.mul_le_mul (ih (by omega)) (by omega)
        _ ≤ Nat.card (Path G (n + 1)) := card_succ_ge δ hδ n
  exact main L le_rfl

/-- The equivalent statement with `Fintype.card` for the total path family. -/
theorem fintype_card_ge (δ : ℕ) (hδ : ∀ v, δ ≤ G.degree v) (L : ℕ) :
    Fintype.card V * (δ - L) ^ L ≤ Fintype.card (Path G L) := by
  simpa using card_ge δ hδ L

/-- Version phrased using the minimum degree. -/
theorem card_ge_of_le_minDegree (δ : ℕ) (hδ : δ ≤ G.minDegree) (L : ℕ) :
    Fintype.card V * (δ - L) ^ L ≤ Nat.card (Path G L) :=
  card_ge δ (fun v => hδ.trans (G.minDegree_le_degree v)) L

/-- A division-free constant-fraction lower bound when `δ ≥ 2L`. -/
theorem card_mul_two_pow_ge (δ : ℕ) (hδ : ∀ v, δ ≤ G.degree v) (L : ℕ)
    (hlarge : 2 * L ≤ δ) :
    Fintype.card V * δ ^ L ≤ 2 ^ L * Nat.card (Path G L) := by
  have hbase : δ ≤ 2 * (δ - L) := by omega
  calc
    Fintype.card V * δ ^ L ≤ Fintype.card V * (2 * (δ - L)) ^ L :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase L)
    _ = 2 ^ L * (Fintype.card V * (δ - L) ^ L) := by rw [mul_pow]; ac_rfl
    _ ≤ 2 ^ L * Nat.card (Path G L) := Nat.mul_le_mul_left _ (card_ge δ hδ L)

end Path

end Erdos571Proof
