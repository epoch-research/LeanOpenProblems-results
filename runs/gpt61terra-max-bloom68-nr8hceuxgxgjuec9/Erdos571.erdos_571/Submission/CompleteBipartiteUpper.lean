import Submission.RootedEmbedding

/-!
# Kővári–Sós–Turán upper bound

We count ordered `k`-tuples of neighbors in an arbitrary finite graph.
An injective tuple has at most `p-1` common neighbors in a `K_{k,p}`-free
host; the exceptional tuples are contained in the union of pairwise
coordinate diagonals.  Each diagonal has at most `n^(k-1)` elements.
Together with the power-mean inequality this bounds the edge count by a
constant times `n^(2-1/k)`.  Containment is non-induced.
-/

open Finset Filter Asymptotics
open scoped BigOperators

namespace E571CompleteBipartiteUpper

/-- The ordinary (not induced) complete bipartite graph, with its two sides
labelled separately. -/
abbrev K (k p : ℕ) : SimpleGraph (Fin k ⊕ Fin p) :=
  completeBipartiteGraph (Fin k) (Fin p)

section TupleCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered tuples whose `i`th and `j`th entries agree. -/
noncomputable def diagonal {k : ℕ} (i j : Fin k) : Finset (Fin k → V) :=
  univ.filter fun r => r i = r j

/-- A coordinate diagonal has at most `n^(k-1)` elements.  Restriction away
from the second coordinate is injective, because the first determines it. -/
theorem card_diagonal_le {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    (diagonal (V := V) i j).card ≤ (Fintype.card V)^(k-1) := by
  classical
  let restrict : ↥(diagonal (V := V) i j) → ({x : Fin k // x ≠ j} → V) :=
    fun r x => r.1 x.1
  have hinj : Function.Injective restrict := by
    intro r s hrs
    apply Subtype.ext
    funext x
    by_cases hx : x = j
    · subst x
      have hr : r.1 i = r.1 j := (Finset.mem_filter.mp r.2).2
      have hs : s.1 i = s.1 j := (Finset.mem_filter.mp s.2).2
      calc
        r.1 j = r.1 i := hr.symm
        _ = s.1 i := congrFun hrs ⟨i, hij⟩
        _ = s.1 j := hs
    · exact congrFun hrs ⟨x, hx⟩
  have hc := Fintype.card_le_of_injective restrict hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fin] using hc

/-- Ordered tuples with a repeated entry. -/
noncomputable def repeated (k : ℕ) : Finset (Fin k → V) :=
  univ.filter fun r => ¬ Function.Injective r

/-- The union bound for the diagonals.  It also covers `k=0` and `n=0`. -/
theorem card_repeated_le (k : ℕ) :
    (repeated (V := V) k).card ≤ k^2 * (Fintype.card V)^(k-1) := by
  classical
  let D : Fin k × Fin k → Finset (Fin k → V) :=
    fun ij => if ij.1 ≠ ij.2 then diagonal ij.1 ij.2 else ∅
  have hsub : repeated (V := V) k ⊆ (univ : Finset (Fin k × Fin k)).biUnion D := by
    intro r hr
    have hr' : ¬ Function.Injective r := (Finset.mem_filter.mp hr).2
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hr'
    refine Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, ?_⟩
    change r ∈ (if i ≠ j then diagonal i j else ∅)
    rw [if_pos hne]
    simpa only [diagonal, Finset.mem_filter, Finset.mem_univ, true_and] using heq
  calc
    _ ≤ ((univ : Finset (Fin k × Fin k)).biUnion D).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin k × Fin k)).card * (Fintype.card V)^(k-1) := by
      apply Finset.card_biUnion_le_card_mul
      intro ij _
      change (if ij.1 ≠ ij.2 then diagonal ij.1 ij.2 else ∅).card ≤ _
      by_cases h : ij.1 ≠ ij.2
      · rw [if_pos h]
        exact card_diagonal_le ij.1 ij.2 h
      · rw [if_neg h]
        exact Nat.zero_le _
    _ = _ := by simp [Fintype.card_prod, pow_two]

end TupleCounting

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- For an injective tuple the common-neighborhood estimate is valid in any
`K_{k,p+1}`-free graph, including empty sides. -/
theorem common_neighbors_le (k p : ℕ) (hfree : (K k (p+1)).Free G)
    (r : Fin k → V) (hr : Function.Injective r) :
    (E571Branching.commonNeighbors G r).card ≤ p :=
  E571Rooted.commonNeighbors_le_of_completeBipartite_free G k p hfree r hr

omit [DecidableEq V] in
/-- Count ordered neighbor tuples by first fixing the tuple and then fixing
its common neighbor. -/
theorem sum_commonNeighbors_eq_sum_degree_pow (k : ℕ) :
    (∑ r : Fin k → V, (E571Branching.commonNeighbors G r).card) =
      ∑ v : V, (G.degree v)^k := by
  classical
  calc
    _ = ∑ r : Fin k → V, ∑ v : V,
        if ∀ i, G.Adj (r i) v then (1 : ℕ) else 0 := by
      simp only [E571Branching.commonNeighbors, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> rfl
    _ = ∑ v : V, ∑ r : Fin k → V,
        if ∀ i, G.Adj (r i) v then (1 : ℕ) else 0 := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      have heq : (univ : Finset (Fin k → V)).filter (fun r => ∀ i, G.Adj (r i) v) =
          Fintype.piFinset (fun _ : Fin k => G.neighborFinset v) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          G.mem_neighborFinset, G.adj_comm]
      rw [← Finset.card_filter, heq, Fintype.card_piFinset_const,
        G.card_neighborFinset_eq_degree]


/-- Enlarging the second side preserves a non-induced complete bipartite
copy, even when one of the sides is empty. -/
theorem contained_right (k p q : ℕ) (hpq : p ≤ q) : (K k p).IsContained (K k q) := by
  let f : Fin k ⊕ Fin p → Fin k ⊕ Fin q := Sum.map id (Fin.castLE hpq)
  have hf : Function.Injective f := by
    change Function.Injective (Sum.map (id : Fin k → Fin k) (Fin.castLE hpq))
    exact Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective hpq⟩
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro u v huv
  cases u <;> cases v <;> simp_all [K, f]

/-- Increasing the second part by one only adds possible vertices and edges. -/
theorem contained_succ_right (k p : ℕ) : (K k p).IsContained (K k (p+1)) :=
  contained_right k p (p+1) (by omega)

/-- A single common-neighborhood count: each repeated tuple costs at most
`n` and every other tuple costs at most `p`. -/
theorem sum_degree_pow_le_succ (k p : ℕ) (hk : 1 ≤ k)
    (hfree : (K k (p+1)).Free G) :
    (∑ v : V, (G.degree v)^k) ≤ (p + k^2) * (Fintype.card V)^k := by
  classical
  let n := Fintype.card V
  have hpoint (r : Fin k → V) : (E571Branching.commonNeighbors G r).card ≤
      p + (if ¬ Function.Injective r then n else 0) := by
    by_cases hr : Function.Injective r
    · simp only [hr, not_true_eq_false, if_false, add_zero]
      exact common_neighbors_le G k p hfree r hr
    · rw [if_pos hr]
      exact (Finset.card_le_univ _).trans (by dsimp [n]; omega)
  have hsum :
      (∑ r : Fin k → V, (p + (if ¬ Function.Injective r then n else 0))) =
        p * n^k + n * (repeated (V := V) k).card := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi_const, nsmul_eq_mul]
    rw [show (∑ r : Fin k → V, (if ¬ Function.Injective r then n else 0)) =
        ∑ _r ∈ repeated (V := V) k, n by
      simp only [repeated, Finset.sum_filter]]
    simp only [Finset.sum_const, nsmul_eq_mul]
    dsimp [n]
    ring
  have hdiag : n * (repeated (V := V) k).card ≤ k^2 * n^k := by
    calc
      _ ≤ n * (k^2 * n^(k-1)) := Nat.mul_le_mul_left n (card_repeated_le k)
      _ = k^2 * (n^(k-1) * n) := by ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [← sum_commonNeighbors_eq_sum_degree_pow G k]
  calc
    _ ≤ ∑ r : Fin k → V, (p + (if ¬ Function.Injective r then n else 0)) :=
      Finset.sum_le_sum (fun r _ => hpoint r)
    _ = p * n^k + n * (repeated (V := V) k).card := hsum
    _ ≤ (p+k^2) * n^k := by
      calc
        _ ≤ p*n^k + k^2*n^k := Nat.add_le_add_left hdiag _
        _ = _ := by ring

/-- Jensen's inequality and the ordered-tuple count give an all-orders
polynomial Kővári–Sós–Turán inequality. -/
theorem edges_pow_le_succ (k p : ℕ) (hk : 1 ≤ k)
    (hfree : (K k (p+1)).Free G) :
    (2 * G.edgeFinset.card)^k ≤
      (p+k^2) * (Fintype.card V)^(2*k-1) := by
  classical
  have hjensen : (∑ v : V, G.degree v)^k ≤
      (Fintype.card V)^(k-1) * ∑ v : V, (G.degree v)^k := by
    have h := pow_sum_le_card_mul_sum_pow (s := (univ : Finset V))
      (f := fun v : V => G.degree v) (by intros; omega) (k-1)
    simpa [Nat.sub_add_cancel hk] using h
  rw [G.sum_degrees_eq_twice_card_edges] at hjensen
  calc
    _ ≤ (Fintype.card V)^(k-1) * ∑ v : V, (G.degree v)^k := hjensen
    _ ≤ (Fintype.card V)^(k-1) * ((p+k^2) * (Fintype.card V)^k) :=
      Nat.mul_le_mul_left _ (sum_degree_pow_le_succ G k p hk hfree)
    _ = _ := by
      have hidx : k-1+k = 2*k-1 := by omega
      rw [← hidx, pow_add]
      ring

/-- A convenient version, valid even when `p=0`, for arbitrary `K_{k,p}`. -/
theorem edges_pow_le (k p : ℕ) (hk : 1 ≤ k) (hfree : (K k p).Free G) :
    G.edgeFinset.card^k ≤ (p+k^2) * (Fintype.card V)^(2*k-1) := by
  have hfree' : (K k (p+1)).Free G := fun hc =>
    hfree ((contained_succ_right k p).trans hc)
  exact (Nat.pow_le_pow_left (by omega : G.edgeFinset.card ≤ 2 * G.edgeFinset.card) k).trans
    (edges_pow_le_succ G k p hk hfree')


/-- For positive `k` the integral exponent is exactly `2 - 1/k`. -/
theorem integral_exponent (k : ℕ) (hk : 1 ≤ k) :
    (((2*k-1 : ℕ) : ℝ) / k) = 2 - 1/(k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ 2*k), Nat.cast_mul]
  push_cast
  field_simp

/-- Taking a `k`th root of a natural-number polynomial bound, with the
integer constant itself used as a (possibly nonoptimal) root bound. -/
theorem le_rpow_of_integral_power_bound (E n k e C : ℕ)
    (hk : 0 < k) (hbound : E^k ≤ C * n^e) :
    (E : ℝ) ≤ (C : ℝ) * (n : ℝ)^((e : ℝ)/k) := by
  have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hexp : ((e : ℝ)/k) * k = e := by field_simp
  have hpow : ((n : ℝ)^((e : ℝ)/k))^k = (n : ℝ)^e := by
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n), hexp, Real.rpow_natCast]
  have hboundR : (E : ℝ)^k ≤ (C : ℝ) * (n : ℝ)^e := by exact_mod_cast hbound
  have hCpow : (C : ℝ) ≤ (C : ℝ)^k := by
    exact_mod_cast Nat.le_self_pow (show k ≠ 0 by omega) C
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ)^e := by positivity
  have hright : (C : ℝ) * (n : ℝ)^e ≤
      ((C : ℝ) * (n : ℝ)^((e : ℝ)/k))^k := by
    rw [mul_pow, hpow]
    exact mul_le_mul_of_nonneg_right hCpow hnnonneg
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg E)
    (mul_nonneg (Nat.cast_nonneg C) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (show k ≠ 0 by omega)).mp
  exact hboundR.trans hright

/-- Every finite `K_{k,p}`-free graph satisfies a real-power upper bound. -/
theorem edges_le_rpow (k p : ℕ) (hk : 1 ≤ k) (hfree : (K k p).Free G) :
    (G.edgeFinset.card : ℝ) ≤ (p+k^2 : ℕ) *
      (Fintype.card V : ℝ)^(2 - 1/(k : ℝ)) := by
  have h := le_rpow_of_integral_power_bound G.edgeFinset.card (Fintype.card V)
    k (2*k-1) (p+k^2) (by omega) (edges_pow_le G k p hk hfree)
  simpa only [integral_exponent k hk] using h

end FiniteGraph


/-- The all-`n` Kővári–Sós–Turán upper bound for the ordinary extremal
number.  In particular, the statement covers zero-sized forbidden sides. -/
theorem extremalNumber_le_rpow (k p : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (SimpleGraph.extremalNumber n (K k p) : ℝ) ≤ (p+k^2 : ℕ) *
      (n : ℝ)^(2 - 1/(k : ℝ)) := by
  classical
  have hnonneg : (0 : ℝ) ≤ (p+k^2 : ℕ) * (n : ℝ)^(2 - 1/(k : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h := (SimpleGraph.extremalNumber_le_iff_of_nonneg
    (V := Fin n) (K k p) hnonneg).mpr (by
      intro G _ hfree
      simpa only [Fintype.card_fin] using edges_le_rpow G k p hk hfree)
  simpa only [Fintype.card_fin] using h

/-- The asymptotic upper bound for every fixed pair of side sizes. -/
theorem extremalNumber_isBigO (k p : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (K k p) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2 - 1/(k : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (p+k^2 : ℕ)
  filter_upwards [] with n
  have h := extremalNumber_le_rpow k p hk n
  have he : (0 : ℝ) ≤ (SimpleGraph.extremalNumber n (K k p) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ)^(2 - 1/(k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hn] using h

end E571CompleteBipartiteUpper
