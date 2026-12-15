import Submission.SplitFanCounting

/-!
# Split fans: a sharp-exponent finite edge bound

For a bipartite incidence relation with at most `n` vertices on each shore,
write `e` for the number of edges.  The main result is the entirely integral
polynomial bound

`(((e - 2*n)^3 - 2*n^5)^3) ≤ 66*n^15`.

Subtractions are in `ℕ`.  This is strong enough to recover the note's explicit
upper bound `e ≤ (2 + 66^(1/3))^(1/3) * n^(5/3) + 2*n`.  The proof uses the
common-neighbour count from `SplitFanCounting`, double counting and the finite
power-mean inequality, rather than any hypothesis from `Submission.Spec`.
-/

open Finset

namespace Erdos714SplitFan

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The ordinary degree of a column. -/
noncomputable def columnDegree (E : A → B → Prop) (b : B) : ℕ :=
  (commonRows E {b}).card

/-- Number of edges of the bipartite graph: each edge is counted once,
by its column endpoint. -/
noncomputable def edgeCount (E : A → B → Prop) : ℕ :=
  ∑ b : B, columnDegree E b

/-- The edge set is a set of ordered row-column pairs. -/
noncomputable def incidenceFinset (E : A → B → Prop) : Finset (A × B) := by
  classical
  exact ((univ : Finset A) ×ˢ (univ : Finset B)).filter fun p ↦ E p.1 p.2

/-- The degree-sum definition really is the cardinality of the incidence set. -/
theorem edgeCount_eq_card_incidence (E : A → B → Prop) :
    edgeCount E = (incidenceFinset E).card := by
  classical
  have hc (b : B) :
      columnDegree E b = ∑ a : A, if E a b then 1 else 0 := by
    simp only [columnDegree, commonRows, mem_singleton, forall_eq, card_eq_sum_ones,
      sum_filter]
  simp_rw [edgeCount, hc, incidenceFinset, card_eq_sum_ones, sum_filter,
    sum_product_right]

/-- Star double count: total common degree of the row `s`-sets equals the
sum of `choose(column degree,s)` over columns. -/
theorem sum_commonDegree_eq_sum_choose_columnDegree (s : ℕ) (E : A → B → Prop) :
    (∑ R ∈ (rowSets s : Finset (Finset A)), commonDegree E R) =
      ∑ b : B, (columnDegree E b).choose s := by
  classical
  let Q (R : Finset A) (b : B) : Prop := ∀ a ∈ R, E a b
  have habove (R : Finset A) :
      (univ : Finset B).bipartiteAbove Q R = commonCols E R := by
    ext b
    simp [bipartiteAbove, Q]
  have hbelow (b : B) :
      (rowSets s : Finset (Finset A)).bipartiteBelow Q b =
        (commonRows E {b}).powersetCard s := by
    ext R
    simp [bipartiteBelow, Q, subset_iff, and_comm]
  have hc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (rowSets s : Finset (Finset A))) (t := (univ : Finset B)) Q
  simp_rw [habove, hbelow, card_powersetCard] at hc
  exact hc

/-- The finite cubic power-mean inequality, on an arbitrary finite index set. -/
theorem sum_cube_le_card_sq_mul_sum_cube {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i)^3 ≤ s.card^2 * ∑ i ∈ s, (f i)^3 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s
    (f := fun i ↦ (f i : ℝ)) (p := (3 : ℝ)) (by norm_num) (by intros; positivity)
  rw [show (3 : ℝ) - 1 = (2 : ℝ) by norm_num] at h
  exact_mod_cast h

/-- The cube of the positive part of `d-2` is at most six times
`choose(d,3)`, including the cases `d < 2`. -/
theorem clipped_cube_le_six_choose (d : ℕ) : (d-2)^3 ≤ 6 * d.choose 3 := by
  have h := Nat.pow_sub_le_descFactorial d 3
  have heq : d+1-3 = d-2 := by omega
  rw [heq, Nat.descFactorial_eq_factorial_mul_choose] at h
  change (d-2)^3 ≤ 6*d.choose 3 at h
  exact h

/-- The summed version of the clipped cubic estimate. -/
theorem sum_clipped_cube_le_six_choose {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, (f i - 2)^3) ≤ 6 * ∑ i ∈ s, (f i).choose 3 := by
  calc
    _ ≤ ∑ i ∈ s, 6 * (f i).choose 3 :=
      sum_le_sum fun i _ ↦ clipped_cube_le_six_choose (f i)
    _ = _ := by rw [mul_sum]

/-- `6 * choose(n,3) ≤ n³`, uniformly including small `n`. -/
theorem six_choose_le_cube (n : ℕ) : 6 * n.choose 3 ≤ n^3 := by
  have h := Nat.descFactorial_le_pow n 3
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  change 6*n.choose 3 ≤ n^3 at h
  exact h

/-- The polynomial consequence of the numerical common-degree count.  This
form keeps the combinatorial hypotheses separate and is valid for all `n`,
including `n=0`, with no division and no real powers. -/
theorem edge_polynomial_of_common_count (n : ℕ) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hcount : (∑ R ∈ (rowSets 3 : Finset (Finset A)),
      (commonDegree E R).choose 3) ≤ 11 * n.choose 3) :
    (((edgeCount E - 2*n)^3 - 2*n^5)^3) ≤ 66*n^15 := by
  classical
  let N := n.choose 3
  let S : Finset (Finset A) := rowSets 3
  let T := ∑ R ∈ S, (commonDegree E R - 2)
  let D := ∑ R ∈ S, commonDegree E R
  have hS : S.card ≤ N := by
    dsimp [S, N]
    simp only [card_rowSets]
    exact Nat.choose_le_choose 3 hA
  have hclipped : (∑ R ∈ S, (commonDegree E R - 2)^3) ≤ 66 * N := by
    calc
      _ ≤ 6 * ∑ R ∈ S, (commonDegree E R).choose 3 :=
        sum_clipped_cube_le_six_choose S (commonDegree E)
      _ ≤ 6 * (11 * N) := Nat.mul_le_mul_left 6 hcount
      _ = 66 * N := by ring
  have hT : T^3 ≤ 66 * N^3 := by
    calc
      T^3 ≤ S.card^2 * ∑ R ∈ S, (commonDegree E R - 2)^3 :=
        sum_cube_le_card_sq_mul_sum_cube S (fun R ↦ commonDegree E R - 2)
      _ ≤ N^2 * (66 * N) := Nat.mul_le_mul (Nat.pow_le_pow_left hS 2) hclipped
      _ = 66 * N^3 := by ring
  have hD : D ≤ T + 2*N := by
    calc
      D ≤ ∑ R ∈ S, ((commonDegree E R - 2) + 2) := by
        apply sum_le_sum
        intro R hR
        omega
      _ = T + 2*S.card := by simp [T, sum_add_distrib, Nat.mul_comm]
      _ ≤ T + 2*N := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hS) T
  have hstars : (∑ b : B, (columnDegree E b).choose 3) = D := by
    exact (sum_commonDegree_eq_sum_choose_columnDegree 3 E).symm
  have heclip : edgeCount E - 2*n ≤ ∑ b : B, (columnDegree E b - 2) := by
    have he : edgeCount E ≤ (∑ b : B, (columnDegree E b - 2)) + 2*n := by
      calc
        edgeCount E = ∑ b : B, columnDegree E b := rfl
        _ ≤ ∑ b : B, ((columnDegree E b - 2) + 2) := by
          apply sum_le_sum
          intro b hb
          omega
        _ = (∑ b : B, (columnDegree E b - 2)) + 2*(Fintype.card B) := by
          simp [sum_add_distrib, Nat.mul_comm]
        _ ≤ (∑ b : B, (columnDegree E b - 2)) + 2*n :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hB) _
    omega
  have hecube : (edgeCount E - 2*n)^3 ≤ n^2 * (6*D) := by
    calc
      _ ≤ (∑ b : B, (columnDegree E b - 2))^3 := Nat.pow_le_pow_left heclip 3
      _ ≤ (Fintype.card B)^2 * ∑ b : B, (columnDegree E b - 2)^3 := by
        simpa using sum_cube_le_card_sq_mul_sum_cube (univ : Finset B)
          (fun b ↦ columnDegree E b - 2)
      _ ≤ n^2 * (6 * ∑ b : B, (columnDegree E b).choose 3) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_left hB 2)
        simpa using sum_clipped_cube_le_six_choose (univ : Finset B) (columnDegree E)
      _ = n^2 * (6*D) := by rw [hstars]
  have h6N : 6*N ≤ n^3 := six_choose_le_cube n
  have hecube' : (edgeCount E - 2*n)^3 ≤ 2*n^5 + 6*n^2*T := by
    calc
      _ ≤ n^2 * (6*D) := hecube
      _ ≤ n^2 * (6*(T+2*N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD)
      _ = 6*n^2*T + (2*n^2)*(6*N) := by ring
      _ ≤ 6*n^2*T + (2*n^2)*n^3 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h6N) _
      _ = 2*n^5 + 6*n^2*T := by ring
  have heclipped : (edgeCount E - 2*n)^3 - 2*n^5 ≤ 6*n^2*T := by omega
  calc
    _ ≤ (6*n^2*T)^3 := Nat.pow_le_pow_left heclipped 3
    _ = (n^6 * 6^3) * T^3 := by ring
    _ ≤ (n^6 * 6^3) * (66*N^3) := Nat.mul_le_mul_left _ hT
    _ = (66*n^6) * (6*N)^3 := by ring
    _ ≤ (66*n^6) * (n^3)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6N 3)
    _ = 66*n^15 := by ring

/-- The requested graph-theoretic polynomial bound for a `K₄,₄`-free
graph with no induced `F₃`. -/
theorem edge_polynomial (n : ℕ) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hK : NoBiclique 4 E) (hF : ¬ HasInducedF3 E) :
    (((edgeCount E - 2*n)^3 - 2*n^5)^3) ≤ 66*n^15 :=
  edge_polynomial_of_common_count n E hA hB
    (sum_choose_commonDegree_le_eleven n E hA hB hK hF)

/-- The same bound follows from the stronger assumption of no weak `F₃`,
without assuming `K₄,₄`-freeness. -/
theorem edge_polynomial_of_no_fan (n : ℕ) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hF : ¬ HasFan 3 E) :
    (((edgeCount E - 2*n)^3 - 2*n^5)^3) ≤ 66*n^15 := by
  apply edge_polynomial_of_common_count n E hA hB
  have h := sum_choose_commonDegree_le_general 3 E hF
  have ha := Nat.choose_le_choose 3 hA
  have hb := Nat.choose_le_choose 3 hB
  change (∑ R ∈ (rowSets 3 : Finset (Finset A)), (commonDegree E R).choose 3) ≤
    (Fintype.card A).choose 3 + 10 * (Fintype.card B).choose 3 at h
  omega

#print axioms edgeCount_eq_card_incidence
#print axioms sum_commonDegree_eq_sum_choose_columnDegree
#print axioms sum_cube_le_card_sq_mul_sum_cube
#print axioms edge_polynomial_of_common_count
#print axioms edge_polynomial
#print axioms edge_polynomial_of_no_fan

end Erdos714SplitFan
