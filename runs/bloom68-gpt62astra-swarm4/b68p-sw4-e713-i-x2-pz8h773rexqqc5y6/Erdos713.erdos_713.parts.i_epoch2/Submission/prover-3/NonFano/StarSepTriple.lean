import Submission.NonFano.StarSepCount

/-! # Common-neighbor triples in two or three groups

Union-bound the *witness* of a common neighbor. Independence is only used
across groups. Two leaves in one group use the exact pair law instead.
-/
namespace NonFano.StarTest
open Finset
open ThickUI (codeg)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {r b : ℕ}

theorem probStar_leaf_neighbor_le (p : Option (Fin b)) (z : V) :
    probStar G (fun s => G.Adj z (s.leaf p)) ≤ (G.degree z : ℝ) * atomCap G := by
  classical
  have h : univ.filter (G.Adj z) = G.neighborFinset z := by ext; simp
  calc
    _ = ∑ x : V with G.Adj z x, probStar G (fun s : Star b V => s.leaf p = x) := by
      convert! mass_map (starWt G) (fun s : Star b V => s.leaf p) (G.Adj z) using 2
      ext x; simp
    _ ≤ ∑ _x : V with G.Adj z _x, atomCap G := sum_le_sum fun x _ => probStar_leaf_le G p x
    _ = _ := by simp [h]

/-- All three groups distinct: repeated *values* are allowed. -/
theorem prob_triple_three_le (hZ : 0 < Z G) (p q s : Branch r b)
    (hpq : p.1 ≠ q.1) (hps : p.1 ≠ s.1) (hqs : q.1 ≠ s.1) :
    prob G (fun a => ∃ z, G.Adj z (branch a p) ∧ G.Adj z (branch a q) ∧ G.Adj z (branch a s)) ≤
      (∑ z : V, (G.degree z : ℝ)^3) * atomCap G ^ 3 := by
  refine (prob_exists_le G _).trans ?_
  rw [sum_mul]; apply sum_le_sum; intro z _
  simp only [branch]
  rw [prob_three G hZ hpq hps hqs (fun t => G.Adj z (t.leaf p.2))
    (fun t => G.Adj z (t.leaf q.2)) (fun t => G.Adj z (t.leaf s.2))]
  let C := (G.degree z : ℝ) * atomCap G
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (atomCap_nonneg G)
  calc
    _ ≤ C * C * C := mul_le_mul
      (mul_le_mul (probStar_leaf_neighbor_le G p.2 z) (probStar_leaf_neighbor_le G q.2 z) (probStar_nonneg ..) hC)
      (probStar_leaf_neighbor_le G s.2 z) (probStar_nonneg ..) (mul_nonneg hC hC)
    _ = _ := by dsimp [C]; ring

/-- Two distinct leaf slots in group `i` and one leaf in group `j ≠ i`.
No `x ≠ y` restriction when integrating over their vertex values. -/
theorem prob_triple_two_one_le (hZ : 0 < Z G) {i j : Fin r} (hij : i ≠ j)
    {p q : Option (Fin b)} (hpq : p ≠ q) (s : Option (Fin b)) :
    prob G (fun a : Sample r b V => ∃ z, G.Adj z (branch a (i,p)) ∧
      G.Adj z (branch a (i,q)) ∧ G.Adj z (branch a (j,s))) ≤
      atomCap G * G.maxDegree / Z G * sqCodegMass G := by
  refine (prob_exists_le G _).trans ?_
  let T (z : V) := ∑ e : V × V with G.Adj z e.1 ∧ G.Adj z e.2, (codeg G e.1 e.2 : ℝ)
  calc
    _ ≤ ∑ z : V, (T z / Z G) * (atomCap G * G.maxDegree) := by
      apply sum_le_sum; intro z _
      have he := prob_two G hZ hij (fun t : Star b V => G.Adj z (t.leaf p) ∧ G.Adj z (t.leaf q))
        (fun t => G.Adj z (t.leaf s))
      simp only [and_assoc] at he
      simp only [branch]
      rw [he, probStar_two_leaf_event G hpq (fun x y => G.Adj z x ∧ G.Adj z y), ← sum_div]
      apply mul_le_mul _ _ (probStar_nonneg ..) (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hZ.le)
      · apply div_le_div_of_nonneg_right _ hZ.le
        apply le_of_eq; apply sum_congr _ (fun _ _ => rfl); ext; simp
      · refine (probStar_leaf_neighbor_le G s z).trans ?_; rw [mul_comm (atomCap G)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree z) (atomCap_nonneg G)
    _ = _ := by rw [← sum_mul, ← sum_div, show ∑ z, T z = sqCodegMass G from sum_neighbor_codeg_eq_sqCodegMass G]; ring

end NonFano.StarTest
