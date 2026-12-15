import Submission.Maynard.CollisionTail

/-!
# Coprimality structure of a nonzero collision term

If both required divisor vectors lie on the product-squarefree support,
then all ordinary diagonal divisors and all directed-edge divisors are
mutually coprime.  Consequently the lcms defining the required vectors are
products, and their vector totients factor exactly.  This is the arithmetic
structure needed before estimating the collision tail.
-/

open Finset
open scoped BigOperators

namespace Maynard.CollisionCoprime

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.SeparatedLocal
open Maynard.CollisionKernel Maynard.CollisionCoordinates Maynard.CollisionTail

/-- The two required vectors both lie on the valid product-squarefree support. -/
def ValidRequired {k R W : ℕ} (u : Fin k → ℕ) (s : Edge k → ℕ) : Prop :=
  leftRequired u s ∈ validVectors k R W ∧ rightRequired u s ∈ validVectors k R W

/-- Each ordinary diagonal divisor divides the corresponding left and right
required coordinates; each edge divisor divides its source on the left and
its target on the right. -/
theorem required_components_divide {k : ℕ} (u : Fin k → ℕ) (s : Edge k → ℕ) :
    VectorDvd u (leftRequired u s) ∧ VectorDvd u (rightRequired u s) ∧
      EdgeDivides s (leftRequired u s) (rightRequired u s) :=
  (required_dvd_iff u (leftRequired u s) (rightRequired u s) s).mp
    ⟨fun _ => dvd_rfl, fun _ => dvd_rfl⟩

/-- Distinct diagonal-coordinate divisors are coprime. -/
theorem diagonal_coprime {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) {i j : Fin k} (hij : i ≠ j) :
    Nat.Coprime (u i) (u j) := by
  have hsq := (mem_validVectors_iff.mp hv.1).2.2.1
  have hc := coordinate_coprime_of_squarefree_product (leftRequired u s) hsq hij
  have hdiv := (required_components_divide u s).1
  exact hc.of_dvd (hdiv i) (hdiv j)

/-- Every diagonal-coordinate divisor is coprime to every directed-edge
divisor, including edges incident to that coordinate. -/
theorem diagonal_edge_coprime {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) (i : Fin k) (a : Edge k) :
    Nat.Coprime (u i) (s a) := by
  have hd := required_components_divide u s
  by_cases h : i = a.val.1
  · have hi : i ≠ a.val.2 := by
      intro heq
      exact a.property (h.symm.trans heq)
    have hsq := (mem_validVectors_iff.mp hv.2).2.2.1
    have hc := coordinate_coprime_of_squarefree_product (rightRequired u s) hsq hi
    exact hc.of_dvd (hd.2.1 i) (hd.2.2 a).2
  · have hsq := (mem_validVectors_iff.mp hv.1).2.2.1
    have hc := coordinate_coprime_of_squarefree_product (leftRequired u s) hsq h
    exact hc.of_dvd (hd.1 i) (hd.2.2 a).1

/-- Distinct directed-edge divisors are coprime. -/
theorem edge_edge_coprime {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) {a b : Edge k} (hab : a ≠ b) :
    Nat.Coprime (s a) (s b) := by
  have hd := (required_components_divide u s).2.2
  by_cases hsource : a.val.1 = b.val.1
  · have htarget : a.val.2 ≠ b.val.2 := by
      intro h
      apply hab
      apply Subtype.ext
      exact Prod.ext hsource h
    have hsq := (mem_validVectors_iff.mp hv.2).2.2.1
    have hc := coordinate_coprime_of_squarefree_product (rightRequired u s) hsq htarget
    exact hc.of_dvd (hd a).2 (hd b).2
  · have hsq := (mem_validVectors_iff.mp hv.1).2.2.1
    have hc := coordinate_coprime_of_squarefree_product (leftRequired u s) hsq hsource
    exact hc.of_dvd (hd a).1 (hd b).1

/-- The left required coordinate is the product of its diagonal divisor
and all outgoing edge divisors. -/
theorem leftRequired_eq_product {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) (i : Fin k) :
    leftRequired u s i = u i * ∏ a ∈ (Finset.univ : Finset (Edge k)).filter
      (fun a => a.val.1 = i), s a := by
  classical
  let f : Edge k → ℕ := fun a => if a.val.1 = i then s a else 1
  have hpair : ((Finset.univ : Finset (Edge k)) : Set (Edge k)).Pairwise
      (Function.onFun Nat.Coprime f) := by
    intro a ha b hb hab
    change Nat.Coprime (f a) (f b)
    dsimp [f]
    by_cases ha' : a.val.1 = i <;> by_cases hb' : b.val.1 = i <;>
      simp only [ha', hb', if_true, if_false]
    all_goals first | exact edge_edge_coprime hv hab | simp
  have hc : Nat.Coprime (u i) (∏ a, f a) := by
    apply Nat.Coprime.prod_right
    intro a ha
    dsimp [f]
    by_cases h : a.val.1 = i
    · simp only [h, if_true]
      exact diagonal_edge_coprime hv i a
    · simp [h]
  calc
    leftRequired u s i = Nat.lcm (u i) (Finset.univ.lcm f) := rfl
    _ = Nat.lcm (u i) (∏ a, f a) := by rw [Finset.lcm_eq_prod hpair]
    _ = u i * ∏ a, f a := hc.lcm_eq_mul
    _ = _ := by rw [Finset.prod_filter]

/-- The analogous product for incoming edge divisors. -/
theorem rightRequired_eq_product {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) (i : Fin k) :
    rightRequired u s i = u i * ∏ a ∈ (Finset.univ : Finset (Edge k)).filter
      (fun a => a.val.2 = i), s a := by
  classical
  let f : Edge k → ℕ := fun a => if a.val.2 = i then s a else 1
  have hpair : ((Finset.univ : Finset (Edge k)) : Set (Edge k)).Pairwise
      (Function.onFun Nat.Coprime f) := by
    intro a ha b hb hab
    change Nat.Coprime (f a) (f b)
    dsimp [f]
    by_cases ha' : a.val.2 = i <;> by_cases hb' : b.val.2 = i <;>
      simp only [ha', hb', if_true, if_false]
    all_goals first | exact edge_edge_coprime hv hab | simp
  have hc : Nat.Coprime (u i) (∏ a, f a) := by
    apply Nat.Coprime.prod_right
    intro a ha
    dsimp [f]
    by_cases h : a.val.2 = i
    · simp only [h, if_true]
      exact diagonal_edge_coprime hv i a
    · simp [h]
  calc
    rightRequired u s i = Nat.lcm (u i) (Finset.univ.lcm f) := rfl
    _ = Nat.lcm (u i) (∏ a, f a) := by rw [Finset.lcm_eq_prod hpair]
    _ = u i * ∏ a, f a := hc.lcm_eq_mul
    _ = _ := by rw [Finset.prod_filter]

/-- Product of all edge totients, as a real number. -/
noncomputable def edgePhi {k : ℕ} (s : Edge k → ℕ) : ℝ :=
  ∏ a, ((s a).totient : ℝ)

/-- Exact totient factorization for either orientation of the collision
constraints. -/
theorem required_vectorPhi_factor {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) :
    vectorPhi (leftRequired u s) = vectorPhi u * edgePhi s ∧
      vectorPhi (rightRequired u s) = vectorPhi u * edgePhi s := by
  classical
  have hpair : ∀ a ∈ (Finset.univ : Finset (Edge k)), ∀ b ∈ (Finset.univ : Finset (Edge k)),
      a ≠ b → Nat.Coprime (s a) (s b) := by
    intro a ha b hb hab
    exact edge_edge_coprime hv hab
  have hrow (i : Fin k) :
      ((leftRequired u s i).totient : ℝ) = ((u i).totient : ℝ) *
        ∏ a ∈ (Finset.univ : Finset (Edge k)).filter (fun a => a.val.1 = i),
          ((s a).totient : ℝ) := by
    let A := (Finset.univ : Finset (Edge k)).filter (fun a => a.val.1 = i)
    have hc : Nat.Coprime (u i) (∏ a ∈ A, s a) := by
      apply Nat.Coprime.prod_right
      intro a ha
      exact diagonal_edge_coprime hv i a
    have hp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime (s a) (s b) := by
      intro a ha b hb hab
      exact edge_edge_coprime hv hab
    rw [leftRequired_eq_product hv i, Nat.totient_mul hc, totient_prod_pairwise A s hp,
      Nat.cast_mul, Nat.cast_prod]
  have hcol (i : Fin k) :
      ((rightRequired u s i).totient : ℝ) = ((u i).totient : ℝ) *
        ∏ a ∈ (Finset.univ : Finset (Edge k)).filter (fun a => a.val.2 = i),
          ((s a).totient : ℝ) := by
    let A := (Finset.univ : Finset (Edge k)).filter (fun a => a.val.2 = i)
    have hc : Nat.Coprime (u i) (∏ a ∈ A, s a) := by
      apply Nat.Coprime.prod_right
      intro a ha
      exact diagonal_edge_coprime hv i a
    have hp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime (s a) (s b) := by
      intro a ha b hb hab
      exact edge_edge_coprime hv hab
    rw [rightRequired_eq_product hv i, Nat.totient_mul hc, totient_prod_pairwise A s hp,
      Nat.cast_mul, Nat.cast_prod]
  constructor
  · unfold vectorPhi edgePhi
    simp_rw [hrow]
    rw [Finset.prod_mul_distrib, Finset.prod_fiberwise (Finset.univ : Finset (Edge k))
      (fun a => a.val.1) (fun a => ((s a).totient : ℝ))]
  · unfold vectorPhi edgePhi
    simp_rw [hcol]
    rw [Finset.prod_mul_distrib, Finset.prod_fiberwise (Finset.univ : Finset (Edge k))
      (fun a => a.val.2) (fun a => ((s a).totient : ℝ))]

#print axioms diagonal_coprime
#print axioms diagonal_edge_coprime
#print axioms edge_edge_coprime
#print axioms leftRequired_eq_product
#print axioms rightRequired_eq_product
#print axioms required_vectorPhi_factor

end Maynard.CollisionCoprime
