import FormalConjecturesUtil

/-! # Transfer of codegree tails through a dense clan quotient

The uncloned host is bipartite, with arbitrary finite row/column sets. For disjoint classes
of almost identical vertices it suffices to measure the total number of present flags in
individual class pairs. No assumption of global biregularity, on uncovered vertices, or on
self-codegrees is used.
-/

open Finset
open scoped Classical
noncomputable section
namespace Erdos713.QuotTail

variable {U V I J : Type*}

/-- Number of incidences of a relation between two finite subsets. -/
def edgeMass (R : U → V → Prop) (A : Finset U) (B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (R x))

/-- Common neighbors restricted to a finite set on the other side. -/
def coIn (R : U → V → Prop) (B : Finset V) (x y : U) : ℕ := #(B.filter fun z ↦ R x z ∧ R y z)

/-- The off-diagonal, weighted upper tail of common-neighbor counts. -/
def wt [Fintype V] (R : U → V → Prop) (c : ℕ) (x y : U) : ℕ :=
  if x ≠ y ∧ c < coIn R univ x y then coIn R univ x y else 0

def tailMass [Fintype U] [Fintype V] (R : U → V → Prop) (c : ℕ) : ℕ := ∑ x, ∑ y, wt R c x y

lemma edgeMass_comm (R : U → V → Prop) (A : Finset U) (B : Finset V) :
    edgeMass R A B = edgeMass (Function.swap R) B A := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R

private lemma add_coIn (R : U → V → Prop) (B : Finset V) (x y : U) :
    #(B.filter (R x)) + #(B.filter (R y)) ≤ #B + coIn R B x y := by
  let s := B.filter (R x); let t := B.filter (R y)
  change #s + #t ≤ _
  rw [← card_union_add_card_inter]
  apply add_le_add
  · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  · refine card_le_card fun z hz => ?_
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hz).1).1,
      (mem_filter.mp (mem_inter.mp hz).1).2,(mem_filter.mp (mem_inter.mp hz).2).2⟩

private lemma coIn_blocks_lower (R : U → V → Prop) (A A' : Finset U) (B : Finset V)
    (ha : 15 * #A * #B ≤ 16 * edgeMass R A B) (ha' : 15 * #A' * #B ≤ 16 * edgeMass R A' B) :
    7 * #A * #A' * #B ≤ 8 * ∑ x ∈ A, ∑ y ∈ A', coIn R B x y := by
  have h : (∑ x ∈ A, ∑ y ∈ A', (#(B.filter (R x)) + #(B.filter (R y)))) ≤
      ∑ x ∈ A, ∑ y ∈ A', (#B + coIn R B x y) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => add_coIn R B x y
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum] at h
  unfold edgeMass at ha ha'
  nlinarith only [h, Nat.mul_le_mul_left #A' ha, Nat.mul_le_mul_left #A ha']

private lemma coIn_le_global [Fintype V] (R : U → V → Prop) (B : J → Finset V)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (S : Finset J) (x y : U) :
    ∑ j ∈ S, coIn R (B j) x y ≤ coIn R univ x y := by
  unfold coIn
  rw [← card_biUnion (t:=fun j => (B j).filter fun z => R x z ∧ R y z) (show (↑S:Set J).PairwiseDisjoint _ from ?_)]
  · apply card_le_card; intro z hz; rcases mem_biUnion.mp hz with ⟨j,_,hz⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  · intro i _ j _ hij
    exact Disjoint.mono (filter_subset ..) (filter_subset ..) (hB hij)

private lemma pair_bound [Fintype J] [Fintype V] (R : U → V → Prop) (Q : I → J → Prop)
    (A : I → Finset U) (B : J → Finset V)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    {a b c : ℕ} (ha : ∀ i, a ≤ #(A i)) (hb : ∀ j, b ≤ #(B j))
    (hc : 4*c ≤ 5*b)
    (dense : ∀ i j, Q i j → 15 * #(A i) * #(B j) ≤ 16 * edgeMass R (A i) (B j)) (i i' : I) :
    (b * a^2) * wt Q 1 i i' ≤ 4 * ∑ x ∈ A i, ∑ y ∈ A i', wt R c x y := by
  rw [show wt Q 1 i i' = (if i ≠ i' ∧ 1 < coIn Q univ i i' then coIn Q univ i i' else 0) from rfl]; split_ifs with h
  case neg => exact Nat.zero_le _
  rcases h with ⟨hii,hk⟩
  let S := univ.filter fun j => Q i j ∧ Q i' j
  change _ * #S ≤ _
  let m := 7 * #(A i) * #(A i')
  have hm (j) (hj : j ∈ S) : m*b ≤ 8 * ∑ x ∈ A i, ∑ y ∈ A i', coIn R (B j) x y :=
    (Nat.mul_le_mul_left _ (hb _)).trans (coIn_blocks_lower _ _ _ _
      (dense _ _ (mem_filter.mp hj).2.1) (dense _ _ (mem_filter.mp hj).2.2))
  have hcSum : m*b*#S ≤ 8 * ∑ x ∈ A i, ∑ y ∈ A i', coIn R univ x y := by
    calc
      _ = ∑ _j ∈ S, m*b := by simp [mul_comm]
      _ ≤ ∑ j ∈ S, 8 * ∑ x ∈ A i, ∑ y ∈ A i', coIn R (B j) x y := sum_le_sum hm
      _ = 8 * ∑ x ∈ A i, ∑ y ∈ A i', ∑ j ∈ S, coIn R (B j) x y := by
        rw [← mul_sum, sum_comm (s:=S) (t:=A i)]; congr 2 with x; rw [sum_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum (fun x _ => sum_le_sum (fun y _ => coIn_le_global R B hB S x y)))
  have hw : ∑ x ∈ A i, ∑ y ∈ A i', coIn R univ x y ≤
      #(A i) * #(A i') * c + ∑ x ∈ A i, ∑ y ∈ A i', wt R c x y := by
    calc
      _ ≤ ∑ x ∈ A i, ∑ y ∈ A i', (c + wt R c x y) := by
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        have hxy : x ≠ y := fun he => disjoint_left.mp (hA hii) hx (he ▸ hy)
        by_cases hw : c < coIn R univ x y
        · rw [wt, if_pos ⟨hxy,hw⟩]; omega
        · rw [wt, if_neg (fun H => hw H.2)]; omega
      _ = _ := by simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id]; ring
  have hsize : a^2 ≤ #(A i) * #(A i') := by rw [sq]; gcongr <;> apply ha
  have hh : 8*c ≤ 5*b*#S := by
    have hs : 2 ≤ #S := hk
    exact (show 8*c ≤ 5*b*2 by omega).trans (Nat.mul_le_mul_left _ hs)
  dsimp [m] at hcSum
  nlinarith only [Nat.mul_le_mul_left 8 hw, hcSum, Nat.mul_le_mul_left (#(A i)*#(A i')) hh,
    Nat.mul_le_mul_right #S (Nat.mul_le_mul_left b hsize)]

private lemma clustered_sum_le [Fintype U] [Fintype I] (A : I → Finset U)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (f : U → ℕ) :
    ∑ i, ∑ x ∈ A i, f x ≤ ∑ x, f x := by
  rw [← sum_biUnion (t:=A) (show (↑(univ:Finset I): Set I).PairwiseDisjoint A from fun _ _ _ _ hij => hA hij)]
  exact sum_le_sum_of_subset (subset_univ _)

/-- If the quotient only uses sufficiently dense cells, then its excess tail (codegrees ≥ 2)
can be charged to the overcap tail of the original graph. Pair indices are ordered and distinct.
Use `Function.swap` to get the same assertion for column codegrees. -/
theorem tail_transfer [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (R : U → V → Prop) (Q : I → J → Prop) (A : I → Finset U) (B : J → Finset V)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    {a b c : ℕ} (ha : ∀ i, a ≤ #(A i)) (hb : ∀ j, b ≤ #(B j)) (hc : 4*c ≤ 5*b)
    (dense : ∀ i j, Q i j → 15 * #(A i) * #(B j) ≤ 16 * edgeMass R (A i) (B j)) :
    (b*a^2) * tailMass Q 1 ≤ 4 * tailMass R c := by
  calc
    _ = ∑ i, ∑ j, (b*a^2)*wt Q 1 i j := by simp only [tailMass,mul_sum]
    _ ≤ ∑ i, ∑ j, 4*∑ x ∈ A i, ∑ y ∈ A j, wt R c x y :=
      sum_le_sum (fun i _ => sum_le_sum fun j _ => pair_bound R Q A B hA hB ha hb hc dense i j)
    _ = 4 * ∑ i, ∑ x ∈ A i, ∑ j, ∑ y ∈ A j, wt R c x y := by
      simp only [← mul_sum]; congr 2 with i; rw [sum_comm]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ ∑ i, ∑ x ∈ A i, ∑ y, wt R c x y :=
          sum_le_sum fun _ _ => sum_le_sum fun x _ => clustered_sum_le A hA _
        _ ≤ _ := clustered_sum_le A hA _

end Erdos713.QuotTail
