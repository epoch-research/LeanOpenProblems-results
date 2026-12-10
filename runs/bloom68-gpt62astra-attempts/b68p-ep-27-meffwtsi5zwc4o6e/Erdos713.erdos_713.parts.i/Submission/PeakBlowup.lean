import Submission.Binary
import Submission.Gate

/-! The full, loopless blowup used at a peak. Each neighbour of a base vertex gives
one entire fibre of neighbours, and the images in a single fibre have capacity `m`. -/

namespace E713.Peak
open SimpleGraph Finset

abbrev blow {X : Type*} (G : SimpleGraph X) (m : ℕ) : SimpleGraph (X × Fin m) :=
  G.comap Prod.fst

theorem fiber_capacity {T X : Type*} [Fintype T] {m : ℕ} {x : X} (f : T → X × Fin m)
    (hf : Function.Injective f) (hx : ∀ t, (f t).1 = x) : Fintype.card T ≤ m := by
  simpa using Fintype.card_le_of_injective (fun t => (f t).2)
    (fun a b h => hf (Prod.ext ((hx a).trans (hx b).symm) h))

theorem degree_blow {X : Type*} [Fintype X] (G : SimpleGraph X) (m : ℕ)
    [DecidableRel G.Adj] (z : X × Fin m) :
    (blow G m).degree z = G.degree z.1 * m := by
  have he : (blow G m).neighborFinset z = (G.neighborFinset z.1) ×ˢ univ := by
    ext a
    simp [blow]
  simp only [SimpleGraph.degree, he, Finset.card_product, card_univ, Fintype.card_fin]

theorem peak_of_free {k j : ℕ} (hj : j ≠ 0)
    (hf : (Gate.graph k).Free (blow (binaryGaloisGraph j) (Gate.r k))) :
    Gate.r k * 4 ^ j * (2 ^ j - 1) * Gate.r k ≤
      2 * extremalNumber (Gate.r k * 4 ^ j) (Gate.graph k) := by
  classical
  let F := GaloisField 2 j
  let _ := Fintype.ofFinite F
  let G := binaryPolarity F
  let B := blow G (Gate.r k)
  have hbase : Fintype.card (F × F) = 4 ^ j := by
    rw [← Nat.card_eq_fintype_card]
    exact binary_galois_order hj
  have hn : Fintype.card ((F × F) × Fin (Gate.r k)) = Gate.r k * 4 ^ j := by
    rw [Fintype.card_prod, Fintype.card_fin, hbase, mul_comm]
  have hd (z : (F × F) × Fin (Gate.r k)) : (2 ^ j - 1) * Gate.r k ≤ B.degree z := by
    rw [degree_blow]
    apply Nat.mul_le_mul_right
    have h := binary_galois_degree_ge hj z.1
    rwa [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at h
  have he : B.edgeFinset.card ≤ extremalNumber (Gate.r k * 4 ^ j) (Gate.graph k) := by
    rw [← hn]
    exact card_edgeFinset_le_extremalNumber hf
  calc
    _ = ∑ _ : (F × F) × Fin (Gate.r k), (2 ^ j - 1) * Gate.r k := by
      simp only [sum_const, card_univ, hn, smul_eq_mul]; ring
    _ ≤ ∑ z, B.degree z := sum_le_sum fun z _ => hd z
    _ = _ := B.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left 2 he

end E713.Peak
