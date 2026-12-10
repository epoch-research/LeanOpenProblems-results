import Submission.Reservoir

/-! # Target vertex set preserving both codegree and bridge multiplicity -/
namespace Erdos184.Reservoir
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private def arrowWeight (Q : Finset (V×V)) (v : V) : ℕ :=
  (Q.filter (fun p ↦ p.1 = v)).card + (Q.filter (fun p ↦ p.2 = v)).card

private lemma arrowWeight_le (Q : Finset (V×V)) (v : V) : arrowWeight Q v ≤ 2 * Fintype.card V := by
  classical
  have h1 : Q.filter (fun p ↦ p.1 = v) ⊆ ({v} : Finset V) ×ˢ univ := by
    rintro ⟨u,w⟩ hp
    simp only [mem_filter] at hp
    simp [hp.2]
  have h2 : Q.filter (fun p ↦ p.2 = v) ⊆ univ ×ˢ ({v} : Finset V) := by
    rintro ⟨u,w⟩ hp
    simp only [mem_filter] at hp
    simp [hp.2]
  simpa [arrowWeight, two_mul] using Nat.add_le_add (card_le_card h1) (card_le_card h2)

private lemma sum_arrowWeight (Q : Finset (V×V)) (A : Finset V) :
    ∑ x ∈ A, arrowWeight Q x = (Q.filter (fun p ↦ p.1 ∈ A)).card + (Q.filter (fun p ↦ p.2 ∈ A)).card := by
  simp only [arrowWeight, sum_add_distrib, sum_card_fiberwise_eq_card_filter]

def arrowsOutside (Q : Finset (V×V)) (A : Finset V) := Q.filter fun p ↦ p.1 ∉ A ∧ p.2 ∉ A

/-- Deleting a target of size at least `|S| / 2^16` preserves most common neighbors of every pair
and most arrows in every designated family, with additive errors. -/
theorem exists_target {ι : Type*} (S : Finset V) (N : V → Finset V)
    (s : Finset ι) (arr : ι → Finset (V×V)) (t : ℕ)
    (ht : 2^16 * ((Fintype.card V)^2 + 2 * Fintype.card V * s.card) < 2^t) :
    ∃ A ⊆ S, S.card ≤ 2^16 * A.card ∧
      (∀ u v, (N u ∩ N v).card ≤ 2 * ((N u ∩ N v) \ A).card + 2*t) ∧
      ∀ i ∈ s, (arr i).card ≤ 2 * (arrowsOutside (arr i) A).card + 4 * Fintype.card V * t := by
  classical
  let I := (univ : Finset (V × V)).disjSum s
  let w : ((V × V) ⊕ ι) → V → ℕ := Sum.elim
    (fun p v ↦ if v ∈ (N p.1 ∩ N p.2) then 1 else 0) (fun i v ↦ arrowWeight (arr i) v)
  let m : ((V × V) ⊕ ι) → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2*Fintype.card V)
  have hm (i : _) (_ : i ∈ I) (v : V) : w i v ≤ m i := by
    cases i with
    | inl p => dsimp [w, m]; split <;> decide
    | inr p => exact arrowWeight_le ..
  have hsum : 2^16 * (∑ i ∈ I, m i) < 2^t := by
    simpa [I, m, sum_disjSum, Fintype.card_prod, sq, Nat.mul_comm, mul_left_comm] using ht
  obtain ⟨A,hAS,hA,hq⟩ := exists_weighted_sample S I w m t hm hsum
  refine ⟨A,hAS,hA,fun u v ↦ ?_,fun i hi ↦ ?_⟩
  · have H := hq (Sum.inl (u,v)) (by simp [I])
    simp only [m, w, Sum.elim_inl, Finset.sum_ite_mem, Finset.sum_const, Finset.univ_inter,
      Nat.nsmul_eq_mul, mul_one, one_mul] at H
    rw [inter_comm A] at H
    have hpart := card_sdiff_add_card_inter (N u ∩ N v) A
    omega
  · have H := hq (Sum.inr i) (by simp [I, hi])
    simp only [w,m,Sum.elim_inr, sum_arrowWeight, mem_univ, filter_true] at H
    let Q := arr i
    have hcover : Q ⊆ arrowsOutside Q A ∪ (Q.filter fun p ↦ p.1 ∈ A) ∪ (Q.filter fun p ↦ p.2 ∈ A) := by
      intro p hp
      by_cases hx : p.1 ∈ A
      · simp [hx, hp]
      by_cases hy : p.2 ∈ A <;> simp [arrowsOutside, hy, hx, hp]
    have hcard := (card_le_card hcover).trans (card_union_le ..)
    have hcard2 := card_union_le (arrowsOutside Q A) (Q.filter fun p ↦ p.1 ∈ A)
    dsimp only [Q] at hcard hcard2
    rw [show (2*Fintype.card V)*(8*t) = 4*(4*Fintype.card V*t) by ring] at H
    omega

end Erdos184.Reservoir