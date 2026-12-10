import Submission.OneSideExcellent713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Ordinary five-slot peaks and a finite witness of nondegeneracy. -/
namespace Erdos713.OneSide
open Erdos713 SimpleGraph Finset Polarity

variable {V : Type*} (B : SimpleGraph V) (t : ℕ)
instance [DecidableRel B.Adj] : DecidableRel (blow B t).Adj := fun x y => inferInstanceAs (Decidable (B.Adj x.1 y.1))

theorem degree_blow [Fintype V] [DecidableRel B.Adj] (v : V × Fin t) :
    (blow B t).degree v = B.degree v.1 * t := by
  classical
  have hn : (blow B t).neighborFinset v = B.neighborFinset v.1 ×ˢ (univ : Finset (Fin t)) := by
    ext x
    simp only [mem_product,mem_univ,and_true,mem_neighborFinset]
    rfl
  rw [←card_neighborFinset_eq_degree,hn,card_product,card_neighborFinset_eq_degree,card_univ,Fintype.card_fin]

theorem edges_blow [Fintype V] [DecidableRel B.Adj] :
    (blow B t).edgeFinset.card = t^2 * B.edgeFinset.card := by
  have hs := (blow B t).sum_degrees_eq_twice_card_edges
  simp_rw [degree_blow] at hs
  rw [Fintype.sum_prod_type] at hs
  change (∑ v : V, ∑ _i : Fin t, B.degree v * t) = _ at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [←mul_sum,←sum_mul] at hs
  rw [B.sum_degrees_eq_twice_card_edges] at hs
  nlinarith only [hs]

/-- The actual one-pattern extremal number on actual dyadic blowup orders. -/
theorem even_lower (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {q : ℕ} (hq : Fintype.card K = q) :
    25 * (q^2 * (q-1)) ≤ 2 * extremalNumber (5*q^2) F := by
  classical
  have he := card_edgeFinset_le_extremalNumber (free_even K)
  rw [edges_blow,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,hq,←pow_two,mul_comm _ 5] at he
  have hp := polarity_edges K hq
  nlinarith only [he, Nat.mul_le_mul_left 25 hp]

theorem peaked_orders (j : ℕ) (hj : 0 < j) :
    25 * ((2^j)^2 * (2^j-1)) ≤ 2 * extremalNumber (5*(2^j)^2) F := by
  let : Fintype (GaloisField 2 j) := Fintype.ofFinite _
  exact even_lower (GaloisField 2 j) (by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 j hj.ne')

private theorem two_of_wedge [Fintype V] [DecidableRel B.Adj]
    {v x y : V} (hxy : x ≠ y) (hx : B.Adj v x) (hy : B.Adj v y) : 2 ≤ B.edgeFinset.card := by
  classical
  have sub : ({x,y} : Finset V) ⊆ B.neighborFinset v := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact (B.mem_neighborFinset _ _).2 hx
    · simp only [mem_singleton] at h; subst z; exact (B.mem_neighborFinset _ _).2 hy
  have hc := card_le_card sub
  rw [card_pair hxy,card_neighborFinset_eq_degree] at hc
  exact hc.trans (B.degree_le_card_edgeFinset _)

/-- This finite bipartite witness is within the nondegenerate target class. -/
theorem two_edges : 2 ≤ F.edgeFinset.card := by
  let p : P := .inl .o
  let s : Spoke := (p,0)
  exact two_of_wedge F (v:=.root p none) (x:=.gadget s .x) (y:=.gadget s .y) (by simp)
    (Or.inl ⟨rfl,Or.inl rfl,Or.inl rfl⟩) (Or.inl ⟨rfl,Or.inl rfl,Or.inr rfl⟩)

end Erdos713.OneSide
