import Submission.E713.TransportMoment
import Submission.E713.TransportIncidence

/-! # Intersecting child certificates with a common parent pair -/
namespace E713.Pack.Transport
open Finset SimpleGraph Gadget Fan
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R K : ℕ}

def clash (G : SimpleGraph V) (E : Bottom G) (p p' : V × V) := ¬ Disjoint (E.parts G p) (E.parts G p')

noncomputable def clashes (G : SimpleGraph V) (E : Bottom G) (q : V × V) :=
  let C := children G E q
  (C ×ˢ C).filter fun t => clash G E t.1 t.2

private noncomputable def collisions (E : Bottom G) :=
  (E.rel ×ˢ E.rel).filter fun t => clash G E t.1 t.2

/-- First ignore parents entirely: charge a collision to a shared label. -/
private theorem collision_count (win : Window G R K) {E : Bottom G} (load : E.Loaded G R K) :
    (collisions E).card ≤ (K*R^3)^2 := by
  classical
  let U (z : V) := E.rel.filter fun p => z ∈ E.parts G p
  have sub : collisions E ⊆ univ.biUnion (fun z => U z ×ˢ U z) := by
    intro t ht; obtain ⟨hm,hn⟩ := mem_filter.mp ht
    obtain ⟨z,h₁,h₂⟩ := not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨z,mem_univ _,mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hm).1,h₁⟩,
      mem_filter.mpr ⟨(mem_product.mp hm).2,h₂⟩⟩⟩
  calc
    _ ≤ ∑ z, (U z ×ˢ U z).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ : V, (K*R^2)^2 := sum_le_sum fun z _ => by
      rw [card_product,sq]; exact Nat.mul_le_mul (load.global z) (load.global z)
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Nat.cast_id]; nlinarith only [Nat.mul_le_mul_right ((K*R^2)^2) win.card_le]

private noncomputable def weight (G : SimpleGraph V) (t : (V × V) × (V × V)) :=
  w G t.1.1 t.2.1 * w G t.1.2 t.2.2

private theorem multiplicity (E : Bottom G) : (∑ q, (clashes G E q).card) =
    ∑ t ∈ collisions E, weight G t := by
  classical
  let r := fun (q : V × V) (t : (V × V) × (V × V)) => holds G q t.1 ∧ holds G q t.2
  have eqn (q : V × V) : clashes G E q = (collisions E).filter (r q) := by
    ext t; unfold clashes collisions; simp only [mem_filter,mem_product,children]; dsimp only [r,holds]; tauto
  have par (t : (V × V) × (V × V)) : (univ.filter fun q => r q t) =
      common G t.1.1 t.2.1 ×ˢ common G t.1.2 t.2.2 := by
    ext q; rw [mem_filter,mem_product]; simp only [r,holds,mem_univ,true_and,mem_common,adj_comm (v := q.1),adj_comm (v := q.2)]; tauto
  calc
    _ = ∑ t ∈ collisions E, (univ.filter fun q => r q t).card := by
      simp_rw [eqn]; exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ = _ := sum_congr rfl fun t _ => by rw [par,card_product]; rfl

private theorem sq_weight (G : SimpleGraph V) : (∑ t, (weight G t)^2) = (moment G)^2 := by
  let m := fun p : V × V => (w G p.1 p.2)^2
  have he : (∑ p, m p) = moment G := Fintype.sum_prod_type m
  calc
    _ = ∑ t : (V × V) × (V × V), m t.1 * m t.2 := by
      simp only [weight,mul_pow]
      exact (Equiv.prodProdProdComm V V V V).sum_comp (fun t => m t.1*m t.2)
    _ = (∑ p, m p) * ∑ p, m p := (Fintype.sum_prod_type _).trans (sum_mul_sum ..).symm
    _ = _ := by rw [he,sq]

/-- Cauchy--Schwarz on intersecting *ordered* pairs; after squaring the
weight the unrestricted sum factors into two copies of the full moment. -/
theorem clash_sum (win : Window G R K) {E : Bottom G} (load : E.Loaded G R K) :
    (∑ q, (clashes G E q).card) ≤ (K*R^3)*moment G := by
  rw [multiplicity]
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  rw [mul_pow]
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul (collision_count win load) ?_)
  exact (sum_le_sum_of_subset (subset_univ (collisions E))).trans_eq (sq_weight G)

end E713.Pack.Transport
