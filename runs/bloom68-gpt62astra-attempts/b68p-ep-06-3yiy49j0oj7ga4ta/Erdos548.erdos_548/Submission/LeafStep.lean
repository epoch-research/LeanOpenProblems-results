import Submission.Core

/-! # Removing a leaf in a homomorphism sum -/

namespace ES548
open Finset SimpleGraph
noncomputable section
variable {W V R : Type*} [Fintype W] [Fintype V] [CommSemiring R]

abbrev Away (l : W) := ↥(({l} : Set W)ᶜ)

abbrev pruned (T : SimpleGraph W) (l : W) : SimpleGraph (Away l) := T.induce ({l} : Set W)ᶜ

open scoped Classical in
theorem degree_prune (T : SimpleGraph W) (l : W) (p : Away l)
    (hu : ∀ w, T.Adj l w ↔ w = (p : W)) (v : Away l) :
    T.degree (v : W) = (pruned T l).degree v + (if v = p then 1 else 0) := by
  classical
  have hdeg : (pruned T l).degree v = ((T.neighborFinset v).erase l).card := by
    rw [degree, ← card_map (Function.Embedding.subtype (· ∈ ({l} : Set W)ᶜ)),
      map_neighborFinset_induce]
    congr 1
    ext w
    simp [and_comm]
  have hmem : l ∈ T.neighborFinset v ↔ v = p := by
    rw [mem_neighborFinset, T.adj_comm, hu, Subtype.ext_iff]
  rw [hdeg, degree]
  split_ifs with h
  · exact (card_erase_add_one (hmem.mpr h)).symm
  · simp [erase_eq_of_notMem (fun hl => h (hmem.mp hl))]

/-- Extend a homomorphism on the pruned graph by sending the leaf to `y`. -/
private def extendLeaf {T : SimpleGraph W} {G : SimpleGraph V} {l : W} {p : Away l}
    (hu : ∀ w, T.Adj l w ↔ w = (p : W)) (f : pruned T l →g G)
    (y : G.neighborSet (f p)) : T →g G := by
  classical
  refine ⟨fun w => if hw : w = l then (y : V) else f ⟨w, hw⟩, ?_⟩
  intro v w hvw
  have hp : (p : W) ≠ l := p.property
  by_cases hv : v = l
  · subst v
    obtain rfl := (hu w).mp hvw
    simp only [dif_neg hp]
    exact Adj.symm y.property
  · by_cases hw : w = l
    · subst w
      obtain rfl := (hu v).mp hvw.symm
      simp only [dif_neg hp]
      exact y.property
    · simp only [dif_neg hv, dif_neg hw]
      exact f.map_adj (show (pruned T l).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw)

/-- Restrict to the complement of the leaf, recording its image as a neighbor of `f p`. -/
private def leafHomEquiv {T : SimpleGraph W} (G : SimpleGraph V) {l : W} {p : Away l}
    (hu : ∀ w, T.Adj l w ↔ w = (p : W)) :
    (T →g G) ≃ Σ f : pruned T l →g G, G.neighborSet (f p) where
  toFun F := ⟨⟨fun v => F (v : W), fun h => F.map_adj h⟩,
    ⟨F l, F.map_adj ((hu p).mpr rfl).symm⟩⟩
  invFun q := extendLeaf hu q.1 q.2
  left_inv F := by
    ext w
    by_cases hw : w = l <;> simp [extendLeaf, hw]
  right_inv := by
    rintro ⟨f, y⟩
    apply Sigma.subtype_ext
    · ext v
      exact dif_neg (show (v : W) ≠ l from v.property)
    · exact dif_pos rfl

open scoped Classical in
theorem leaf_sum (T : SimpleGraph W) (G : SimpleGraph V) (l : W) (p : Away l)
    (hu : ∀ w, T.Adj l w ↔ w = (p : W)) (X B : V → R) (b : W → ℕ) (hl : b l = 0) :
    homPoly T G X B b = ∑ f : pruned T l →g G,
      term X B (fun v : Away l => b (v : W)) f * nbr G X (f p) := by
  classical
  calc
    homPoly T G X B b = ∑ q : (Σ f : pruned T l →g G, G.neighborSet (f p)),
        term X B (fun v : Away l => b (v : W)) q.1 * X (q.2 : V) := by
      unfold homPoly
      apply Fintype.sum_equiv (leafHomEquiv G hu)
      intro F
      change term X B b F = term X B (fun v : Away l => b (v : W)) (fun v => F (v : W)) * X (F l)
      unfold term
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ l, hl, pow_zero, mul_one, mul_comm]
      congr 1
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [nbr, mul_sum]

end
end ES548
