import Submission.LeafStep

/-! # Bounding weighted homomorphism sums on trees

The leaf balance is an equality in the semiring. Applying the additive map to `ℕ`
lets us discard a residual term for a rooted tree, or charge it to a rooted tree
when growing an unrooted one.
-/

namespace ES548
open Finset SimpleGraph
noncomputable section

variable {W V R : Type*} [Fintype W] [Fintype V] [CommSemiring R]

open scoped Classical in
private theorem card_away (l : W) : Fintype.card (Away l) = Fintype.card W - 1 := by
  rw [Fintype.card_compl_set]
  simp

open scoped Classical in
private theorem exists_leaf_ne (T : SimpleGraph W) (hT : T.IsTree) [Nontrivial W] (r : W) :
    ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  by_cases h : u = r
  · exact ⟨v, fun h' => huv (h.trans h'.symm), hv⟩
  · exact ⟨u, h, hu⟩

open scoped Classical in
private theorem exists_parent (T : SimpleGraph W) (l : W) (hl : T.degree l = 1) :
    ∃ p : Away l, ∀ w, T.Adj l w ↔ w = (p : W) := by
  obtain ⟨q, hq, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  refine ⟨⟨q, hq.ne.symm⟩, fun w => ⟨huniq w, ?_⟩⟩
  rintro rfl
  exact hq

open scoped Classical in
private theorem pruned_tree (T : SimpleGraph W) (hT : T.IsTree) (l : W) (hl : T.degree l = 1) :
    (pruned T l).IsTree :=
  ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩

omit [Fintype V] in
/-- Incrementing the exponent at the parent gives exactly one additional factor. -/
private theorem term_inc [DecidableEq W] (X B : V → R) (a : W → ℕ) (f : W → V) (p : W) :
    term X B (fun v => a v + (if v = p then 1 else 0)) f = term X B a f * B (f p) := by
  simp only [term, pow_add, ← mul_assoc]
  rw [prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem p (mem_univ p) (by intro v _ hv; simp [hv])]
  simp

open scoped Classical in
/-- Leaf extension and the unused `B` term exactly exhaust the old mass. -/
private theorem leaf_balance (T : SimpleGraph W) (G : SimpleGraph V) (X B : V → R) (A : R)
    (hAB : ∀ x, A * B x * nbr G X x + B x = A) (l : W) (p : Away l)
    (hu : ∀ w, T.Adj l w ↔ w = (p : W)) (b : W → ℕ) (a : Away l → ℕ) (hl : b l = 0)
    (hb : ∀ v : Away l, b (v : W) = a v + (if v = p then 1 else 0)) :
    A * homPoly T G X B b + (∑ f : pruned T l →g G, term X B a f * B (f p)) =
      A * homPoly (pruned T l) G X B a := by
  have hterm (f : pruned T l →g G) :
      term X B (fun v : Away l => b (v : W)) f = term X B a f * B (f p) := by
    rw [funext hb]
    exact term_inc X B a f p
  rw [leaf_sum T G l p hu X B b hl]
  simp_rw [hterm]
  simp only [homPoly, mul_sum, ← sum_add_distrib]
  apply sum_congr (by ext; simp)
  intro f _
  calc
    _ = term X B a f * (A * B (f p) * nbr G X (f p) + B (f p)) := by ring
    _ = _ := by rw [hAB, mul_comm]

-- Use the same local degree computation on both sides when the source is a subtype.
private theorem rootExp_eq (T : SimpleGraph W) (r v : W) [Fintype (T.neighborSet v)]
    [DecidableEq W] : rootExp T r v = T.degree v - (if v = r then 0 else 1) := by
  unfold rootExp
  by_cases h : v = r <;> simp [h] <;> congr! 2

private theorem expn_eq (T : SimpleGraph W) (v : W) [Fintype (T.neighborSet v)] :
    expn T v = T.degree v - 1 := by
  unfold expn
  congr! 2

open scoped Classical in
private theorem rootExp_prune (T : SimpleGraph W) (l : W) (p r : Away l)
    (hu : ∀ w, T.Adj l w ↔ w = (p : W)) (hS : (pruned T l).IsTree) (v : Away l) :
    rootExp T (r : W) (v : W) = rootExp (pruned T l) r v + (if v = p then 1 else 0) := by
  rw [rootExp_eq, rootExp_eq, degree_prune T l p hu v]
  simp only [Subtype.coe_inj]
  by_cases hv : v = p
  · subst v
    by_cases hpr : p = r
    · simp [hpr]
    · let := nontrivial_of_ne p r hpr
      have hpos := hS.preconnected.degree_pos_of_nontrivial p
      simp [hpr]
      omega
  · simp [hv]

/-- Evaluation at the sole vertex identifies singleton-source maps with host vertices. -/
private def singletonHomEquiv [Subsingleton W] (T : SimpleGraph W) (G : SimpleGraph V) (r : W) :
    (T →g G) ≃ V where
  toFun f := f r
  invFun x := ⟨fun _ => x, fun h => False.elim (h.ne (Subsingleton.elim _ _))⟩
  left_inv f := by
    ext u
    exact congrArg f (Subsingleton.elim r u)
  right_inv _ := rfl

private theorem singleton_root_sum [Subsingleton W] (T : SimpleGraph W) (G : SimpleGraph V)
    [Fintype (T →g G)] (X B : V → R) (r : W) (c : V → R) :
    (∑ f : T →g G, term X B (rootExp T r) f * c (f r)) = ∑ x, X x * c x := by
  apply Fintype.sum_equiv (singletonHomEquiv T G r)
  intro f
  change term X B (rootExp T r) f * c (f r) = X (f r) * c (f r)
  rw [term, Fintype.prod_subsingleton _ r]
  simp [rootExp]

open scoped Classical in
/-- Rooted mass only decreases under leaf extension. -/
private theorem rooted_bound (T : SimpleGraph W) (G : SimpleGraph V) (X B : V → R) (A : R)
    (Φ : R →+ ℕ) (hAB : ∀ x, A * B x * nbr G X x + B x = A) (hT : T.IsTree) (r : W) :
    Φ (A * homPoly T G X B (rootExp T r)) ≤ Φ (A * ∑ x, X x) := by
  induction hn : Fintype.card W using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases hs : Fintype.card W ≤ 1
    · let := Fintype.card_le_one_iff_subsingleton.mp hs
      have heq : homPoly T G X B (rootExp T r) = ∑ x, X x := by
        simpa [homPoly] using singleton_root_sum T G X B r (fun _ => 1)
      rw [heq]
    · let := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge hs)
      obtain ⟨l, hlr, hl⟩ := exists_leaf_ne T hT r
      obtain ⟨p, hu⟩ := exists_parent T l hl
      let r' : Away l := ⟨r, hlr.symm⟩
      have hS := pruned_tree T hT l hl
      have hbal := leaf_balance T G X B A hAB l p hu (rootExp T r) (rootExp (pruned T l) r')
        (by simp [rootExp, hlr, hl]) (rootExp_prune T l p r' hu hS)
      have hmap := congrArg Φ hbal
      rw [map_add] at hmap
      have hlt : Fintype.card (Away l) < n := by rw [card_away]; omega
      apply le_trans ?_ (ih _ hlt (pruned T l) hS r' rfl)
      omega

open scoped Classical in
/-- The restriction of the unrooted exponents is rooted at the attachment point. -/
private theorem expn_prune (T : SimpleGraph W) (l : W) (p : Away l)
    (hu : ∀ w, T.Adj l w ↔ w = (p : W)) (v : Away l) :
    expn T (v : W) = rootExp (pruned T l) p v := by
  rw [expn_eq, rootExp_eq, degree_prune T l p hu v]
  by_cases hv : v = p <;> simp [hv]

private theorem rootExp_inc [DecidableEq W] [Nontrivial W] (T : SimpleGraph W) (hT : T.IsTree)
    (p v : W) : rootExp T p v = expn T v + (if v = p then 1 else 0) := by
  classical
  rw [rootExp_eq, expn_eq]
  by_cases hv : v = p
  · subst v
    have hpos := hT.preconnected.degree_pos_of_nontrivial p
    simp
    omega
  · simp [hv]

open scoped Classical in
/-- On two vertices, extending the map from the sole remaining vertex gives the edge sum. -/
private theorem homPoly_edge (T : SimpleGraph W) (G : SimpleGraph V) (X B : V → R)
    (l : W) (p : Away l) [Subsingleton (Away l)] (hu : ∀ w, T.Adj l w ↔ w = (p : W))
    (hl : T.degree l = 1) : homPoly T G X B (expn T) = edgePoly G X := by
  rw [leaf_sum T G l p hu X B (expn T) (by simp [expn, hl]), funext (expn_prune T l p hu)]
  exact singleton_root_sum (pruned T l) G X B p (nbr G X)

open scoped Classical in
/-- With two outside factors of `A`, the exact loss is the rooted mass of the smaller tree. -/
private theorem unrooted_balance (T : SimpleGraph W) (G : SimpleGraph V) (X B : V → R)
    (A : R) (hAB : ∀ x, A * B x * nbr G X x + B x = A) (l : W) (p : Away l)
    [Nontrivial (Away l)] (hu : ∀ w, T.Adj l w ↔ w = (p : W)) (hl : T.degree l = 1)
    (hS : (pruned T l).IsTree) :
    A ^ 2 * homPoly T G X B (expn T) + A * homPoly (pruned T l) G X B (rootExp (pruned T l) p) =
      A ^ 2 * homPoly (pruned T l) G X B (expn (pruned T l)) := by
  let S := pruned T l
  have hroot := rootExp_inc S hS p
  have hbal := leaf_balance T G X B A hAB l p hu (expn T) (expn S) (by simp [expn, hl])
    (fun v => (expn_prune T l p hu v).trans (hroot v))
  have hres : (∑ f : pruned T l →g G, term X B (expn S) f * B (f p)) =
      homPoly S G X B (rootExp S p) := by
    rw [homPoly, funext hroot]
    apply sum_congr (by ext; simp)
    intro f _
    exact (term_inc X B (expn S) f p).symm
  rw [hres] at hbal
  simpa only [pow_two, mul_add, ← mul_assoc] using congrArg (A * ·) hbal

/-- Telescoping the unrooted leaf balance down to an edge costs at most one singleton
rooted mass for each vertex removed. -/
theorem tree_bound (T : SimpleGraph W) (G : SimpleGraph V) (X B : V → R) (A : R) (Φ : R →+ ℕ)
    (hAB : ∀ x, A * B x * nbr G X x + B x = A) (hT : T.IsTree) (h2 : 2 ≤ Fintype.card W) :
    Φ (A ^ 2 * edgePoly G X) ≤ Φ (A ^ 2 * homPoly T G X B (expn T)) +
      (Fintype.card W - 2) * Φ (A * ∑ x, X x) := by
  classical
  induction hn : Fintype.card W using Nat.strong_induction_on generalizing W with
  | h n ih =>
    let := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card W by omega)
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hu⟩ := exists_parent T l hl
    have hc := card_away l
    by_cases he : Fintype.card W = 2
    · let := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card (Away l) ≤ 1 by omega)
      rw [homPoly_edge T G X B l p hu hl]
      exact Nat.le_add_right _ _
    · have h2' : 2 ≤ Fintype.card (Away l) := by omega
      let := Fintype.one_lt_card_iff_nontrivial.mp h2'
      have hS := pruned_tree T hT l hl
      have hlt : Fintype.card (Away l) < n := by omega
      have hprev := ih _ hlt (pruned T l) hS h2' rfl
      have hmap := congrArg Φ (unrooted_balance T G X B A hAB l p hu hl hS)
      rw [map_add] at hmap
      have hroot := rooted_bound (pruned T l) G X B A Φ hAB hS p
      have hc' : n - 2 = (Fintype.card (Away l) - 2) + 1 := by omega
      rw [hc', Nat.add_mul, Nat.one_mul]
      omega

end
end ES548
