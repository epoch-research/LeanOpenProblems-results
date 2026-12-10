import Submission.ESDefs

/-!
# Removing a leaf from a graph homomorphism sum

A homomorphism out of a graph with leaf `z` is determined by its restriction and the
image of `z`, which is any neighbour of the image of its parent. We record the
resulting factorization for arbitrary vertex weights, along with the degree changes.
-/

namespace Erdos548.ES.TreeAux

open SimpleGraph
open scoped BigOperators Classical
noncomputable section

variable {V W R : Type}

abbrev away (z : V) : Set V := {z}ᶜ
abbrev del (T : SimpleGraph V) (z : V) := T.induce (away z)

/-- `p` is the unique neighbour of `z`. It belongs to the remaining vertex set. -/
def Parent (T : SimpleGraph V) (z : V) (p : away z) : Prop :=
  ∀ v, T.Adj z v ↔ v = p.val

variable {T : SimpleGraph V} {G : SimpleGraph W} {z : V} {p : away z}

lemma Parent.adj (hp : Parent T z p) : T.Adj z p := (hp _).2 rfl

lemma exists_parent [Fintype V] (hz : T.degree z = 1) : ∃ p : away z, Parent T z p := by
  obtain ⟨p, h, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
  exact ⟨⟨p, h.ne.symm⟩, fun v => ⟨hu v, fun h' => h' ▸ h⟩⟩

scoped instance homFintype (T : SimpleGraph V) (G : SimpleGraph W) [Fintype V] [Fintype W] :
    Fintype (T →g G) := Fintype.ofFinite _

private def restrictHom (z : V) (f : T →g G) : del T z →g G where
  toFun v := f v.val
  map_rel' h := f.map_rel' h

private def extendFun (z : V) (f : away z → W) (b : W) (v : V) : W :=
  if h : v = z then b else f ⟨v, h⟩

private lemma extend_at_leaf (f : away z → W) (b : W) : extendFun z f b z = b := by
  simp [extendFun]

private lemma extend_off_leaf (f : away z → W) (b : W) (v : away z) :
    extendFun z f b v.val = f v := by
  simp [extendFun, show v.val ≠ z from v.property]

private def extendHom (hp : Parent T z p) (f : del T z →g G) (b : G.neighborSet (f p)) :
    T →g G where
  toFun := extendFun z f b
  map_rel' := by
    intro x y hxy
    have hb : G.Adj (f p) b := b.property
    by_cases hx : x = z
    · subst x
      rw [(hp y).1 hxy, extend_at_leaf, extend_off_leaf]
      exact hb.symm
    by_cases hy : y = z
    · subst y
      rw [(hp x).1 hxy.symm, extend_off_leaf, extend_at_leaf]
      exact hb
    · rw [show extendFun z f b x = f ⟨x, hx⟩ from extend_off_leaf _ _ ⟨x, hx⟩,
          show extendFun z f b y = f ⟨y, hy⟩ from extend_off_leaf _ _ ⟨y, hy⟩]
      exact f.map_rel' (show (del T z).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)

/-- Restriction to the surviving vertices, together with the image of the leaf. -/
private def leafEquiv (G : SimpleGraph W) (hp : Parent T z p) :
    (T →g G) ≃ (Σ f : del T z →g G, G.neighborSet (f p)) where
  toFun f := ⟨restrictHom z f, ⟨f z, f.map_rel' hp.adj.symm⟩⟩
  invFun fb := extendHom hp fb.1 fb.2
  left_inv f := by
    apply RelHom.ext
    intro v
    change extendFun z (fun x => f x.val) (f z) v = f v
    by_cases h : v = z <;> simp [extendFun, h]
  right_inv fb := by
    rcases fb with ⟨f, b⟩
    refine Sigma.subtype_ext (RelHom.ext fun v => ?_) ?_
    · exact extend_off_leaf _ _ v
    · exact extend_at_leaf _ _

variable [Fintype V] [Fintype W] [CommSemiring R]

private lemma sum_neighbors (G : SimpleGraph W) (X : W → R) (a : W) :
    ∑ b : G.neighborSet a, X b = N G X a := by
  unfold N
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) _).symm

/-- A vertex-weighted homomorphism sum with a leaf removed. -/
lemma part_leaf (G : SimpleGraph W) (hp : Parent T z p) (w : V → W → R) :
    part T G w = ∑ f : del T z →g G,
      (∏ v : away z, w v (f v)) * N G (w z) (f p) := by
  let term := fun fb : (Σ f : del T z →g G, G.neighborSet (f p)) =>
    (∏ v : away z, w v (fb.1 v)) * w z fb.2
  calc
    part T G w = ∑ fb, term fb := by
      apply Fintype.sum_equiv (leafEquiv G hp)
      intro f
      change (∏ v, w v (f v)) = (∏ v : away z, w v (f v.val)) * w z (f z)
      rw [mul_comm]
      exact Fintype.prod_eq_mul_prod_subtype_ne _ z
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro f _
      dsimp only [term]
      rw [← Finset.mul_sum, sum_neighbors]

lemma card_away (z : V) : Fintype.card (away z) = Fintype.card V - 1 := by
  rw [← Set.toFinset_card]
  simp [away, Finset.card_compl]

lemma tree_del (hT : T.IsTree) (hz : T.degree z = 1) : (del T z).IsTree :=
  ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hz, hT.isAcyclic.induce _⟩

/-- The parent loses exactly one neighbour. -/
lemma Parent.degree_at (hp : Parent T z p) : T.degree p.val = (del T z).degree p + 1 := by
  have h : ((del T z).neighborFinset p).map (.subtype (· ∈ away z)) =
      (T.neighborFinset p.val).erase z := by
    rw [map_neighborFinset_induce]
    ext x
    simp [away, and_comm]
  have hc := congrArg Finset.card h
  simp only [Finset.card_map, card_neighborFinset_eq_degree] at hc
  rw [hc]
  exact (Finset.card_erase_add_one ((T.mem_neighborFinset _ _).mpr hp.adj.symm)).symm

/-- Every other surviving vertex has unchanged degree. -/
lemma Parent.degree_off (hp : Parent T z p) (v : away z) (hv : v ≠ p) :
    T.degree v.val = (del T z).degree v := by
  symm
  apply degree_induce_of_neighborSet_subset
  intro x hx
  change x ≠ z
  rintro rfl
  exact hv (Subtype.ext ((hp _).1 (T.adj_symm hx)))

/-- On a singleton, a homomorphism is just the choice of its image. -/
def singletonHomEquiv [Subsingleton V] (T : SimpleGraph V) (G : SimpleGraph W) (r : V) :
    (T →g G) ≃ W where
  toFun f := f r
  invFun b := ⟨fun _ => b, fun {x y} h => (h.ne (Subsingleton.elim x y)).elim⟩
  left_inv _ := RelHom.ext fun x => congrArg _ (Subsingleton.elim r x)
  right_inv _ := rfl

lemma part_singleton [Subsingleton V] (T : SimpleGraph V) (G : SimpleGraph W) (r : V)
    (w : V → W → R) : part T G w = ∑ a, w r a := by
  apply Fintype.sum_equiv (singletonHomEquiv T G r)
  intro f
  exact Fintype.prod_subsingleton _ r

end
end Erdos548.ES.TreeAux
