import Submission.StationaryTreeLaw

/-!
# Exact connected-subtree marginals

A proper connected induced subtree of a finite tree misses a leaf. The proof
uses only the degree-sum formula and the edge count of Mathlib trees. Repeated
leaf integration then gives exact marginals, first for graph embeddings and
then for ordinary (not a priori induced) injective graph homomorphisms.
-/

noncomputable section

open scoped Classical

namespace Erdos571.StationaryTree

open Finset SimpleGraph

universe u a

variable {W : Type u} {A : Type a} {V : Type*}

lemma degree_induce_le [Fintype W] (T : SimpleGraph W) (s : Set W) (v : s) :
    (T.induce s).degree v ≤ T.degree v.val := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective
    (fun x : (T.induce s).neighborSet v => (⟨x.val.val, x.property⟩ : T.neighborSet v.val))
    (fun x y h => by simpa only [Subtype.ext_iff] using h)

lemma degree_induce_lt_of_neighbor_outside [Fintype W] (T : SimpleGraph W)
    (s : Set W) (v : s) {w : W} (hvw : T.Adj v.val w) (hw : w ∉ s) :
    (T.induce s).degree v < T.degree v.val := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_lt_of_injective_of_notMem
    (fun x : (T.induce s).neighborSet v => (⟨x.val.val, x.property⟩ : T.neighborSet v.val))
    (fun x y h => by simpa only [Subtype.ext_iff] using h) (b := ⟨w, hvw⟩)
  rintro ⟨x, hx⟩
  have heq : x.val.val = w := congrArg (fun z : T.neighborSet v.val => z.val) hx
  exact hw (heq ▸ x.val.property)

/-- A proper connected subtree misses a leaf of the ambient tree. -/
lemma exists_leaf_outside [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (s : Set W) (hs : (T.induce s).Connected) (hproper : s ≠ Set.univ) :
    ∃ v p, v ∉ s ∧ Leaf T v p := by
  let u : s := Classical.choice hs.nonempty
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem s).mp hproper
  obtain ⟨walk⟩ := hT.connected u.val w
  obtain ⟨dart, _, hstart, hend⟩ := walk.exists_boundary_dart s u.property hw
  have hstrict : (∑ v : s, (T.induce s).degree v) < ∑ v : s, T.degree v.val := by
    apply Finset.sum_lt_sum (fun v _ => degree_induce_le T s v)
    exact ⟨⟨dart.fst, hstart⟩, Finset.mem_univ _,
      degree_induce_lt_of_neighbor_outside T s _ dart.adj hend⟩
  have hsTree : (T.induce s).IsTree := ⟨hs, hT.isAcyclic.induce s⟩
  have htotal := T.sum_degrees_eq_twice_card_edges
  have hinside := (T.induce s).sum_degrees_eq_twice_card_edges
  have htotalCard := hT.card_edgeFinset
  have hinsideCard := hsTree.card_edgeFinset
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun v : W => v ∈ s) (fun v => T.degree v)
  have hcard : Fintype.card s + Fintype.card {v : W // v ∉ s} = Fintype.card W := by
    simpa using Fintype.sum_subtype_add_sum_subtype (fun v : W => v ∈ s) (fun _ => (1 : ℕ))
  by_contra hnone
  have htwo (v : {v : W // v ∉ s}) : 2 ≤ T.degree v.val := by
    have hne : v.val ≠ u.val := fun he => v.property (he ▸ u.property)
    have hpos := (hT.connected v.val u.val).degree_pos_left hne
    by_contra hlt
    have hd : T.degree v.val = 1 := by omega
    obtain ⟨p, hp, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd
    exact hnone ⟨v.val, p, v.property, fun x => ⟨hu x, fun hx => hx ▸ hp⟩⟩
  have houtside : 2 * Fintype.card {v : W // v ∉ s} ≤
      ∑ v : {v : W // v ∉ s}, T.degree v.val := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum
      (s := (Finset.univ : Finset {v : W // v ∉ s})) (fun v _ => htwo v)
  have hsplit' : (∑ v : s, T.degree v.val) +
      (∑ v : {v : W // v ∉ s}, T.degree v.val) = ∑ v : W, T.degree v := by
    exact hsplit
  omega

/-- An injective homomorphism from a connected graph into a forest is induced. -/
def embeddingOfCopy {S : SimpleGraph A} {T : SimpleGraph W}
    (hS : S.Connected) (hT : T.IsAcyclic) (e : Copy S T) : S ↪g T := by
  have hle : S ≤ T.comap e := fun _ _ hab => e.toHom.map_rel hab
  have htree : (T.comap e).IsTree := ⟨hS.mono hle, hT.of_comap e.toEmbedding⟩
  have heq : S = T.comap e := (SimpleGraph.isTree_iff_minimal_connected.mp htree).eq_of_le hS hle
  exact {
    toEmbedding := e.toEmbedding
    map_rel_iff' := by
      intro a b
      exact Iff.of_eq (congrArg (fun H : SimpleGraph A => H.Adj a b) heq).symm }

@[simp] lemma embeddingOfCopy_apply {S : SimpleGraph A} {T : SimpleGraph W}
    (hS : S.Connected) (hT : T.IsAcyclic) (e : Copy S T) (a : A) :
    embeddingOfCopy hS hT e a = e a := rfl

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma degree_iso [Fintype A] [Fintype W] {S : SimpleGraph A} {T : SimpleGraph W}
    (e : S ≃g T) (a : A) : S.degree a = T.degree (e a) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.mapNeighborSet a)

/-- Relabeling source vertices does not change a weight. -/
lemma weight_comp_iso [Fintype A] [Fintype W] {S : SimpleGraph A} {T : SimpleGraph W}
    (e : S ≃g T) (φ : W → V) : weight G S (φ ∘ e) = weight G T φ := by
  have hh : IsHom G S (φ ∘ e) ↔ IsHom G T φ := by
    constructor
    · intro hf a b hab
      simpa using hf (e.symm.map_rel_iff.mpr hab)
    · intro hf a b hab
      exact hf (e.map_rel_iff.mpr hab)
  have hp : degreeProduct G S (φ ∘ e) = degreeProduct G T φ := by
    unfold degreeProduct
    simp_rw [Function.comp_apply, degree_iso e]
    exact e.toEquiv.prod_comp (fun w =>
      (G.degree (φ w) : ℝ) ^ (1 - (T.degree w : ℤ)))
  simp only [weight, hh, hp]

lemma sum_weight_comp_iso [Fintype A] [Fintype W] {S : SimpleGraph A} {T : SimpleGraph W}
    (e : S ≃g T) (F : (A → V) → ℝ) :
    ∑ φ : W → V, weight G T φ * F (φ ∘ e) = ∑ ψ : A → V, weight G S ψ * F ψ := by
  apply Fintype.sum_equiv (e.toEquiv.symm.arrowCongr (Equiv.refl V))
  intro φ
  change weight G T φ * F (φ ∘ e) = weight G S (φ ∘ e) * F (φ ∘ e)
  rw [weight_comp_iso G e]

/-- The complete marginal identity for any connected embedded subtree,
stated for arbitrary observables rather than only point events. -/
theorem sum_weight_subtree (hG : ∀ v, 0 < G.degree v)
    [Fintype A] [Fintype W] {S : SimpleGraph A} {T : SimpleGraph W}
    (hS : S.Connected) (hT : T.IsTree) (e : S ↪g T) (F : (A → V) → ℝ) :
    ∑ φ : W → V, weight G T φ * F (φ ∘ e) = ∑ ψ : A → V, weight G S ψ * F ψ := by
  suffices ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (T : SimpleGraph W),
      Fintype.card W = n → T.IsTree → ∀ e : S ↪g T,
      ∑ φ : W → V, weight G T φ * F (φ ∘ e) = ∑ ψ : A → V, weight G S ψ * F ψ from
    this _ W T rfl hT e
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ T hn hT e
    by_cases hsurj : Function.Surjective e
    · let ei : S ≃g T := {
        toEquiv := Equiv.ofBijective e ⟨e.injective, hsurj⟩
        map_rel_iff' := e.map_rel_iff }
      exact sum_weight_comp_iso G ei F
    · have hrange : (T.induce (Set.range e)).Connected := e.isoInduceRange.connected_iff.mp hS
      have hproper : Set.range e ≠ Set.univ := fun he => hsurj (Set.range_eq_univ.mp he)
      obtain ⟨v, p, hv, hl⟩ := exists_leaf_outside hT (Set.range e) hrange hproper
      let e' : S ↪g prune T v := {
        toEmbedding := {
          toFun := fun a => ⟨e a, fun he => hv ⟨a, he⟩⟩
          inj' := fun a b he => e.injective (congrArg Subtype.val he) }
        map_rel_iff' := e.map_rel_iff }
      have hi := ih (Fintype.card (Without v))
        (by simpa only [← hn] using card_without_lt v) (Without v) (prune T v) rfl
        (hl.isTree_prune hT) e'
      calc
        _ = ∑ ψ : Without v → V, weight G (prune T v) ψ * F (ψ ∘ e') :=
          sum_weight_restrict_leaf G hG hl (fun ψ => F (ψ ∘ e'))
        _ = _ := by convert hi using 2; (ext ψ; simp)

/-- The marginal theorem for ordinary injective graph homomorphisms (copies).
No induced-embedding assumption is needed in a tree. -/
theorem sum_weight_subtree_copy (hG : ∀ v, 0 < G.degree v)
    [Fintype A] [Fintype W] {S : SimpleGraph A} {T : SimpleGraph W}
    (hS : S.Connected) (hT : T.IsTree) (e : Copy S T) (F : (A → V) → ℝ) :
    ∑ φ : W → V, weight G T φ * F (φ ∘ e) = ∑ ψ : A → V, weight G S ψ * F ψ :=
  sum_weight_subtree G hG hS hT (embeddingOfCopy hS hT.isAcyclic e) F

/-- Exact probability of every fixed assignment on a connected subtree. -/
theorem subtree_marginal (hG : ∀ v, 0 < G.degree v)
    [Fintype A] [Fintype W] {S : SimpleGraph A} {T : SimpleGraph W}
    (hS : S.Connected) (hT : T.IsTree) (e : Copy S T) (ψ : A → V) :
    (∑ φ : W → V, if φ ∘ e = ψ then weight G T φ else 0) = weight G S ψ := by
  have h := sum_weight_subtree_copy G hG hS hT e (fun η => if η = ψ then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h

/-- A direct induced-vertex-set form of the marginal identity. -/
theorem sum_weight_induce (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (s : Set W) (hs : (T.induce s).Connected)
    (F : (s → V) → ℝ) :
    ∑ φ : W → V, weight G T φ * F (fun v : s => φ v.val) =
      ∑ ψ : s → V, weight G (T.induce s) ψ * F ψ := by
  let e : Copy (T.induce s) T := ⟨⟨Subtype.val, fun {_ _} h => h⟩, Subtype.coe_injective⟩
  convert sum_weight_subtree_copy G hG hs hT e F using 2
  · rfl
  · ext ψ
    simp

end Erdos571.StationaryTree
