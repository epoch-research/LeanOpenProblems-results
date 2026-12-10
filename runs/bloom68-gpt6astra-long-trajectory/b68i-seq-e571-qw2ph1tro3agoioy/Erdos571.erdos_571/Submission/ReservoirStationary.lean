import Submission.ReservoirLaw
import Submission.ReservoirOrientation
import Submission.StationaryTreeProbability

/-!
# The reservoir block law is the actual stationary leaf-source law

For a genuine finite tree with leaf port `v` and neighbour `p`, retain the
*whole* assignment on `T-v` as the block state. Its conditional distribution
given `p=x` is the stationary weight divided by `pi x`. `leaf_jointWeight`
proves atom-by-atom that the uniform-edge/block law is twice the original
stationary tree weight, on the selected orientation, and zero off that
orientation. There is no conditioning on successful injectivity.
-/

noncomputable section
open scoped Classical

namespace Erdos571.Reservoir

open Finset SimpleGraph RootedPacking StationaryTree

variable {V W M U : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) (hG : ∀ x, 0 < G.degree x)
    {T : SimpleGraph W} (hT : T.IsTree) {v p : W} (hleaf : Leaf T v p)

/-- The full pruned source assignment conditional on the source anchor image.
Internal correlations are untouched, and zero-weight assignments are retained. -/
def leafBlockLaw : ConditionalBlockLaw V (Without v → V) where
  μ x ψ := (if ψ ⟨p, hleaf.ne.symm⟩ = x then weight G (prune T v) ψ else 0) / StationaryTree.pi G x
  nonneg x ψ := div_nonneg (by split_ifs; exact weight_nonneg G _ _; exact le_rfl)
    (pi_nonneg G x)
  total x := by
    rw [← Finset.sum_div, vertex_marginal G hG (hleaf.isTree_prune hT)]
    exact div_self (ne_of_gt (pi_pos G hG x))

theorem leafBlockLaw_support (x : V) (ψ : Without v → V)
    (h : 0 < (leafBlockLaw G hG hT hleaf).μ x ψ) : ψ ⟨p, hleaf.ne.symm⟩ = x := by
  by_contra hn
  simp [leafBlockLaw, hn] at h

include hG in
/-- Positive degrees in a nonempty host force a nonempty actual edge set. -/
theorem edges_ne_zero_of_positive : G.edgeFinset.card ≠ 0 := by
  intro he
  have hp := volume_pos G hG
  rw [volume_eq_twice_edges, he] at hp
  norm_num at hp

/-- Exact leaf disintegration, not a replacement or independent-output law.
One of the two directions of each host edge has been selected by `o`. -/
theorem leaf_jointWeight (o : EdgeOrientation G) (e : G.edgeSet) (ψ : Without v → V) :
    (leafBlockLaw G hG hT hleaf).jointWeight G o e ψ =
      if ψ ⟨p, hleaf.ne.symm⟩ = o.anchor e then
        2 * weight G T (extend v (o.port e) ψ) else 0 := by
  by_cases hs : ψ ⟨p, hleaf.ne.symm⟩ = o.anchor e
  · simp only [ConditionalBlockLaw.jointWeight, leafBlockLaw, if_pos hs]
    rw [weight_extend G hG hleaf, hs, transition_of_adj G (o.adj e),
      StationaryTree.pi, volume_eq_twice_edges]
    have hd : (G.degree (o.anchor e) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (hG _)
    have he : (G.edgeFinset.card : ℝ) ≠ 0 := by
      exact_mod_cast edges_ne_zero_of_positive G hG
    field_simp
  · simp [ConditionalBlockLaw.jointWeight, leafBlockLaw, hs]

/-- Every source event is measured by the actual oriented stationary atoms.
The orientation event is explicit; successful injectivity is not renormalized. -/
theorem leaf_eventMass (o : EdgeOrientation G) (E : (W → V) → Prop) :
    (leafBlockLaw G hG hT hleaf).eventMass G o
      (fun e ψ => E (extend v (o.port e) ψ)) =
      ∑ e : G.edgeSet, ∑ ψ : Without v → V,
        if ψ ⟨p, hleaf.ne.symm⟩ = o.anchor e ∧ E (extend v (o.port e) ψ)
        then 2 * weight G T (extend v (o.port e) ψ) else 0 := by
  unfold ConditionalBlockLaw.eventMass
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro ψ _
  rw [leaf_jointWeight G hG hT hleaf]
  by_cases h₁ : ψ ⟨p, hleaf.ne.symm⟩ = o.anchor e <;>
    by_cases h₂ : E (extend v (o.port e) ψ) <;> simp [h₁, h₂]

/-- Identification with the existing ordinary stationary source probability,
conditioned only on the chosen edge orientation (whose probability is `1/2`). -/
theorem leaf_eventMass_eq_prob (o : EdgeOrientation G) (E : (W → V) → Prop) :
    (leafBlockLaw G hG hT hleaf).eventMass G o
      (fun e ψ => E (extend v (o.port e) ψ)) =
      2 * prob G T (fun φ => o.Compatible (φ p) (φ v) ∧ E φ) := by
  rw [leaf_eventMass G hG hT hleaf, StationaryTree.prob, StationaryTree.eventMass,
    sum_assignments v, Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  let f (a : V) : ℝ := if E (extend v a ψ) then 2 * weight G T (extend v a ψ) else 0
  calc
    (∑ e : G.edgeSet, if ψ ⟨p, hleaf.ne.symm⟩ = o.anchor e ∧ E (extend v (o.port e) ψ)
        then 2 * weight G T (extend v (o.port e) ψ) else 0) =
        ∑ e : G.edgeSet, if o.anchor e = ψ ⟨p, hleaf.ne.symm⟩ then f (o.port e) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h₁ : o.anchor e = ψ ⟨p, hleaf.ne.symm⟩ <;>
        by_cases h₂ : E (extend v (o.port e) ψ) <;> simp [f, h₁, h₂, eq_comm]
    _ = ∑ a : V, if o.Compatible (ψ ⟨p, hleaf.ne.symm⟩) a then f a else 0 :=
      o.sum_ports _ f
    _ = 2 * ∑ a : V, if o.Compatible (extend v a ψ p) (extend v a ψ v) ∧
        E (extend v a ψ) then weight G T (extend v a ψ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [extend_other v a ψ ⟨p, hleaf.ne.symm⟩, extend_at]
      by_cases h₁ : o.Compatible (ψ ⟨p, hleaf.ne.symm⟩) a <;>
        by_cases h₂ : E (extend v a ψ) <;> simp [f, h₁, h₂]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      simp

include hG hT hleaf in
/-- Either recorded edge orientation has probability exactly one half under
the original stationary tree law. -/
theorem leaf_orientation_prob (o : EdgeOrientation G) :
    prob G T (fun φ => o.Compatible (φ p) (φ v)) = (1 / 2 : ℝ) := by
  have he := leaf_eventMass_eq_prob G hG hT hleaf o (fun _ => True)
  have hn := (leafBlockLaw G hG hT hleaf).sum_jointWeight G o
    (edges_ne_zero_of_positive G hG)
  simp only [ConditionalBlockLaw.eventMass, if_true] at he
  rw [hn] at he
  simp only [and_true] at he
  linarith

/-- In a specified bipartition the orientation event is just the anchor
colour, on the support of the stationary law. Thus this is precisely the
ordinary source law in that one orientation, not a new source distribution. -/
theorem leaf_eventMass_eq_bipartite_prob (side : V → Bool)
    (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) (E : (W → V) → Prop) :
    (leafBlockLaw G hG hT hleaf).eventMass G (EdgeOrientation.ofBipartition side hside)
      (fun e ψ => E (extend v ((EdgeOrientation.ofBipartition side hside).port e) ψ)) =
      2 * prob G T (fun φ => side (φ p) = true ∧ E φ) := by
  rw [leaf_eventMass_eq_prob G hG hT hleaf]
  congr 1
  unfold StationaryTree.prob StationaryTree.eventMass
  apply Finset.sum_congr rfl
  intro φ _
  dsimp only
  simp only [EdgeOrientation.compatible_ofBipartition_iff]
  by_cases hh : IsHom G T φ
  · have hadj : G.Adj (φ p) (φ v) := hh hleaf.adj.symm
    simp [hadj]
  · simp [weight_of_not_hom G hh]

/-- The injective-heavy event for any child pattern, sampled from the genuine
leaf-port source `T`. The output positions may be internal and of mixed colours. -/
def leafReservoirMass [Fintype M] (o : EdgeOrientation G)
    (H : SimpleGraph (Option M ⊕ U)) (Q : ℕ) (output : M → Without v) : ℝ :=
  (leafBlockLaw G hG hT hleaf).eventMass G o (fun e ψ =>
    Function.Injective (extend v (o.port e) ψ) ∧
      Ample H G (portRoots (o.port e) (fun m => ψ (output m))) Q)

/-- The heavy mass is exactly the ordinary source probability in the chosen
orientation, with its factor-two orientation normalization and no injectivity
normalization. -/
theorem leafReservoirMass_eq_prob [Fintype M] (o : EdgeOrientation G)
    (H : SimpleGraph (Option M ⊕ U)) (Q : ℕ) (output : M → Without v) :
    leafReservoirMass G hG hT hleaf o H Q output =
      2 * prob G T (fun φ => o.Compatible (φ p) (φ v) ∧ Function.Injective φ ∧
        Ample H G (portRoots (φ v) (fun m => φ (output m).val)) Q) := by
  have he := leaf_eventMass_eq_prob G hG hT hleaf o
    (fun φ => Function.Injective φ ∧
      Ample H G (portRoots (φ v) (fun m => φ (output m).val)) Q)
  simpa only [leafReservoirMass, extend_at, extend_other] using he

/-- A full connection from the existing stationary tree law to actual-edge
physical marking. The source need not be the child pattern. Distinct output
positions and their avoidance of the source anchor are the only source-output
conditions; graph/source colour compatibility is automatically enforced by
actual physical ampleness. -/
theorem stationary_leaf_marking [Fintype M] (o : EdgeOrientation G)
    (H : SimpleGraph (Option M ⊕ U)) {Q : ℕ} (hQ : 0 < Q)
    (output : M → Without v) (hout : Function.Injective output)
    (hanchor : ∀ m, (output m).val ≠ p) :
    ∃ (J : SimpleGraph V) (Rblock : V → M → V), J ≤ G ∧
      leafReservoirMass G hG hT hleaf o H Q output * G.edgeFinset.card /
        (2 : ℝ) ^ (Fintype.card M + 2) ≤ J.edgeFinset.card ∧
      ∀ e : G.edgeSet, J.Adj (o.anchor e) (o.port e) →
        Function.Injective (Rblock (o.anchor e)) ∧
        (∀ r, Rblock (o.anchor e) r ≠ o.anchor e) ∧
        (∀ r z, ¬ J.Adj (Rblock (o.anchor e) r) z) ∧
        Ample H G (portRoots (o.port e) (Rblock (o.anchor e))) Q := by
  apply (leafBlockLaw G hG hT hleaf).marking G o H hQ
    (edges_ne_zero_of_positive G hG) (fun _ ψ m => ψ (output m))
    (fun e ψ => Function.Injective (extend v (o.port e) ψ) ∧
      Ample H G (portRoots (o.port e) (fun m => ψ (output m))) Q)
  intro e ψ hμ hs
  have hpx := leafBlockLaw_support G hG hT hleaf (o.anchor e) ψ hμ
  refine ⟨?_, ?_, hs.2⟩
  · intro m n he
    apply hout
    apply Subtype.ext
    apply hs.1
    simpa only [extend_other] using he
  · intro m he
    apply hanchor m
    apply hs.1
    have hm := extend_other v (o.port e) ψ (output m)
    have hp := extend_other v (o.port e) ψ ⟨p, hleaf.ne.symm⟩
    exact hm.trans (he.trans (hpx.symm.trans hp.symm))
include hG hT hleaf in
/-- The literal bipartite mixed-root marking statement, with `δ` written as
its ordinary stationary injective-heavy source probability in one orientation.
Every incident anchor of colour `true` has one block valid at every retained
port; all its entries are isolated in the actual spanning subgraph. -/
theorem stationary_bipartite_marking [Fintype M] (side : V → Bool)
    (hside : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y)
    (H : SimpleGraph (Option M ⊕ U)) {Q : ℕ} (hQ : 0 < Q)
    (output : M → Without v) (hout : Function.Injective output)
    (hanchor : ∀ m, (output m).val ≠ p) :
    ∃ (J : SimpleGraph V) (Rblock : V → M → V), J ≤ G ∧
      (2 * prob G T (fun φ => side (φ p) = true ∧ Function.Injective φ ∧
          Ample H G (portRoots (φ v) (fun m => φ (output m).val)) Q)) *
        G.edgeFinset.card / (2 : ℝ) ^ (Fintype.card M + 2) ≤ J.edgeFinset.card ∧
      ∀ x y, J.Adj x y → side x = true →
        Function.Injective (Rblock x) ∧ (∀ m, Rblock x m ≠ x) ∧
        (∀ m z, ¬ J.Adj (Rblock x m) z) ∧ Ample H G (portRoots y (Rblock x)) Q := by
  let o := EdgeOrientation.ofBipartition side hside
  obtain ⟨J, Rblock, hJG, hcard, hdec⟩ :=
    stationary_leaf_marking G hG hT hleaf o H hQ output hout hanchor
  refine ⟨J, Rblock, hJG, ?_, ?_⟩
  · have hmass := leaf_eventMass_eq_bipartite_prob G hG hT hleaf side hside
      (fun φ => Function.Injective φ ∧
        Ample H G (portRoots (φ v) (fun m => φ (output m).val)) Q)
    have hmass' : leafReservoirMass G hG hT hleaf o H Q output =
        2 * prob G T (fun φ => side (φ p) = true ∧ Function.Injective φ ∧
          Ample H G (portRoots (φ v) (fun m => φ (output m).val)) Q) := by
      simpa only [leafReservoirMass, extend_at, extend_other] using hmass
    rwa [hmass'] at hcard
  · intro x y hxy hx
    obtain ⟨e, ha, hp⟩ :=
      (EdgeOrientation.compatible_ofBipartition_iff side hside x y).mpr ⟨hJG hxy, hx⟩
    have hj : J.Adj (o.anchor e) (o.port e) := by
      change J.Adj ((EdgeOrientation.ofBipartition side hside).anchor e)
        ((EdgeOrientation.ofBipartition side hside).port e)
      rwa [ha, hp]
    have hd := hdec e hj
    change o.anchor e = x at ha
    change o.port e = y at hp
    rwa [ha, hp] at hd

end Erdos571.Reservoir
