import Submission.Certificate
import Submission.Neighborhood
import Submission.CapProfile

/-!
# The finite-prefix reduction

A bounded neighborhood of the endpoints of a bipartizing set has a small
bipartization whenever all sufficiently small subgraphs do. A clean distance
layer can be capped without changing any prescribed finite prefix of the
bipartization profile. The cap remains non-three-colorable.
-/

namespace E74

open SimpleGraph

universe u

/-- A finite graph, with its vertex universe retained. -/
structure FGraph where
  Vertex : Type u
  fin : Finite Vertex
  graph : SimpleGraph Vertex

attribute [instance] FGraph.fin

def reductionRadius (s N : ℕ) : ℕ := (2 * s + 1) * (2 * N + 21)

def reductionBound (t s N : ℕ) : ℕ :=
  max N (certificateBound (2 * t) s (reductionRadius s N))

/-- Reduce the total defect while retaining any specified finite prefix. -/
theorem finite_prefix_reduction {V : Type u} [Finite V]
    (G : SimpleGraph V) (t s N : ℕ)
    (hG : ¬ G.Colorable 3) (ht : tau G ≤ t) (hN : 0 < N)
    (hp : profile G (reductionBound t s N) ≤ s) :
    ∃ H : FGraph.{u}, ¬ H.graph.Colorable 3 ∧ tau H.graph ≤ s ∧
      ∀ n, n ≤ N → profile H.graph n ≤ profile G n := by
  classical
  obtain ⟨b, hb⟩ := exists_cut G
  let U := badVertices G b
  let r := reductionRadius s N
  let d := nearDistance G U r
  let Q : Set V := {v | d v ≤ r}
  have hU : U.card ≤ 2 * t := by
    calc
      U.card ≤ 2 * (badEdges G b).card := badVertices_card_le G b
      _ = 2 * tau G := by rw [hb]
      _ ≤ 2 * t := Nat.mul_le_mul_left _ ht
  obtain ⟨R, hR, hcover⟩ := neighborhood_radius_cover G U r
  have hQ : tau (G.induce Q) ≤ s := by
    apply tau_le_of_profile_radius_cover (G.induce Q) R (2 * t) s r
      (hR.trans hU) hcover
    calc
      profile (G.induce Q) (certificateBound (2 * t) s r) ≤
          profile G (certificateBound (2 * t) s r) :=
        profile_mono_of_injective_hom (SimpleGraph.Hom.comap Subtype.val G)
          Subtype.val_injective _
      _ ≤ profile G (reductionBound t s N) :=
        profile_mono G (le_max_right _ _)
      _ ≤ s := hp
  obtain ⟨c, hc⟩ := exists_cut (G.induce Q)
  let c' : V → Fin 2 := fun v => if hv : v ∈ Q then c ⟨v, hv⟩ else 0
  have hc' (v : Q) : c' v.val = c v := by simp [c', v.property]
  let h : V → ℕ := fun v => correctedHeight (d v) (c' v)
  have hspec (v : V) : d v ≤ h v ∧ h v ≤ d v + 1 ∧ h v % 2 = (c' v).val :=
    correctedHeight_spec (d v) (c' v)
  have hdiff {v w : V} (hvw : G.Adj v w) : h v ≤ h w + 2 ∧ h w ≤ h v + 2 := by
    have hd := nearDistance_adj G U r hvw
    exact correctedHeight_difference_le_two (d v) (d w) (c' v) (c' w) hd.1 hd.2
  let T : Finset ℕ := (badVertices (G.induce Q) c).image (fun v => h v.val)
  have hT : T.card ≤ 2 * s := by
    calc
      T.card ≤ (badVertices (G.induce Q) c).card := Finset.card_image_le
      _ ≤ 2 * (badEdges (G.induce Q) c).card := badVertices_card_le _ _
      _ = 2 * tau (G.induce Q) := by rw [hc]
      _ ≤ 2 * s := Nat.mul_le_mul_left _ hQ
  obtain ⟨a, ha, har, hsafe⟩ := exists_safe_band s N T hT
  change a + N + 10 ≤ r at har
  have hNa : N ≤ a := by omega
  have hmem {v : V} (hv : h v ≤ a + 3) : v ∈ Q := by
    have hvd := (hspec v).1
    change d v ≤ r
    omega
  have hgood {v w : V} (hvw : G.Adj v w)
      (hv : h v ≤ a + 1) (hwlo : a - N ≤ h w) (hwhi : h w ≤ a + 3) :
      c' v ≠ c' w := by
    intro heq
    have hvQ : v ∈ Q := hmem (by omega)
    have hwQ : w ∈ Q := hmem hwhi
    have heqc : c ⟨v, hvQ⟩ = c ⟨w, hwQ⟩ := by
      rw [← hc' ⟨v, hvQ⟩, ← hc' ⟨w, hwQ⟩]
      exact heq
    have hwbad := (bad_edge_endpoints (G.induce Q) c
      (show (G.induce Q).Adj ⟨v, hvQ⟩ ⟨w, hwQ⟩ from hvw) heqc).2
    have hwT : h w ∈ T := Finset.mem_image.mpr ⟨⟨w, hwQ⟩, hwbad, rfl⟩
    have := hsafe (h w) hwT
    omega
  have hclean {v w : V} (hvw : G.Adj v w)
      (hv : h v ≤ a + 1) (hw : a ≤ h w) :
      h v + 1 = h w ∨ h w + 1 = h v := by
    have hd := nearDistance_adj G U r hvw
    have hh := hdiff hvw
    exact good_edge_height_difference (d v) (d w) (c' v) (c' w) hd.1 hd.2
      (hgood hvw hv (by omega) (by omega))
  have hinner {v w : V} (hvw : G.Adj v w)
      (hv : h v ≤ a) (hw : h w ≤ a) (hwlo : a - N ≤ h w) :
      (h v + 1 = h w ∨ h w + 1 = h v) ∧ c' v ≠ c' w := by
    have hne := hgood hvw (by omega) hwlo (by omega)
    have hd := nearDistance_adj G U r hvw
    exact ⟨good_edge_height_difference (d v) (d w) (c' v) (c' w) hd.1 hd.2 hne, hne⟩
  have hbin {v w : V} (hvw : G.Adj v w) (hv : a < h v) (_hw : a < h w) :
      b v ≠ b w := by
    intro heq
    have hvU := (bad_edge_endpoints G b hvw heq).1
    have hd0 : d v = 0 := nearDistance_zero_of_mem G U r hvU
    have hvs := (hspec v).2.1
    omega
  let C : Set V := {v | h v ≤ a}
  let B : Set V := {v | h v = a}
  let H := cap G C B
  have hH : ¬ H.Colorable 3 := height_cap_noncolorable G h a b @hclean @hbin hG
  let bit : Fin 2 := ⟨a % 2, Nat.mod_lt _ (by omega)⟩
  have hboundary (v : V) (hv : h v = a) : c' v = bit := by
    apply Fin.ext
    have hh := (hspec v).2.2
    rw [hv] at hh
    exact hh.symm
  have hCQ : C ⊆ Q := by
    intro v hv
    exact hmem (hv.trans (Nat.le_add_right a 3))
  let f : (G.induce C) →g (G.induce Q) := (G.induceHomOfLE hCQ).toHom
  have hcf : c ∘ f = c' ∘ Subtype.val := by
    funext v
    exact (hc' (f v)).symm
  have hcard : (badEdges (G.induce C) (c' ∘ Subtype.val)).card ≤ s := by
    rw [← hcf]
    exact (badEdges_card_le_of_injective_hom f (G.induceHomOfLE hCQ).injective c).trans
      (hc.le.trans hQ)
  have hHt : tau H ≤ s :=
    (tau_cap_le_of_cut G C B c' bit (fun v hv => hboundary v hv)).trans hcard
  refine ⟨⟨Option C, inferInstance, H⟩, hH, hHt, ?_⟩
  intro n hn
  exact profile_cap_le G h a N c' bit hNa @hinner hboundary n hn

end E74
