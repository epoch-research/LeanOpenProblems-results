import Submission.AlgebraicLower.PolynomialHost
import Submission.AlgebraicLower.BadParameters
import Submission.AlgebraicLower.VertexDeletion

/-! Isolating one root of each bad tuple, in both orientations, excludes a fixed power. -/
noncomputable section
open MvPolynomial Finset
namespace Erdos571Lower
namespace EmbeddingFamily
variable {V E : Type} [Fintype V] [Fintype E] (F : RootedGraph.Frame V E)
variable {K : Type*} [Field K]

def embeddingFiber (φ : V → TaggedPoint F.b K) : Fiber F F.b → K :=
  fun p ↦ (φ p.1.val).2 p.2

def embeddingRoots {t : ℕ} (ψ : F.PowerVertex t → TaggedPoint F.b K) : RootTuple F (K := K) :=
  fun p ↦ (ψ (.inl p.1)).2 p.2

/-- Encoding a color-preserving rooted embedding gives a point of the fixed family. -/
theorem mem_of_embedding (f : Samples F (K := K)) (r : RootTuple F (K := K))
    (φ : V → TaggedPoint F.b K) (hi : Function.Injective φ)
    (hc : ∀ v, (φ v).1 = F.color v)
    (hr : ∀ v : F.Root, ∀ j, (φ v.val).2 j = r (v, j))
    (he : ∀ e, (PolynomialHost.graph F.a F.b (degree F) f).Adj
      (φ (F.net.src e)) (φ (F.net.dst e))) :
    embeddingFiber F φ ∈ GeometricPoints (family F)
      (eval₂Hom (Int.castRingHom K) (pack F f r)) := by
  classical
  have hn (v : V) : node F F.a F.b (degree F) (pack F f r) (embeddingFiber F φ) v = (φ v).2 := by
    funext j
    by_cases hv : F.root v
    · simp only [node, dif_pos hv, pack_root]
      exact (hr ⟨v, hv⟩ j).symm
    · simp only [node, dif_neg hv, embeddingFiber]
  have ht : tagged F F.a F.b (degree F) (pack F f r) (embeddingFiber F φ) = φ := by
    funext v
    exact Prod.ext (hc v).symm (hn v)
  apply (mem_data_iff F F.a F.b (degree F) _ _).mpr
  refine ⟨?_, ?_⟩
  · rwa [ht]
  · intro c e
    simp only [hn, coefficients, pack_coefficient]
    exact PolynomialHost.equations_of_adj F.a F.b (degree F) f
      ((hc _).trans (F.src_color e)) ((hc _).trans (F.dst_color e)) (he e) c

/-- A color-preserving power supplies distinct points in one rooted fiber. -/
theorem bad_of_power (hN : Nonempty F.Nonroot) (f : Samples F (K := K)) {t : ℕ}
    (ht : cutoff F < t) (ψ : F.PowerVertex t → TaggedPoint F.b K)
    (hi : Function.Injective ψ) (hc : ∀ v, (ψ v).1 = F.color (F.project v))
    (he : ∀ i e, (PolynomialHost.graph F.a F.b (degree F) f).Adj
      (ψ (F.lift i (F.net.src e))) (ψ (F.lift i (F.net.dst e)))) :
    pack F f (embeddingRoots F ψ) ∈
      GeometricPoints (infiniteFiberData (family F)) (Int.castRingHom K) := by
  classical
  let ys := fun i : Fin t ↦ embeddingFiber F (ψ ∘ F.lift i)
  apply bad_of_many F _ ht ys
  · obtain ⟨v⟩ := hN
    intro i j hij
    have hv : ψ (.inr (i, v)) = ψ (.inr (j, v)) := by
      apply Prod.ext
      · exact (hc (.inr (i, v))).trans (hc (.inr (j, v))).symm
      · funext k
        have hh := congrFun hij (v, k)
        simpa only [ys, embeddingFiber, Function.comp_apply, RootedGraph.Frame.lift_nonroot] using hh
    exact congrArg Prod.fst (Sum.inr.inj (hi hv))
  · intro i
    apply mem_of_embedding F f (embeddingRoots F ψ) (ψ ∘ F.lift i)
      (hi.comp (F.lift_injective i))
    · intro v
      simpa only [Function.comp_apply, RootedGraph.Frame.project_lift] using hc (F.lift i v)
    · intro v j
      simp only [Function.comp_apply, RootedGraph.Frame.lift_root, embeddingRoots]
    · exact he i

variable [Fintype K]

/-- One fixed root image is isolated for each bad tuple, on both sides. -/
def deleted (r₀ : F.Root) (f : Samples F (K := K)) : Finset (TaggedPoint F.b K) := by
  classical
  exact (badRoots F f).image (fun r ↦ (F.color r₀.val, fun j ↦ r (r₀, j))) ∪
    (badRoots (Frame.flip F) f).image (fun r ↦ (flipColor (F.color r₀.val), fun j ↦ r (r₀, j)))

theorem deleted_card_le (r₀ : F.Root) (f : Samples F (K := K)) :
    (deleted F r₀ f).card ≤ (badRoots F f).card + (badRoots (Frame.flip F) f).card := by
  classical
  exact Finset.card_union_le _ _ |>.trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

/-- The altered graph has the original host of 2q^b vertices. -/
def surviving (r₀ : F.Root) (f : Samples F (K := K)) : SimpleGraph (TaggedPoint F.b K) :=
  isolate (PolynomialHost.graph F.a F.b (degree F) f) (deleted F r₀ f)

/-- Graph-level power avoidance, not just a bound for color-preserving copies. -/
theorem surviving_free (hF : F.Valid) (r₀ : F.Root) (f : Samples F (K := K)) {t : ℕ}
    (ht : max (cutoff F) (cutoff (Frame.flip F)) < t) :
    (F.power hF.independent t).graph.Free (surviving F r₀ f) := by
  classical
  rintro ⟨ψ⟩
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.zero_le _) ht
  let d : (F.power hF.independent t).graph.Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk (fun v ↦ (ψ v).1)
      (fun h ↦ PolynomialHost.color_ne F.a F.b (degree F) f (ψ.toHom.map_rel' h).1)
  have ho := twoColor_orientation (F.power_connected hF.independent hF.connected hF.root_nonempty ht0)
    (F.power hF.independent t).coloring d
  have hmem : ψ (.inl r₀) ∈ deleted F r₀ f := by
    rcases ho with hc | hc
    · have hb := bad_of_power F hF.nonroot_nonempty f (lt_of_le_of_lt (le_max_left _ _) ht)
        ψ ψ.injective hc (fun i e ↦ (ψ.toHom.map_rel' ((F.powerNet hF.independent t).edge_adj (i, e))).1)
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨embeddingRoots F ψ, (mem_badRoots F _ _).mpr hb, ?_⟩
      exact Prod.ext (hc (.inl r₀)).symm rfl
    · have hb := bad_of_power (Frame.flip F) hF.nonroot_nonempty f
        (lt_of_le_of_lt (le_max_right _ _) ht) ψ ψ.injective hc
        (fun i e ↦ (ψ.toHom.map_rel' ((F.powerNet hF.independent t).edge_adj (i, e))).1.symm)
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨embeddingRoots F ψ, (mem_badRoots (Frame.flip F) _ _).mpr hb, ?_⟩
      exact Prod.ext (hc (.inl r₀)).symm rfl
  obtain ⟨v⟩ := hF.nonroot_nonempty
  have hv : r₀.val ≠ v.val := fun h ↦ v.property (h ▸ r₀.property)
  let : Nontrivial V := nontrivial_of_ne _ _ hv
  obtain ⟨w, hw⟩ := hF.connected.preconnected.exists_adj_of_nontrivial r₀.val
  have hadj := ψ.toHom.map_rel' ((F.liftCopy hF.independent (⟨0, ht0⟩ : Fin t)).toHom.map_rel' hw)
  have hn : ψ (F.lift (⟨0, ht0⟩ : Fin t) r₀.val) ∉ deleted F r₀ f := hadj.2.1
  exact hn (by simpa only [RootedGraph.Frame.lift_root] using hmem)

end EmbeddingFamily
end Erdos571Lower
