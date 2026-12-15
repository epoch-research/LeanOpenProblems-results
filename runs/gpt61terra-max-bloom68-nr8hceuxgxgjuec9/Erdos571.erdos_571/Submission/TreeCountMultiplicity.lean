import Submission.TreeCountRoot

/-!
# From labelled embeddings to genuinely distinct copies

For a fixed set of used vertices, at most `|V(T)|^|V(T)|` labelled functions
are possible.  Thus forbidding `p+1` copies with pairwise distinct vertex
images also gives a uniform bound on labelled root fibres.  This conversion is
useful when the forbidden family is defined in terms of distinct actual graph
copies rather than distinct labels.
-/

open Finset
open scoped Classical

namespace E571TreeCount

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The set of host vertices used by a labelled copy (or any map). -/
noncomputable def vertexImage (f : W → V) : Finset V := univ.image f

/-- A family of rooted labelled copies whose vertex images are pairwise
distinct; the copies may otherwise overlap arbitrarily. -/
noncomputable def HasVertexDistinctPower (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) : Prop :=
  ∃ (root : W → V) (fs : Fin p → (W → V)),
    Function.Injective (fun i => vertexImage (fs i)) ∧
      ∀ i, fs i ∈ E571Rooted.rootedCopies T G U root

/-- Irrespective of edges, at most `|W|^|W|` functions from `W` have any given
vertex image. -/
theorem card_vertex_image_fibre_le (A : Finset (W → V)) (S : Finset V)
    (hS : S ∈ A.image vertexImage) :
    #({f ∈ A | vertexImage f = S}) ≤ (Fintype.card W)^Fintype.card W := by
  classical
  obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hS
  let B : Finset (W → V) := {f ∈ A | vertexImage f = vertexImage f₀}
  let encode (g : ↥B) : W → ↥(vertexImage f₀) := fun w =>
    ⟨g.1 w, by
      have h := (Finset.mem_filter.mp g.2).2
      rw [← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩
  have hinj : Function.Injective encode := by
    intro g h he
    apply Subtype.ext
    funext w
    exact congrArg Subtype.val (congrFun he w)
  have hc : B.card ≤ (vertexImage f₀).card ^ Fintype.card W := by
    have h := Fintype.card_le_of_injective encode hinj
    simpa only [Fintype.card_coe, Fintype.card_fun] using h
  have himage : (vertexImage f₀).card ≤ Fintype.card W := by
    exact Finset.card_image_le.trans (by simp)
  exact hc.trans (Nat.pow_le_pow_left himage _)

/-- If each root fibre uses at most `p` distinct vertex images, it has at most
`p * |W|^|W|` labelled embeddings. -/
theorem rooted_fibres_le_of_vertex_image_bound (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ)
    (hbound : ∀ root : W → V,
      ((E571Rooted.rootedCopies T G U root).image vertexImage).card ≤ p) :
    ∀ root : W → V,
      (E571Rooted.rootedCopies T G U root).card ≤ p * (Fintype.card W)^Fintype.card W := by
  classical
  intro root
  let A := E571Rooted.rootedCopies T G U root
  have hcount := Finset.card_le_mul_card_image A ((Fintype.card W)^Fintype.card W)
    (fun S hS => card_vertex_image_fibre_le A S hS)
  calc
    A.card ≤ (Fintype.card W)^Fintype.card W * (A.image vertexImage).card := hcount
    _ ≤ (Fintype.card W)^Fintype.card W * p := Nat.mul_le_mul_left _ (hbound root)
    _ = p * (Fintype.card W)^Fintype.card W := Nat.mul_comm _ _

/-- If there are no `p+1` rooted copies with pairwise distinct vertex images,
each root fibre contains at most `p` distinct vertex images. -/
theorem vertex_images_le_of_no_power (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (hfree : ¬ HasVertexDistinctPower T G U (p+1)) :
    ∀ root : W → V, ((E571Rooted.rootedCopies T G U root).image vertexImage).card ≤ p := by
  classical
  intro root
  by_contra hnot
  let A := E571Rooted.rootedCopies T G U root
  let images := A.image vertexImage
  change ¬ images.card ≤ p at hnot
  have hsize : Fintype.card (Fin (p+1)) ≤ Fintype.card ↥images := by
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  let e : Fin (p+1) ↪ ↥images := (Function.Embedding.nonempty_of_card_le hsize).some
  have hrep (i : Fin (p+1)) : ∃ f ∈ A, vertexImage f = (e i).1 :=
    Finset.mem_image.mp (e i).2
  choose fs hfs heq using hrep
  have hdistinct : Function.Injective (fun i => vertexImage (fs i)) := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact (heq i).symm.trans (hij.trans (heq j))
  exact hfree ⟨root, fs, hdistinct, hfs⟩

/-- Power-freeness for distinct vertex images implies labelled-power-freeness,
with only a constant-factor increase in the number of copies. -/
theorem no_labelled_power_of_no_vertex_power (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (hfree : ¬ HasVertexDistinctPower T G U (p+1)) :
    ¬ E571Rooted.HasRootedPower T G U (p * (Fintype.card W)^Fintype.card W + 1) :=
  E571Rooted.no_rootedPower_of_card_bound T G U (p * (Fintype.card W)^Fintype.card W)
    (rooted_fibres_le_of_vertex_image_bound T G U p
      (vertex_images_le_of_no_power T G U p hfree))

end E571TreeCount

#print axioms E571TreeCount.card_vertex_image_fibre_le
#print axioms E571TreeCount.no_labelled_power_of_no_vertex_power
