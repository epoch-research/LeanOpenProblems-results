import Submission.RootedGraph

/-!
# Density of arbitrary overlapping rooted copies

Copies may overlap in any way away from the fixed roots, and may even repeat.
No tree or disjointness assumption is made. An edge with a newly appearing
nonroot endpoint cannot have appeared earlier. This observation and balance
prove the density inequality by finite induction.
-/

namespace Turan.RootedGraph

open Finset

variable (F : Turan.RootedGraph)

/-- Send each edge of an injective copy to its unordered pair of endpoints. -/
def edgeEmbedding {W : Type*} (f : F.Vertex ↪ W) : F.Edge ↪ Sym2 W where
  toFun e := s(f e.val.1, f e.val.2)
  inj' := by
    intro e g h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Subtype.ext (Prod.ext (f.injective h.1) (f.injective h.2))
    · have h' := congrArg F.color (f.injective h.1)
      simp [e.property.2.1, g.property.2.2] at h'

/-- The distinct nonroots in a copy. -/
noncomputable def nonrootImage {W : Type*} (f : F.Vertex ↪ W) : Finset W :=
  F.nonroots.map f

/-- The distinct unordered edges in a copy. -/
noncomputable def edgeImage {W : Type*} (f : F.Vertex ↪ W) : Finset (Sym2 W) :=
  Finset.univ.map (F.edgeEmbedding f)

@[simp] theorem card_nonrootImage {W : Type*} (f : F.Vertex ↪ W) :
    (F.nonrootImage f).card = F.a := Finset.card_map _

@[simp] theorem card_edgeImage {W : Type*} (f : F.Vertex ↪ W) :
    (F.edgeImage f).card = F.b := by simp [edgeImage, b]

/-- The increment inequality: at least the balanced number of new edges is
forced by the new nonroots. `hsupport` allows all previous vertices to be either
old nonroots or the (fixed) roots of this copy. -/
theorem overlap_increment {W : Type*} [DecidableEq W] (hF : F.Balanced)
    (f : F.Vertex ↪ W) (V : Finset W) (E : Finset (Sym2 W))
    (hsupport : ∀ e ∈ E, ∀ w ∈ e,
      w ∈ V ∨ ∃ r : F.Roots, f r.val = w) :
    F.b * (F.nonrootImage f \ V).card ≤ F.a * (F.edgeImage f \ E).card := by
  classical
  let S := F.nonroots.filter fun v => f v ∉ V
  have hS : S ⊆ F.nonroots := Finset.filter_subset _ _
  have hmap : S.map f = F.nonrootImage f \ V := by
    ext w
    simp only [S, nonrootImage, Finset.mem_map, Finset.mem_filter, Finset.mem_sdiff]
    aesop
  have hnew : (F.incidentEdges S).map (F.edgeEmbedding f) ⊆ F.edgeImage f \ E := by
    intro e he
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp he
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨g, Finset.mem_univ _, rfl⟩, ?_⟩
    intro hold
    have avoid : ∀ v ∈ S, ¬ f v ∈ F.edgeEmbedding f g := by
      intro v hv hvg
      have hv' := Finset.mem_filter.mp hv
      rcases hsupport _ hold _ hvg with h | ⟨r, hr⟩
      · exact hv'.2 h
      · have hrv : r.val = v := f.injective hr
        exact (F.mem_nonroots v).mp hv'.1 (hrv ▸ r.property)
    rcases (F.mem_incidentEdges S g).mp hg with hg | hg
    · exact avoid _ hg (Sym2.mem_mk_left _ _)
    · exact avoid _ hg (Sym2.mem_mk_right _ _)
  calc
    F.b * (F.nonrootImage f \ V).card = F.b * S.card := by rw [← hmap, Finset.card_map]
    _ ≤ F.a * (F.incidentEdges S).card := hF S hS
    _ = F.a * ((F.incidentEdges S).map (F.edgeEmbedding f)).card := by rw [Finset.card_map]
    _ ≤ F.a * (F.edgeImage f \ E).card := Nat.mul_le_mul_left _ (Finset.card_le_card hnew)

/-- Distinct nonroots in a finite family of copies. -/
noncomputable def overlapVertices {ι W : Type*} (I : Finset ι) (f : ι → F.Vertex ↪ W) :
    Finset W := by
  classical
  exact I.biUnion fun i => F.nonrootImage (f i)

/-- Distinct unordered edges in a finite family of copies. -/
noncomputable def overlapEdges {ι W : Type*} (I : Finset ι) (f : ι → F.Vertex ↪ W) :
    Finset (Sym2 W) := by
  classical
  exact I.biUnion fun i => F.edgeImage (f i)

/-- **Arbitrary-overlap density.** Injective copies which agree on the labelled
roots have `a*m ≥ b*v`, counting distinct nonroot images and distinct edges.
In particular, roots and nonroots cannot collide even between different copies.
The index set may be empty, and repeated copies are permitted. -/
theorem overlap_density {ι W : Type*} (hF : F.Balanced)
    (I : Finset ι) (f : ι → F.Vertex ↪ W)
    (hroot : ∀ i j (r : F.Roots), f i r.val = f j r.val) :
    F.b * (F.overlapVertices I f).card ≤ F.a * (F.overlapEdges I f).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [overlapVertices, overlapEdges]
  | @insert i I hi ih =>
    have support : ∀ e ∈ F.overlapEdges I f, ∀ w ∈ e,
        w ∈ F.overlapVertices I f ∨ ∃ r : F.Roots, f i r.val = w := by
      intro e he w hw
      obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he
      change w ∈ s(f j e.val.1, f j e.val.2) at hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · by_cases hr : e.val.1 ∈ F.roots
        · exact Or.inr ⟨⟨e.val.1, hr⟩, hroot i j ⟨e.val.1, hr⟩⟩
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨j, hj,
            Finset.mem_map.mpr ⟨e.val.1, (F.mem_nonroots _).mpr hr, rfl⟩⟩)
      · by_cases hr : e.val.2 ∈ F.roots
        · exact Or.inr ⟨⟨e.val.2, hr⟩, hroot i j ⟨e.val.2, hr⟩⟩
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨j, hj,
            Finset.mem_map.mpr ⟨e.val.2, (F.mem_nonroots _).mpr hr, rfl⟩⟩)
    have inc := F.overlap_increment hF (f i) (F.overlapVertices I f) (F.overlapEdges I f) support
    have hv := Finset.card_sdiff_add_card (F.nonrootImage (f i)) (F.overlapVertices I f)
    have he := Finset.card_sdiff_add_card (F.edgeImage (f i)) (F.overlapEdges I f)
    simp only [overlapVertices, overlapEdges, Finset.biUnion_insert] at *
    rw [← hv, ← he, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add inc ih

/-- A convenient numerical interface for the coefficient-elimination step. -/
theorem overlap_generator_bound {ι W : Type*} (hF : F.Balanced)
    (I : Finset ι) (f : ι → F.Vertex ↪ W)
    (hroot : ∀ i j (r : F.Roots), f i r.val = f j r.val)
    (P r : ℕ) (hP : F.a * (F.overlapEdges I f).card ≤ P) :
    P - F.a * (F.overlapEdges I f).card + F.b * (r + (F.overlapVertices I f).card)
      ≤ P + F.b * r := by
  have h := F.overlap_density hF I f hroot
  rw [Nat.mul_add]
  omega


/-- The number of distinct edges never exceeds the sum of the copy edge counts. -/
theorem card_overlapEdges_le {ι W : Type*} (I : Finset ι) (f : ι → F.Vertex ↪ W) :
    (F.overlapEdges I f).card ≤ I.card * F.b := by
  classical
  calc
    (F.overlapEdges I f).card ≤ ∑ i ∈ I, (F.edgeImage (f i)).card := Finset.card_biUnion_le
    _ = I.card * F.b := by simp

/-- The analogous upper bound on the distinct nonroots. -/
theorem card_overlapVertices_le {ι W : Type*} (I : Finset ι) (f : ι → F.Vertex ↪ W) :
    (F.overlapVertices I f).card ≤ I.card * F.a := by
  classical
  calc
    (F.overlapVertices I f).card ≤ ∑ i ∈ I, (F.nonrootImage (f i)).card := Finset.card_biUnion_le
    _ = I.card * F.a := by simp

/-- Fixed roots and injectivity automatically prevent root/nonroot collisions
between different copies. -/
theorem overlap_nonroot_ne_root {ι W : Type*} (f : ι → F.Vertex ↪ W)
    (hroot : ∀ i j (r : F.Roots), f i r.val = f j r.val)
    (i j : ι) (v : F.Nonroots) (r : F.Roots) : f i v.val ≠ f j r.val := by
  intro h
  have hvr := (f i).injective (h.trans (hroot i j r).symm)
  exact v.property (hvr.symm ▸ r.property)

/-- A version with agreement required only among the copies actually used. -/
theorem overlap_density_on {ι W : Type*} (hF : F.Balanced)
    (I : Finset ι) (f : ι → F.Vertex ↪ W)
    (hroot : ∀ i ∈ I, ∀ j ∈ I, ∀ r : F.Roots, f i r.val = f j r.val) :
    F.b * (F.overlapVertices I f).card ≤ F.a * (F.overlapEdges I f).card := by
  classical
  have h := F.overlap_density hF (Finset.univ : Finset I) (fun i => f i.val)
    (fun i j r => hroot i.val i.property j.val j.property r)
  have hv : F.overlapVertices (Finset.univ : Finset I) (fun i => f i.val) = F.overlapVertices I f := by
    ext w
    simp [overlapVertices]
  have he : F.overlapEdges (Finset.univ : Finset I) (fun i => f i.val) = F.overlapEdges I f := by
    ext e
    simp [overlapEdges]
  rwa [hv, he] at h

end Turan.RootedGraph
