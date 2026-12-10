import Submission.PackOps
import Submission.Global.Weights

/-! Transport of actual pieces, and application of fractional retirement on
an induced neighborhood without losing incident edges. -/

noncomputable section
open scoped Classical
open SimpleGraph

namespace EG.Global

variable {V W : Type*} {G H : SimpleGraph V} {J : SimpleGraph W}

/-- Enlarging the graph on the same vertices changes none of the edge sets. -/
def weaken (P : Pack H) (hle : H ≤ G) : Pack G where
  parts := P.parts
  sep := P.sep
  good s hs := by
    rcases P.good s hs with ⟨z, c, hc, rfl⟩ | ⟨e, he, rfl⟩
    · exact .inl ⟨z, c.mapLe hle, hc.mapLe hle, by rw [Walk.edges_mapLe_eq_edges]⟩
    · exact .inr ⟨e, edgeSet_mono hle he, rfl⟩

/-- Map a packing along a vertex-injective graph homomorphism. The pieces in
the image are still cycles or single edges, disjoint in the target graph. -/
def mapPack (P : Pack J) (f : J →g G) (hf : Function.Injective f) : Pack G where
  parts := P.parts.image (fun s ↦ s.image (Sym2.map f))
  good s hs := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rcases P.good t ht with ⟨z, c, hc, rfl⟩ | ⟨e, he, rfl⟩
    · refine .inl ⟨f z, c.map f, hc.map hf, ?_⟩
      ext e; simp [Walk.edges_map]
    · exact .inr ⟨_, f.map_mem_edgeSet he, by simp⟩
  sep := by
    intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.disjoint_image (Sym2.map.injective hf)).mpr (P.sep ha hb (fun he ↦ hst (he ▸ rfl)))

lemma used_mapPack (P : Pack J) (f : J →g G) (hf) :
    (mapPack P f hf).used = P.used.image (Sym2.map f) := by
  simp [Pack.used, mapPack, Finset.image_biUnion, Finset.biUnion_image]

lemma card_mapPack (P : Pack J) (f : J →g G) (hf) : (mapPack P f hf).parts.card ≤ P.parts.card :=
  Finset.card_image_le

universe u

/-- Localize FR to `U` and lift its output. There is no requirement that
vertices outside `A` preserve their degrees under localization. -/
lemma local_FR {N C : ℕ} (fr : FR.{u} N C) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (A U : Finset V) (ha : A ⊆ U) (hn : ∀ a ∈ A, G.neighborSet a ⊆ (U : Set V))
    (hm : N ≤ U.card) (hsize : U.card ≤ 7*A.card)
    (hh : ∀ a ∈ A, (U.card : ℝ)^alpha ≤ G.degree a) :
    ∃ (P : Pack G) (R : Finset V), R ⊆ A ∧ A.card ≤ 2 * R.card ∧
      P.parts.card ≤ C * U.card ∧ CoversAt P R := by
  classical
  let U' := (U : Set V)
  letI : Fintype U' := Subtype.fintype (· ∈ U')
  let J := G.induce U'
  let A' : Finset U' := A.subtype (· ∈ U')
  have hA' : A'.card = A.card := by rw [Finset.card_subtype, Finset.filter_eq_self.mpr]; exact ha
  have hm' : Fintype.card U' = U.card := @Fintype.card_coe V U (inferInstanceAs (Fintype U'))
  have hdeg (a : U') (ha' : a ∈ A') : J.degree a = G.degree a := by
    have hav : (a : V) ∈ A := Finset.mem_subtype.mp ha'
    exact degree_induce_of_neighborSet_subset (G := G) (s := U') (v := a) (hn a hav)
  have hh' (a : U') (ha' : a ∈ A') : (Fintype.card U' : ℝ)^alpha ≤ J.degree a := by
    rw [hdeg a ha', hm']; exact hh a (Finset.mem_subtype.mp ha')
  obtain ⟨Q, R, hR, hhalf, hcost, hcov⟩ := fr (V := U') J A' (by rwa [hm']) (by rwa [hm', hA']) hh'
  let f : J →g G := ⟨Subtype.val, fun h ↦ h⟩
  have hf : Function.Injective f := Subtype.val_injective
  refine ⟨mapPack Q f hf, R.image Subtype.val, ?_, ?_, ?_, ?_⟩
  · intro a ha'
    obtain ⟨a, har, rfl⟩ := Finset.mem_image.mp ha'
    exact Finset.mem_subtype.mp (hR har)
  · rwa [Finset.card_image_of_injective _ Subtype.val_injective, ← hA']
  · exact (card_mapPack Q f hf).trans (hm' ▸ hcost)
  · intro a ha' b hab
    obtain ⟨a, har, rfl⟩ := Finset.mem_image.mp ha'
    let b' : U' := ⟨b, hn a (Finset.mem_subtype.mp (hR har)) hab⟩
    have he := hcov a har b' (show J.Adj a b' from hab)
    rw [used_mapPack]
    exact Finset.mem_image_of_mem (Sym2.map f) he

end EG.Global
