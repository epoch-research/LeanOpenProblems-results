import Submission.Upper.Densify

/-! # Reindexing the private vertices of a clean-power witness

The equivalence is the identity on roots and preserves the sheet index. In
particular, an upper bound on the original named template suffices; it need
not be reproved after numbering its private vertices.
-/

namespace Erdos571.Densify
open SimpleGraph Alg

variable {R U W : Type} (T : SimpleGraph (R ⊕ U))

/-- Leave the roots unchanged and rename only the private vertices. -/
def reindexPrivate (e : W ≃ U) : SimpleGraph (R ⊕ W) :=
  T.comap ((Equiv.refl R).sumCongr e)

/-- Clean powers commute with this rooted renaming, including the zero power. -/
def reindexPowerIso (e : W ≃ U) (t : ℕ) :
    cleanPower (reindexPrivate T e) t ≃g cleanPower T t where
  toEquiv := (Equiv.refl R).sumCongr ((Equiv.refl (Fin t)).prodCongr e)
  map_rel_iff' := by rintro (r | ⟨i,w⟩) (s | ⟨j,v⟩) <;> rfl

variable {T} [Fintype R] [Fintype U] {b : ℕ}

/-- Densification's numerical witness from an isolate-free upper template on
an arbitrary finite private type. -/
theorem UpperTemplate.toWitness (ht : UpperTemplate T b) (hn : NoIsolates T) :
    Witness (Fintype.card U) b := by
  classical
  let e := (Fintype.equivFin U).symm
  let S := reindexPrivate T e
  let g : S ≃g T := Iso.comap ((Equiv.refl R).sumCongr e) T
  refine ⟨R, inferInstance, S, ⟨ht.bipartite.of_hom g.toHom, ht.independent, ?_, ?_⟩, ?_⟩
  · exact g.card_edgeFinset_eq.trans ht.edges
  · intro t hpos
    simpa only [S, Fintype.card_fin, Upper, extremalNumber_congr_right (reindexPowerIso T e t)]
      using ht.upper t hpos
  · intro x
    obtain ⟨y, hy⟩ := hn (g x)
    exact ⟨g.symm y, g.map_rel_iff.mp (by simpa using hy)⟩

end Erdos571.Densify
