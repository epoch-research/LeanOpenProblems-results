import Submission.Interfaces

/-! Local change-of-vertex-type inequalities for the shell and the quotient. -/
namespace EG.Ct
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Mapping onto all edges, injectively on vertices, cannot increase the partition cost. -/
theorem push {F : SimpleGraph V} {G : SimpleGraph W} (f : F →g G)
    (inj : Function.Injective f) (onto : G.edgeSet ⊆ Sym2.map f '' F.edgeSet) : q G ≤ q F := by
  classical
  obtain ⟨D,ok,cov,size⟩ := fits_q F
  apply q_le_of_fits
  refine ⟨D.image (Subgraph.map f), ?_, (Audit184.decomposition_iff_unique _).2 ?_, ?_⟩
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    apply (Audit184.piece_iff_ambient_cycle_or_edge _).2
    rcases (Audit184.piece_iff_ambient_cycle_or_edge _).1 (ok _ hT) with ⟨u,p,hp,rfl⟩ | ⟨e,he⟩
    · exact Or.inl ⟨_,p.map f,hp.map inj,Walk.toSubgraph_map ..⟩
    · exact Or.inr ⟨Sym2.map f e,by simp [Subgraph.edgeSet_map,he]⟩
  · intro e he
    obtain ⟨d,hd,rfl⟩ := onto he
    obtain ⟨T,⟨hT,hdT⟩,uniq⟩ := (Audit184.decomposition_iff_unique _).1 cov d hd
    refine ⟨T.map f,⟨mem_image_of_mem _ hT,by rw [Subgraph.edgeSet_map]; exact ⟨d,hdT,rfl⟩⟩,?_⟩
    rintro S ⟨hS,heS⟩
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hS
    obtain ⟨e,he,eq⟩ := Subgraph.edgeSet_map f R ▸ heS
    exact congrArg _ (uniq R ⟨hR,Sym2.map.injective inj eq ▸ he⟩)
  · exact le_trans (by exact_mod_cast card_image_le : ((D.image (Subgraph.map f)).card : ℝ) ≤ D.card) size

theorem push_map (F : SimpleGraph V) (f : V ↪ W) : q (F.map f) ≤ q F := by
  apply push (f := (⟨f, fun h => map_adj_apply.mpr h⟩ : F →g F.map f)) f.injective
  rintro e he
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨a,b,h,rfl,rfl⟩ := (map_adj f F x y).mp he
    exact ⟨s(a,b),h,rfl⟩

/-- The target model is the actual quotient, including all its isolates. -/
def asModel (F : SimpleGraph V) : Model :=
  ⟨Fintype.card V,F.comap (Fintype.equivFin V).symm⟩

theorem cost_asModel (F : SimpleGraph V) : q F ≤ (asModel F).val := by
  let f := (Fintype.equivFin V).symm
  apply push (Hom.comap f F) f.injective
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    refine ⟨s(f.symm a,f.symm b),?_,?_⟩
    · simpa [f] using he
    · change s(f (f.symm a),f (f.symm b)) = _
      simp
end
end EG.Ct
