import Submission.E571LowerIncidence

/-! A large disjoint rooted power contradicts the Cartesian grid bound for the
vectors of just one distinguished vertex. -/
namespace E571Lower
noncomputable section
open SimpleGraph
variable {R U S Y F : Type} [Fintype R] [Fintype U] [Fintype S]
  [Field F] {b m h M : ℕ}

def bankGraphMap (ζ : F) (c : IncCoeff S Y b m → F) (x : Fin b → F) (s : S → F) :=
  bankVal ζ c (Sum.elim x s)

open scoped Classical in
theorem free_of_configuration_bound (T : SimpleGraph (R ⊕ U))
    (hroot : ∀ r s : R, ¬T.Adj (.inl r) (.inl s)) (e : S ⊕ Y ≃ Fin b) (u₀ : U)
    (ζ : F) (c : IncCoeff S Y b (h*T.edgeFinset.card) → F)
    (hB : ∀ B : Finset (Fin b → F),
      (∀ j (x : Fin h → Fin b → F), (∀ i, x i ∈ B) → Function.Injective (fun i => x i j) →
        InConfiguration e (fun i => (Sum.inr (i,u₀) : Slots R U h)) j (fun i => x i j) ζ c) →
      B.card ≤ M) : (purePower T (2*M+1)).Free (mapGraph (bankGraphMap ζ c)) := by
  classical
  rintro ⟨f⟩
  let pt (i : Fin (2*M+1)) := f (.inr (i,u₀))
  let vec := vertexPack e ∘ pt
  let B := Finset.univ.image vec
  have hb : B.card ≤ M := by
    apply hB
    intro j x hx hi
    choose g _ hg using fun i => Finset.mem_image.mp (hx i)
    have hgi : Function.Injective g := fun {i k} he => hi (by change x i j = x k j; rw [← hg i, ← hg k, he])
    let v : Slots R U h → MapHost (Fin b) S Y F := f ∘ reindexSlots g
    have hv : Function.Injective v := f.injective.comp (reindexSlots_injective hgi)
    have ha (i : Fin h) (u w : R ⊕ U) (he : T.Adj u w) :
        (mapGraph (bankGraphMap ζ c)).Adj (v (slot i u)) (v (slot i w)) :=
      f.toHom.map_rel (reindex_slot_adj T g i he)
    obtain ⟨L,R',hin,hout⟩ := disjoint_rows T hroot e (bankGraphMap ζ c) v hv ha
    refine ⟨vertexPack e ∘ v,L,R',fun i => congrFun (hg i) j,hin,?_⟩
    intro i y
    obtain ⟨x,s,hx,ht⟩ := hout i
    rw [hx,ht]; rfl
  have hpt : Function.Injective pt := fun {i j} he => congrArg Prod.fst (Sum.inr.inj (f.injective he))
  have hp : 2*M+1 ≤ 2*B.card := by
    simpa [B,vec] using! card_le_twice_packs e pt hpt
  omega

end
end E571Lower
