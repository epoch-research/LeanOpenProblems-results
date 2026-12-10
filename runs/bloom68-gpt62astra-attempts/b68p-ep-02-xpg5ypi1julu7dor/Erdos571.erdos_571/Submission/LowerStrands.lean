import Submission.LowerGraph

/-! Passing from the local data of `Strands` to the charts. An endpoint can be
 a root or a private vertex; the two endpoints are ordered separately at each edge. -/
namespace E571.Lower
open Finset
noncomputable section

abbrev Nodes (r s a : ℕ) := Fin r ⊕ (Fin s × Fin a)

variable {F : Pattern} {R : Type} {q a b H t r s : ℕ}

/-- Keep the Boolean host side as well as the vector coordinates of each tag. -/
def tagVertex (S : Strands F t r a b) (f : F.V ↪ Vertex q a R) (j : Fin a) :
    Fin t ↪ Vertex q a R where
  toFun i := f (S.vertices (.inr (i,j)))
  inj' _ _ h := congrArg Prod.fst (Sum.inr.inj (S.vertices.injective (f.injective h)))

/-- Select any ordered set of different strands over the same roots. The
resulting oriented edges and scalar tags fit one of the layouts on `r+s*a` nodes. -/
theorem selected_feasible [CommRing R] (c : Coef a H (s*b) → R) (S : Strands F t r a b)
    (f : F.V ↪ Vertex q a R) (hf : ∀ i, (fieldGraph q c).Adj (f (F.src i)) (f (F.dst i)))
    (pick : Fin s ↪ Fin t) (priv : Fin a) (m : Slot q a) :
    Feasible (Nodes r s a) q c (fun i ↦ (tagVertex S f priv (pick i)).2 m) := by
  classical
  obtain ⟨key, hkey⟩ := model_keys c f hf
  let addr : Fin (s*b) ≃ Fin s × Fin b := finProdFinEquiv.symm
  let ed := (addr.toEmbedding.trans (pick.prodMap (Function.Embedding.refl (Fin b)))).trans S.edges
  let base : Nodes r s a → F.V := fun n ↦ S.vertices (Sum.map id (Prod.map pick id) n)
  let vert (n : Nodes r s a) := f (base n)
  have covered (i : Fin s) (u : F.V) (hu : (∃ k, u = S.vertices (.inl k)) ∨
        (∃ k, u = S.vertices (.inr (pick i,k)))) : ∃ n, base n = u := by
    rcases hu with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact ⟨.inl k,hk.symm⟩
    · exact ⟨.inr (i,k),hk.symm⟩
  have oriented (i : Fin (s*b)) : ∃ l u, vert l = leftEnd (key (ed i)) ∧
      vert u = rightEnd c (key (ed i)) := by
    obtain ⟨l, hl⟩ := covered (addr i).1 _ (S.localSrc (pick (addr i).1) (addr i).2)
    obtain ⟨u, hu⟩ := covered (addr i).1 _ (S.localDst (pick (addr i).1) (addr i).2)
    rcases Sym2.eq_iff.mp (hkey (ed i)).symm with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨l,u,(congrArg f hl).trans h₁,(congrArg f hu).trans h₂⟩
    · exact ⟨u,l,(congrArg f hu).trans h₂,(congrArg f hl).trans h₁⟩
  choose L U hL hU using oriented
  let J : Layout (Nodes r s a) q a (s*b) s := ⟨L,U,fun i ↦ .inr (i,priv),m⟩
  let pos n := (vert n).2
  have hinputs (i) : J.inputs pos i = key (ed i) := by
    change edgeInput (vert (L i)).2 (vert (U i)).2 = _
    rw [hL,hU,input_ends]
  refine ⟨J,pos,?_,?_,fun _ ↦ rfl⟩
  · rw [funext hinputs]
    exact key.injective.comp ed.injective
  · intro i j
    rw [hinputs]
    change (vert (U i)).2 (.inr j) = _
    rw [hU]
    rfl

/-- Every ordered injective tuple from a single coordinate image of the
distinguished vertices is realized, with its prescribed order. -/
theorem image_feasible [CommRing R] [DecidableEq R] (c : Coef a H (s*b) → R)
    (S : Strands F t r a b) (f : F.V ↪ Vertex q a R)
    (hf : ∀ i, (fieldGraph q c).Adj (f (F.src i)) (f (F.dst i)))
    (priv : Fin a) (m : Slot q a) (z : Fin s → R) (hz : Function.Injective z)
    (hm : ∀ i, z i ∈ univ.image (fun i ↦ (tagVertex S f priv i).2 m)) :
    Feasible (Nodes r s a) q c z := by
  choose pick _ hpick using fun i ↦ mem_image.mp (hm i)
  have hpi : Function.Injective pick := fun i j h ↦ hz ((hpick i).symm.trans (h ▸ hpick j))
  exact funext hpick ▸ selected_feasible c S f hf ⟨pick,hpi⟩ priv m

end
end E571.Lower
