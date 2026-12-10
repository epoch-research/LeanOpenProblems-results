import Submission.AlgGraph

/-! A graph copy gives one distinct query for every edge. Reindexing private
petals keeps all root positions fixed. -/
namespace E571.Alg
open Function SimpleGraph
noncomputable section

private theorem oriented_inj (A : Shape) (l r : A.E → A.V)
    (hor : ∀ e, (l e = A.src e ∧ r e = A.dst e) ∨ (l e = A.dst e ∧ r e = A.src e)) :
    Injective (fun e => (l e,r e)) := by
  intro e f h
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  change l e = l f at hl
  change r e = r f at hr
  rcases hor e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hor f with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
    rw [h₁,h₃] at hl <;> rw [h₂,h₄] at hr
  · exact A.pair_inj (Prod.ext hl hr)
  · simpa using congrArg A.side hl
  · simpa using congrArg A.side hl
  · exact A.pair_inj (Prod.ext hr hl)

/-- Orient each embedded edge by a successful direction of the head test.
Coincident queries give both the same source and the same destination. -/
theorem copy_queries (P : Rooted) (A : Shape) {K : Type*} [Field K] (θ : I P → K)
    (f : Copy A.graph (graph P θ)) :
    ∃ (q : A.E → Z P → A.V × W P) (y : A.E → Head P → A.V × W P),
      let v := fun c : A.V × W P => coord P (f c.1) c.2
      Injective (fun e z => v (q e z)) ∧
        ∀ e h, ∑ j, θ (h,j) * mon (fun z => v (q e z)) j = v (y e h) := by
  classical
  have orient (e : A.E) : ∃ l r : A.V,
      ((l = A.src e ∧ r = A.dst e) ∨ (l = A.dst e ∧ r = A.src e)) ∧
      (f r).1 = phi P θ (f l) (f r).2 := by
    have he : A.graph.Adj (A.src e) (A.dst e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    rcases (f.toHom.map_rel' he).2 with hh|hh
    · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,hh⟩
    · exact ⟨_,_,Or.inr ⟨rfl,rfl⟩,hh⟩
  choose l r hor hed using orient
  let q (e : A.E) : Z P → A.V × W P := Sum.elim (fun z => (l e,z)) (fun z => (r e,.inr z))
  let y (e : A.E) (h : Head P) : A.V × W P := (r e,.inl h)
  let v (c : A.V × W P) := coord P (f c.1) c.2
  have hq (e) : (fun z => v (q e z)) = query P (f (l e)) (f (r e)).2 := by
    funext z; cases z <;> rfl
  refine ⟨q,y,?_,?_⟩
  · intro e e' h
    have hl : f (l e) = f (l e') := Prod.ext (funext fun i => congrFun h (.inl (.inl i)))
      (funext fun i => congrFun h (.inl (.inr i)))
    have ht : (f (r e)).2 = (f (r e')).2 := funext fun i => congrFun h (.inr i)
    have hr : f (r e) = f (r e') := Prod.ext (by rw [hed,hed,hl,ht]) ht
    exact oriented_inj A l r hor (Prod.ext (f.injective hl) (f.injective hr))
  · intro e h
    change ∑ j, θ (h,j) * mon (fun z => v (q e z)) j = (f (r e)).1 h
    rw [hq, hed]; rfl

/-- Inject any ordered list of disjoint petals into a larger power. -/
def petalCopy (P : Rooted) {m n : ℕ} (i : Fin m ↪ Fin n) :
    Copy (P.power m).graph (P.power n).graph := by
  let g : P.PV m ↪ P.PV n := (Function.Embedding.refl P.R).sumMap (i.prodMap (.refl P.U))
  have hp (k : Fin m) (v : P.V) : g (P.place k v) = P.place (i k) v := by
    classical dsimp [Rooted.place]; split <;> rfl
  refine ⟨⟨g,?_⟩,g.injective⟩
  intro x y he
  rcases he with ⟨⟨k,e⟩,⟨hs,hd⟩|⟨hs,hd⟩⟩
  · exact ⟨(i k,e),Or.inl ⟨(hp k _).symm.trans (congrArg g hs), (hp k _).symm.trans (congrArg g hd)⟩⟩
  · exact ⟨(i k,e),Or.inr ⟨(hp k _).symm.trans (congrArg g hs), (hp k _).symm.trans (congrArg g hd)⟩⟩

@[simp] theorem petalCopy_inr (P : Rooted) {m n : ℕ} (i : Fin m ↪ Fin n) (k : Fin m) (u : P.U) :
    petalCopy P i (Sum.inr (k,u)) = Sum.inr (i k,u) := rfl

end
end E571.Alg
