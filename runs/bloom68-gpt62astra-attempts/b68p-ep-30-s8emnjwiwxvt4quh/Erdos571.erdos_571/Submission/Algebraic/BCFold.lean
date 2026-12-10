import Submission.Algebraic.BCRoots
namespace BC
open SimpleGraph

/-- Forget which page a vertex of the rooted power belongs to. -/
def foldVertex {r a t : ℕ} : Vertex r (t*a) → Vertex r a :=
  Sum.map id (fun k ↦ (finProdFinEquiv.symm k : Fin t × Fin a).2)

@[simp] theorem fold_slot {r a t : ℕ} (i : Fin t) (x : Vertex r a) :
    foldVertex (slot i x) = x := by
  cases x with
  | inl k => rfl
  | inr n => change Sum.inr (α := Fin r) (finProdFinEquiv.symm (finProdFinEquiv (i,n))).2 = .inr n; simp

/-- Root sharing preserves any coloring of the template. -/
def foldHom {r a : ℕ} (T : SimpleGraph (Vertex r a)) (t : ℕ) : power T t →g T where
  toFun := foldVertex
  map_rel' := by rintro _ _ ⟨i,x,y,hx,rfl,rfl⟩; simpa using hx

theorem power_bipartite {r a : ℕ} {T : SimpleGraph (Vertex r a)} (h : T.IsBipartite) (t : ℕ) :
    (power T t).IsBipartite := Colorable.of_hom (foldHom T t) h

end BC
