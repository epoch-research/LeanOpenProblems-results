import Submission.EG.Toolbox

/-! Closing a nontrivial base path through a disjoint palette. A singleton
vertex list in the palette contributes no edges, but still closes a simple
cycle by the two spokes at distinct base ends. -/

namespace EG.Peeling
open Finset

private theorem pedges_append {p q : List ℕ} {u v : ℕ}
    (hu : p.getLast? = some u) (hv : q.head? = some v) :
    pedges (p ++ q) = pedges p ∪ {s(u,v)} ∪ pedges q := by
  obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp hv
  induction p with
  | nil => simp at hu
  | cons x p ih =>
    cases p with
    | nil =>
      have hx : x = u := by simpa using hu
      subst u; simp [pedges]
    | cons y p =>
      have hy : (y :: p).getLast? = some u := hu
      change insert s(x,y) (pedges ((y :: p) ++ v :: q)) =
        insert s(x,y) (pedges (y :: p)) ∪ {s(u,v)} ∪ pedges (v :: q)
      rw [ih hy]; simp only [insert_union]

/-- Exact edges of the cycle, including the case `a = b` (a zero-edge join). -/
theorem closed_piece {U H : Vs} {F K : Ed} {x y a b : ℕ} {p q : List ℕ}
    (hd : Disjoint U H) (hp : IsPath U F x y p) (hxy : x ≠ y)
    (hq : IsPath H K b a q) : Piece (pedges p ∪ {s(x,a), s(y,b)} ∪ pedges q) := by
  obtain ⟨hh,hl,hn,hv,_⟩ := hp
  obtain ⟨qh,ql,qn,qv,_⟩ := hq
  have hnd : (p ++ q).Nodup := by
    refine List.nodup_append.mpr ⟨hn,qn,?_⟩
    rintro z hz w hw rfl
    exact disjoint_left.mp hd (hv (List.mem_toFinset.mpr hz)) (qv (List.mem_toFinset.mpr hw))
  have hlast : (p ++ q).getLast? = some a := by simp [List.getLast?_append,ql]
  have hcycle : pedges ((p ++ q) ++ [x]) = pedges p ∪ {s(x,a), s(y,b)} ∪ pedges q := by
    rw [pedges_append hlast (show [x].head? = some x from rfl), pedges_append hl qh]
    rw [Sym2.eq_swap (a := a) (b := x)]
    ext e; simp only [pedges, mem_union, mem_insert, mem_singleton, notMem_empty, or_false]; tauto
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hh
  refine Or.inr ⟨x,t ++ q,hnd,?_,hcycle.symm⟩
  have ht : t ≠ [] := by rintro rfl; apply hxy; simpa using hl
  have hqne : q ≠ [] := List.ne_nil_of_mem (List.mem_of_head? qh)
  have := List.length_pos_iff.mpr ht
  have := List.length_pos_iff.mpr hqne
  rw [List.length_append]; omega

end EG.Peeling
