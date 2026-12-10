import FormalConjecturesUtil

/-! # Powers of a rooted graph
The vertices in `R` are shared by all copies of `T`; the vertices in `A` are tagged by the copy index.
-/
namespace Erdos571.RootPower
open SimpleGraph
variable {R A : Type*} {s n : ℕ}

def vertexMap (i : Fin n) : (R ⊕ A) ↪ (R ⊕ Fin n × A) :=
  (Function.Embedding.refl R).sumMap (Function.Embedding.sectR i A)
@[simp] theorem vertexMap_inl (i : Fin n) (r : R) :
    vertexMap i (.inl r : R ⊕ A) = .inl r := rfl
@[simp] theorem vertexMap_inr (i : Fin n) (a : A) :
    vertexMap i (.inr a : R ⊕ A) = .inr (i, a) := rfl

def graph (T : SimpleGraph (R ⊕ A)) (l : ℕ) : SimpleGraph (R ⊕ Fin l × A) :=
  ⨆ i : Fin l, T.map (vertexMap i)
theorem graph_adj {T : SimpleGraph (R ⊕ A)} {u v : R ⊕ Fin n × A} :
    (graph T n).Adj u v ↔ ∃ (i : Fin n) (x y : R ⊕ A),
      T.Adj x y ∧ vertexMap i x = u ∧ vertexMap i y = v := by
  simp only [graph, iSup_adj, map_adj]

def inclCopy (T : SimpleGraph (R ⊕ A)) {l : ℕ} (i : Fin l) : Copy T (graph T l) where
  toHom := ⟨vertexMap i, fun h ↦ graph_adj.mpr ⟨i, _, _, h, rfl, rfl⟩⟩
  injective' := (vertexMap i).injective
@[simp] theorem inclCopy_apply (T : SimpleGraph (R ⊕ A)) (i : Fin n) (x : R ⊕ A) :
    inclCopy T i x = vertexMap i x := rfl

def reindexMap (j : Fin s ↪ Fin n) : (R ⊕ Fin s × A) ↪ (R ⊕ Fin n × A) :=
  (Function.Embedding.refl R).sumMap (j.prodMap (Function.Embedding.refl A))
@[simp] theorem reindexMap_inl (j : Fin s ↪ Fin n) (r : R) :
    reindexMap j (.inl r : R ⊕ Fin s × A) = .inl r := rfl
@[simp] theorem reindexMap_inr (j : Fin s ↪ Fin n) (p : Fin s × A) :
    reindexMap j (.inr p : R ⊕ Fin s × A) = .inr (j p.1, p.2) := rfl
@[simp] theorem reindexMap_vertexMap (j : Fin s ↪ Fin n) (i : Fin s) (x : R ⊕ A) :
    reindexMap j (vertexMap i x) = vertexMap (j i) x := by cases x <;> rfl

def reindexCopy (T : SimpleGraph (R ⊕ A)) (j : Fin s ↪ Fin n) :
    Copy (graph T s) (graph T n) where
  toHom := {
    toFun := reindexMap j
    map_rel' := by
      intro u v huv
      obtain ⟨i, x, y, hxy, rfl, rfl⟩ := graph_adj.mp huv
      rw [reindexMap_vertexMap, reindexMap_vertexMap]
      exact graph_adj.mpr ⟨j i,_,_,hxy,rfl,rfl⟩ }
  injective' := (reindexMap j).injective

@[simp] theorem reindexCopy_apply (T : SimpleGraph (R ⊕ A)) (j : Fin s ↪ Fin n)
    (v : R ⊕ Fin s × A) : reindexCopy T j v = reindexMap j v := rfl

def foldHom (T : SimpleGraph (R ⊕ A)) (l : ℕ) : graph T l →g T where
  toFun := Sum.map id Prod.snd
  map_rel' := by
    intro u v huv
    obtain ⟨i, x, y, hxy, rfl, rfl⟩ := graph_adj.mp huv
    cases x <;> cases y <;> exact hxy

theorem isBipartite (T : SimpleGraph (R ⊕ A)) (l : ℕ) (hT : T.IsBipartite) :
    (graph T l).IsBipartite := Colorable.of_hom (foldHom T l) hT

@[simp] theorem inclCopy_mapEdgeSet_val (T : SimpleGraph (R ⊕ A)) (i : Fin n) (e : T.edgeSet) :
    ((inclCopy T i).mapEdgeSet e).val = Sym2.map (vertexMap i) e.val := rfl

theorem exists_inr_mem_edge (T : SimpleGraph (R ⊕ A)) (h : ∀ u v : R, ¬ T.Adj (.inl u) (.inl v))
    (e : T.edgeSet) : ∃ a : A, Sum.inr a ∈ e.val := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    cases x with
    | inr a => exact ⟨a, Sym2.mem_mk_left _ _⟩
    | inl r =>
      cases y with
      | inl t => exact (h r t he).elim
      | inr a => exact ⟨a, Sym2.mem_mk_right _ _⟩

def edgeMap (T : SimpleGraph (R ⊕ A)) (h : ∀ u v : R, ¬ T.Adj (.inl u) (.inl v)) (s : ℕ) :
    (Fin s × T.edgeSet) ↪ (graph T s).edgeSet where
  toFun p := (inclCopy T p.1).mapEdgeSet p.2
  inj' := by
    rintro ⟨i, e⟩ ⟨j, f⟩ heq
    change (inclCopy T i).mapEdgeSet e = (inclCopy T j).mapEdgeSet f at heq
    have hv : Sym2.map (vertexMap i) e.val = Sym2.map (vertexMap j) f.val := congrArg Subtype.val heq
    obtain ⟨a, ha⟩ := exists_inr_mem_edge T h e
    have hm : Sum.inr (i, a) ∈ Sym2.map (vertexMap i) e.val := Sym2.mem_map.mpr ⟨.inr a, ha, rfl⟩
    rw [hv] at hm
    obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
    cases x with
    | inl r => cases hx
    | inr b =>
      have hji : j = i := congrArg Prod.fst (Sum.inr.inj hx)
      subst j
      exact congrArg (Prod.mk i) ((inclCopy T i).mapEdgeSet.injective heq)
@[simp] theorem edgeMap_apply (T : SimpleGraph (R ⊕ A)) (h : ∀ u v : R, ¬ T.Adj (.inl u) (.inl v))
    (s : ℕ) (p : Fin s × T.edgeSet) : edgeMap T h s p = (inclCopy T p.1).mapEdgeSet p.2 := rfl
@[simp] theorem edgeMap_val (T : SimpleGraph (R ⊕ A)) (h : ∀ u v : R, ¬ T.Adj (.inl u) (.inl v))
    (s : ℕ) (p : Fin s × T.edgeSet) : (edgeMap T h s p).val = Sym2.map (vertexMap p.1) p.2.val := rfl
end Erdos571.RootPower
