import FormalConjecturesUtil

/-! # Indexed finite patterns and rooted powers -/

namespace Erdos571

open SimpleGraph Function Fintype

/-- A simple graph with `r` distinguished independent roots, `a` nonroot vertices, and `b`
ordered (and individually oriented) edges. -/
structure Pattern (r a b : ℕ) where
  src : Fin b → Fin r ⊕ Fin a
  dst : Fin b → Fin r ⊕ Fin a
  loopless : ∀ e, src e ≠ dst e
  simple : Injective (fun e ↦ s(src e,dst e))
  nonroot_edge : ∀ e, (src e).isRight ∨ (dst e).isRight

namespace Pattern
variable {r a b : ℕ}

abbrev Site (r a : ℕ) (I : Type*) := Fin r ⊕ I × Fin a

def branch {I : Type*} (i : I) : Fin r ⊕ Fin a ↪ Site r a I :=
  (Function.Embedding.refl _).sumMap ⟨fun v ↦ (i, v), by intro u v h; exact congrArg Prod.snd h⟩

@[simp] theorem branch_root {I : Type*} (i : I) (z : Fin r) :
    (branch (a := a) i) (.inl z) = .inl z := rfl
@[simp] theorem branch_inner {I : Type*} (i : I) (v : Fin a) :
    (branch (r := r) i) (.inr v) = .inr (i,v) := rfl

def edges (P : Pattern r a b) {I : Type*} (t : I × Fin b) : Sym2 (Site r a I) :=
  s(branch t.1 (P.src t.2), branch t.1 (P.dst t.2))

def power (P : Pattern r a b) (I : Type*) : SimpleGraph (Site r a I) :=
  fromEdgeSet (Set.range (edges P))

theorem branch_adj (P : Pattern r a b) {I : Type*} (i : I) (e : Fin b) :
    (P.power I).Adj (branch i (P.src e)) (branch i (P.dst e)) :=
  ⟨⟨(i,e), rfl⟩, (branch i).injective.ne (P.loopless e)⟩

/-- The nonroot end ensures that edges from different branches never coincide. -/
theorem edges_injective (P : Pattern r a b) (I : Type*) : Injective (P.edges (I := I)) := by
  rintro ⟨i,e⟩ ⟨j,e'⟩ h
  let forget : Site r a I → Fin r ⊕ Fin a := Sum.map id Prod.snd
  have hf l (x : Fin r ⊕ Fin a) : forget (branch l x) = x := by cases x <;> rfl
  have h' := congrArg (Sym2.map forget) h
  simp only [edges, Sym2.map_mk, hf] at h'
  obtain rfl := P.simple h'
  simp only [edges, Sym2.eq_iff] at h
  have hind {x y : Fin r ⊕ Fin a} (hx : x.isRight) (heq : branch i x = branch j y) : i = j := by
    cases x <;> simp_all only [Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, branch_inner]
    cases y <;> simp_all only [branch_root, branch_inner, Sum.inr.injEq, Prod.mk.injEq, Sum.inr_ne_inl]
  have hi : i = j := by
    rcases P.nonroot_edge e with hl|hr <;> rcases h with h|h
    · exact hind hl h.1
    · exact hind hl h.1
    · exact hind hr h.2
    · exact hind hr h.2
  cases hi; rfl

def rebranch {I I' : Type*} (ι : I ↪ I') : Site r a I ↪ Site r a I' :=
  (Function.Embedding.refl _).sumMap (ι.prodMap (Function.Embedding.refl _))

@[simp] theorem rebranch_apply_branch {I I' : Type*} (ι : I ↪ I') (i : I) (x : Fin r ⊕ Fin a) :
    rebranch ι (branch i x) = branch (ι i) x := by cases x <;> rfl

def includeCopy (P : Pattern r a b) {I I' : Type*} (ι : I ↪ I') : (P.power I).Copy (P.power I') :=
  ⟨⟨rebranch ι, fun {x y} h ↦ by
    obtain ⟨⟨⟨i,e⟩, he⟩, hne⟩ := (fromEdgeSet_adj ..).mp h
    refine (fromEdgeSet_adj ..).mpr ⟨⟨(ι i,e), ?_⟩, (rebranch ι).injective.ne hne⟩
    simpa only [edges, Sym2.map_mk, rebranch_apply_branch] using congrArg (Sym2.map (rebranch ι)) he
    ⟩, (rebranch ι).injective⟩

theorem power_no_isolates (P : Pattern r a b) (h : ∀ v, ∃ e, P.src e = v ∨ P.dst e = v)
    (I : Type*) [Nonempty I] (v : Site r a I) : ∃ w, (P.power I).Adj v w := by
  have ⟨i,x,heq⟩ : ∃ i x, branch i x = v := by
    cases v with
    | inl root => exact ⟨Classical.arbitrary I,.inl root,rfl⟩
    | inr z => exact ⟨z.1,.inr z.2,rfl⟩
  obtain ⟨e, h|h⟩ := h x
  · exact ⟨_, heq ▸ h ▸ P.branch_adj i e⟩
  · exact ⟨_, heq ▸ h ▸ (P.branch_adj i e).symm⟩

end Pattern
end Erdos571
