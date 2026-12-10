import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Disjoint rooted powers

In a rooted power the copies of the template share their roots, but each copy has
its own nonroot vertices. The edges are the union of the edges of these copies.
-/

namespace Erdos571

open SimpleGraph

/-- Vertices of `t` petals, each with `a` private vertices and the same `r` roots. -/
abbrev PetalV (r a t : ℕ) := Fin r ⊕ (Fin t × Fin a)

/-- Include the template at petal `i`, fixing the roots. -/
def petalIncl (r a : ℕ) {t : ℕ} (i : Fin t) : Fin r ⊕ Fin a ↪ PetalV r a t :=
  (Function.Embedding.refl _).sumMap (.sectR i _)

variable {r a s t : ℕ}

@[simp] theorem petalIncl_inl (i : Fin t) (x : Fin r) :
    petalIncl r a i (.inl x) = .inl x := rfl

@[simp] theorem petalIncl_inr (i : Fin t) (x : Fin a) :
    petalIncl r a i (.inr x) = .inr (i, x) := rfl

/-- The union of `t` copies of `T`, identified only at their roots. -/
noncomputable def rootedPower (T : SimpleGraph (Fin r ⊕ Fin a)) (t : ℕ) :
    SimpleGraph (PetalV r a t) :=
  ⨆ i : Fin t, T.map (petalIncl r a i)

variable (T : SimpleGraph (Fin r ⊕ Fin a))

/-- Two vertices are adjacent exactly when they are the images of an edge in one petal. -/
theorem rootedPower_adj {u v : PetalV r a t} :
    (rootedPower T t).Adj u v ↔ ∃ (i : Fin t) (x y : Fin r ⊕ Fin a),
      T.Adj x y ∧ petalIncl r a i x = u ∧ petalIncl r a i y = v := by
  simp only [rootedPower, iSup_adj, SimpleGraph.map_adj]

/-- Each petal gives a copy of the template in the power. -/
def petalInclCopy (i : Fin t) : T.Copy (rootedPower T t) where
  toHom := ⟨petalIncl r a i, fun {x y} h => (rootedPower_adj T).2 ⟨i, x, y, h, rfl, rfl⟩⟩
  injective' := (petalIncl r a i).injective

@[simp] theorem petalInclCopy_apply (i : Fin t) (v : Fin r ⊕ Fin a) :
    petalInclCopy T i v = petalIncl r a i v := rfl

/-- Forgetting the petal index gives a graph homomorphism back to the template. -/
def rootedPowerFold (t : ℕ) : rootedPower T t →g T where
  toFun := Sum.map id Prod.snd
  map_rel' {u v} h := by
    obtain ⟨i, x, y, hxy, rfl, rfl⟩ := (rootedPower_adj T).1 h
    cases x <;> cases y <;> exact hxy

@[simp] theorem rootedPowerFold_petalIncl (i : Fin t) (v : Fin r ⊕ Fin a) :
    rootedPowerFold T t (petalIncl r a i v) = v := by cases v <;> rfl

/-- Pull the template's bipartite coloring back along the fold. -/
theorem rootedPower_isBipartite {T : SimpleGraph (Fin r ⊕ Fin a)} (hT : T.IsBipartite)
    (t : ℕ) : (rootedPower T t).IsBipartite :=
  Colorable.of_hom (rootedPowerFold T t) hT

/-- Reindexing petals along an injection gives a copy and fixes all roots. -/
def rootedPower_subCopy (ι : Fin s ↪ Fin t) : (rootedPower T s).Copy (rootedPower T t) :=
  let e : PetalV r a s ↪ PetalV r a t :=
    (Function.Embedding.refl _).sumMap (ι.prodMap (.refl _))
  { toHom :=
      { toFun := e
        map_rel' := by
          intro u v h
          obtain ⟨i, x, y, hxy, rfl, rfl⟩ := (rootedPower_adj T).1 h
          apply (rootedPower_adj T).2
          refine ⟨ι i, x, y, hxy, ?_, ?_⟩
          · cases x <;> rfl
          · cases y <;> rfl }
    injective' := e.injective }

@[simp] theorem rootedPower_subCopy_inl (ι : Fin s ↪ Fin t) (x : Fin r) :
    rootedPower_subCopy T ι (.inl x) = .inl x := rfl

@[simp] theorem rootedPower_subCopy_inr (ι : Fin s ↪ Fin t) (p : Fin s × Fin a) :
    rootedPower_subCopy T ι (.inr p) = .inr (ι p.1, p.2) := rfl

@[simp] theorem rootedPower_subCopy_petalIncl (ι : Fin s ↪ Fin t) (i : Fin s) (v : Fin r ⊕ Fin a) :
    rootedPower_subCopy T ι (petalIncl r a i v) = petalIncl r a (ι i) v := by cases v <;> rfl

/-- In particular, every power edge comes from an edge of the template. -/
theorem rootedPower_edgeSet (t : ℕ) :
    (rootedPower T t).edgeSet = ⋃ i : Fin t, (petalIncl r a i).sym2Map '' T.edgeSet := by
  simp only [rootedPower, edgeSet_iSup, edgeSet_map]

private theorem exists_nonroot_mem_edge (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y))
    (e : Sym2 (Fin r ⊕ Fin a)) (he : e ∈ T.edgeSet) : ∃ x : Fin a, Sum.inr x ∈ e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    cases u with
    | inl x =>
      cases v with
      | inl y => exact (hroot x y he).elim
      | inr y => exact ⟨y, Sym2.mem_mk_right _ _⟩
    | inr x => exact ⟨x, Sym2.mem_mk_left _ _⟩

/-- When there are no root-root edges, each edge belongs to a unique petal, so
its data consist of a petal index and an edge of the template. -/
noncomputable def rootedPower_edgeEquiv (t : ℕ) (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y)) :
    (Fin t × T.edgeSet) ≃ (rootedPower T t).edgeSet :=
  Equiv.ofBijective (fun p : Fin t × T.edgeSet => (petalInclCopy T p.1).mapEdgeSet p.2) <| by
    constructor
    · rintro ⟨i, e⟩ ⟨j, f⟩ h
      have heq : Sym2.map (petalIncl r a i) e.val = Sym2.map (petalIncl r a j) f.val :=
        congrArg Subtype.val h
      -- A nonroot endpoint remembers its petal index, even for an unordered edge.
      obtain ⟨x, hx⟩ := exists_nonroot_mem_edge T hroot e.val e.property
      have hm : Sum.inr (i, x) ∈ Sym2.map (petalIncl r a j) f.val := by
        rw [← heq]
        exact Sym2.mem_map.mpr ⟨.inr x, hx, rfl⟩
      obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hm
      have hji : j = i := by
        cases y with
        | inl => simp at hy
        | inr => exact congrArg Prod.fst (Sum.inr.inj hy)
      subst j
      exact Prod.ext rfl ((petalInclCopy T i).mapEdgeSet.injective h)
    · rintro ⟨e, he⟩
      rw [rootedPower_edgeSet] at he
      obtain ⟨i, f, hf, rfl⟩ := Set.mem_iUnion.mp he
      exact ⟨(i, ⟨f, hf⟩), rfl⟩

@[simp] theorem rootedPower_edgeEquiv_apply (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y))
    (i : Fin t) (e : T.edgeSet) :
    rootedPower_edgeEquiv T t hroot (i, e) = (petalInclCopy T i).mapEdgeSet e := rfl

/-- There is no overcounting in the union of the petals' edges if the roots are independent. -/
theorem rootedPower_edgeCard (t : ℕ) (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y)) :
    Nat.card (rootedPower T t).edgeSet = t * Nat.card T.edgeSet := by
  rw [← Nat.card_congr (rootedPower_edgeEquiv T t hroot), Nat.card_prod, Nat.card_fin]

end Erdos571
