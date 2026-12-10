import FormalConjecturesUtil

/-!
# Powers of graphs with independent roots

For a graph `F` on `R ⊕ U`, the graph `power F P` consists of copies of the
nonroot vertices `U`, indexed by `P`, with all copies of each root in `R`
identified. There are no root-root edges and no edges between different
petals. The construction and its folding homomorphism do not require any
hypothesis on `F`. The assumption `RootsIndependent F` makes each petal an
induced copy of `F` and makes the edge set a product of `P` with `F.edgeSet`.

All constructions allow empty root, nonroot, and index types.
-/

namespace Erdos571.RootedGraph

open SimpleGraph

universe uR uU uP

variable {R : Type uR} {U : Type uU} {P : Type uP}

/-- The designated roots of `F` form an independent set. -/
def RootsIndependent (F : SimpleGraph (R ⊕ U)) : Prop :=
  ∀ r s : R, ¬ F.Adj (.inl r) (.inl s)

/-- Glue `P` copies of the nonroot part of `F` along the common roots.
Root-root edges are omitted, even when they occur in `F`. -/
def power (F : SimpleGraph (R ⊕ U)) (P : Type uP) :
    SimpleGraph (R ⊕ (P × U)) where
  Adj
    | .inl _, .inl _ => False
    | .inl r, .inr (_, u) => F.Adj (.inl r) (.inr u)
    | .inr (_, u), .inl r => F.Adj (.inr u) (.inl r)
    | .inr (p, u), .inr (q, v) => p = q ∧ F.Adj (.inr u) (.inr v)
  symm.symm := by
    rintro (r | ⟨p, u⟩) (s | ⟨q, v⟩) h
    · exact h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := by
    rintro (r | ⟨p, u⟩) h
    · exact h
    · exact F.irrefl h.2

instance instDecidableRelPower [DecidableEq P] (F : SimpleGraph (R ⊕ U))
    [DecidableRel F.Adj] : DecidableRel (power F P).Adj := by
  rintro (r | ⟨p, u⟩) (s | ⟨q, v⟩) <;> dsimp [power] <;> infer_instance

@[simp] theorem power_adj_root_root (F : SimpleGraph (R ⊕ U)) (r s : R) :
    ¬ (power F P).Adj (.inl r) (.inl s) := not_false

@[simp] theorem power_adj_root_nonroot (F : SimpleGraph (R ⊕ U))
    (r : R) (p : P) (u : U) :
    (power F P).Adj (.inl r) (.inr (p, u)) ↔ F.Adj (.inl r) (.inr u) := Iff.rfl

@[simp] theorem power_adj_nonroot_root (F : SimpleGraph (R ⊕ U))
    (p : P) (u : U) (r : R) :
    (power F P).Adj (.inr (p, u)) (.inl r) ↔ F.Adj (.inr u) (.inl r) := Iff.rfl

@[simp] theorem power_adj_nonroot_nonroot (F : SimpleGraph (R ⊕ U))
    (p q : P) (u v : U) :
    (power F P).Adj (.inr (p, u)) (.inr (q, v)) ↔
      p = q ∧ F.Adj (.inr u) (.inr v) := Iff.rfl

theorem rootsIndependent_power (F : SimpleGraph (R ⊕ U)) :
    RootsIndependent (power F P) := fun _ _ => not_false

theorem not_adj_of_ne (F : SimpleGraph (R ⊕ U)) {p q : P} (hpq : p ≠ q)
    (u v : U) : ¬ (power F P).Adj (.inr (p, u)) (.inr (q, v)) :=
  fun h => hpq h.1

/-- Collapse every nonroot vertex to its original vertex in `F`. -/
def foldVertex : R ⊕ (P × U) → R ⊕ U
  | .inl r => .inl r
  | .inr (_, u) => .inr u

@[simp] theorem foldVertex_root (r : R) :
    foldVertex (P := P) (.inl r) = (Sum.inl r : R ⊕ U) := rfl

@[simp] theorem foldVertex_nonroot (p : P) (u : U) :
    foldVertex (R := R) (.inr (p, u)) = (Sum.inr u : R ⊕ U) := rfl

/-- The folding map is a graph homomorphism, without a root-independence assumption. -/
def foldHom (F : SimpleGraph (R ⊕ U)) (P : Type uP) : power F P →g F where
  toFun := foldVertex
  map_rel' := by
    rintro (r | ⟨p, u⟩) (s | ⟨q, v⟩) h
    · exact h.elim
    · exact h
    · exact h
    · exact h.2

@[simp] theorem foldHom_apply (F : SimpleGraph (R ⊕ U)) (x : R ⊕ (P × U)) :
    foldHom F P x = foldVertex x := rfl

/-- Colorings pull back along the folding map. -/
theorem colorable_power (F : SimpleGraph (R ⊕ U)) {n : ℕ} (hF : F.Colorable n) :
    (power F P).Colorable n :=
  hF.of_hom (foldHom F P)

/-- Gluing independent-root petals preserves bipartiteness; in fact root independence
is not needed for this direction. -/
theorem isBipartite_power (F : SimpleGraph (R ⊕ U)) (hF : F.IsBipartite) :
    (power F P).IsBipartite :=
  colorable_power F hF

/-- Include the vertices of `F` in the petal indexed by `p`. -/
def petalVertex (p : P) : R ⊕ U → R ⊕ (P × U)
  | .inl r => .inl r
  | .inr u => .inr (p, u)

@[simp] theorem petalVertex_root (p : P) (r : R) :
    petalVertex (U := U) p (.inl r) = .inl r := rfl

@[simp] theorem petalVertex_nonroot (p : P) (u : U) :
    petalVertex (R := R) p (.inr u) = .inr (p, u) := rfl

@[simp] theorem foldVertex_petalVertex (p : P) (x : R ⊕ U) :
    foldVertex (petalVertex p x) = x := by
  cases x <;> rfl

theorem petalVertex_injective (p : P) :
    Function.Injective (petalVertex (R := R) (U := U) p) :=
  (show Function.LeftInverse foldVertex (petalVertex p) from
    foldVertex_petalVertex p).injective

/-- Each petal is an induced copy of the base graph when the roots are independent. -/
def petalEmbedding (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F) (p : P) :
    F ↪g power F P where
  toFun := petalVertex p
  inj' := petalVertex_injective p
  map_rel_iff' := by
    rintro (r | u) (s | v) <;> simp [petalVertex]
    exact hF r s

@[simp] theorem petalEmbedding_apply (F : SimpleGraph (R ⊕ U))
    (hF : RootsIndependent F) (p : P) (x : R ⊕ U) :
    petalEmbedding F hF p x = petalVertex p x := rfl

/-- The corresponding injective graph homomorphism (not just induced containment). -/
def petalCopy (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F) (p : P) :
    SimpleGraph.Copy F (power F P) :=
  (petalEmbedding F hF p).toCopy

@[simp] theorem petalCopy_apply (F : SimpleGraph (R ⊕ U))
    (hF : RootsIndependent F) (p : P) (x : R ⊕ U) :
    petalCopy F hF p x = petalVertex p x := rfl

@[simp] theorem foldHom_petalEmbedding (F : SimpleGraph (R ⊕ U))
    (hF : RootsIndependent F) (p : P) (x : R ⊕ U) :
    foldHom F P (petalEmbedding F hF p x) = x :=
  foldVertex_petalVertex p x

theorem isContained_power (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F)
    [Nonempty P] : F.IsContained (power F P) :=
  ⟨petalCopy F hF (Classical.choice ‹Nonempty P›)⟩

theorem isIndContained_power (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F)
    [Nonempty P] : F.IsIndContained (power F P) :=
  ⟨petalEmbedding F hF (Classical.choice ‹Nonempty P›)⟩

/-- For a nonempty family of petals, colorability is exactly that of the base graph. -/
theorem colorable_power_iff (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F)
    [Nonempty P] (n : ℕ) : (power F P).Colorable n ↔ F.Colorable n := by
  constructor
  · intro h
    exact h.of_hom (petalEmbedding F hF (Classical.choice ‹Nonempty P›)).toHom
  · exact colorable_power F

theorem isBipartite_power_iff (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F)
    [Nonempty P] : (power F P).IsBipartite ↔ F.IsBipartite :=
  colorable_power_iff F hF 2

/- ## Edges and cardinalities -/

/-- Every edge belongs to a unique petal and projects to an edge of `F`.
This equivalence does not require any finiteness assumptions. -/
def edgeEquiv (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F) (P : Type uP) :
    (power F P).edgeSet ≃ P × F.edgeSet where
  toFun := fun ⟨e, he⟩ =>
    e.fromRelNdrec (sym := (power F P).symm) he (fun
      | .inl _, .inl _, h => False.elim h
      | .inl r, .inr (p, u), h => (p, ⟨s(.inl r, .inr u), h⟩)
      | .inr (p, u), .inl r, h => (p, ⟨s(.inr u, .inl r), h⟩)
      | .inr (p, u), .inr (_, v), h => (p, ⟨s(.inr u, .inr v), h.2⟩)) (by
        rintro (r | ⟨p, u⟩) (s | ⟨q, v⟩) h
        · exact h.elim
        · exact Prod.ext rfl (Subtype.ext Sym2.eq_swap)
        · exact Prod.ext rfl (Subtype.ext Sym2.eq_swap)
        · exact Prod.ext h.1 (Subtype.ext Sym2.eq_swap))
  invFun := fun ⟨p, e⟩ => (petalEmbedding F hF p).mapEdgeSet e
  left_inv := by
    rintro ⟨⟨r | ⟨p, u⟩, s | ⟨q, v⟩⟩, h⟩
    · exact h.elim
    · rfl
    · rfl
    · rcases h with ⟨rfl, h⟩
      rfl
  right_inv := by
    rintro ⟨p, ⟨⟨r | u, s | v⟩, h⟩⟩
    · exact (hF r s h).elim
    · rfl
    · rfl
    · rfl

@[simp] theorem edgeEquiv_symm_apply (F : SimpleGraph (R ⊕ U))
    (hF : RootsIndependent F) (p : P) (e : F.edgeSet) :
    (edgeEquiv F hF P).symm (p, e) = (petalEmbedding F hF p).mapEdgeSet e := rfl

@[simp] theorem edgeEquiv_petal (F : SimpleGraph (R ⊕ U))
    (hF : RootsIndependent F) (p : P) (e : F.edgeSet) :
    edgeEquiv F hF P ((petalEmbedding F hF p).mapEdgeSet e) = (p, e) :=
  (edgeEquiv F hF P).apply_symm_apply (p, e)

/-- The edge component of `edgeEquiv` is the map induced by folding. -/
theorem edgeEquiv_snd (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F)
    (e : (power F P).edgeSet) :
    (edgeEquiv F hF P e).2 = (foldHom F P).mapEdgeSet e := by
  rcases e with ⟨⟨r | ⟨p, u⟩, s | ⟨q, v⟩⟩, h⟩
  · exact h.elim
  · rfl
  · rfl
  · rfl

/-- Edges in distinct petals are distinct, even if they share a root. -/
theorem petal_edge_eq_iff (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F)
    (p q : P) (e f : F.edgeSet) :
    (petalEmbedding F hF p).mapEdgeSet e = (petalEmbedding F hF q).mapEdgeSet f ↔
      p = q ∧ e = f := by
  constructor
  · intro h
    have := congrArg (edgeEquiv F hF P) h
    simpa only [edgeEquiv_petal, Prod.mk.injEq] using this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The power has `r + p * a` vertices. -/
theorem card_vertex (R : Type uR) (U : Type uU) (P : Type uP)
    [Fintype R] [Fintype U] [Fintype P] :
    Fintype.card (R ⊕ (P × U)) =
      Fintype.card R + Fintype.card P * Fintype.card U := by
  simp only [Fintype.card_sum, Fintype.card_prod]

/-- A version of the vertex count requiring only finiteness, not enumerations. -/
theorem nat_card_vertex (R : Type uR) (U : Type uU) (P : Type uP)
    [Finite R] [Finite U] [Finite P] :
    Nat.card (R ⊕ (P × U)) = Nat.card R + Nat.card P * Nat.card U := by
  simp only [Nat.card_sum, Nat.card_prod]

/-- The edge count using `Nat.card`; the equivalence even makes this valid for
infinite types, with the usual convention that their `Nat.card` is zero. -/
theorem nat_card_edgeSet_power (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F)
    (P : Type uP) :
    Nat.card (power F P).edgeSet = Nat.card P * Nat.card F.edgeSet := by
  rw [Nat.card_congr (edgeEquiv F hF P), Nat.card_prod]

/-- Exact edge count; only the edge sets and the index type need enumerations. -/
theorem card_edgeSet_power (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F)
    (P : Type uP) [Fintype P] [Fintype F.edgeSet] [Fintype (power F P).edgeSet] :
    Fintype.card (power F P).edgeSet = Fintype.card P * Fintype.card F.edgeSet := by
  rw [Fintype.card_congr (edgeEquiv F hF P), Fintype.card_prod]

/-- Exact edge count in the `edgeFinset` notation used by extremal graph theory. -/
theorem card_edgeFinset_power (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F)
    (P : Type uP) [Fintype P] [Fintype F.edgeSet] [Fintype (power F P).edgeSet] :
    (power F P).edgeFinset.card = Fintype.card P * F.edgeFinset.card := by
  simp only [SimpleGraph.edgeFinset_card]
  exact card_edgeSet_power F hF P

/- ## Relabeling the finite power by `Fin` -/

section Finite

variable [Fintype R] [Fintype U]
variable (F : SimpleGraph (R ⊕ U)) (P : Type uP) [Fintype P]

/-- The rooted power relabeled by `Fin (r + p * a)`, using Mathlib's `overFin`. -/
noncomputable def powerOverFin :
    SimpleGraph (Fin (Fintype.card R + Fintype.card P * Fintype.card U)) :=
  (power F P).overFin (card_vertex R U P)

/-- Relabeling loses no graph structure. -/
noncomputable def powerOverFinIso : power F P ≃g powerOverFin F P :=
  (power F P).overFinIso (card_vertex R U P)

/-- The folding homomorphism after relabeling by `Fin`. -/
noncomputable def foldHomOverFin : powerOverFin F P →g F :=
  (foldHom F P).comp (powerOverFinIso F P).symm.toHom

/-- Every petal remains an induced copy after relabeling by `Fin`. -/
noncomputable def petalEmbeddingOverFin (hF : RootsIndependent F) (p : P) :
    F ↪g powerOverFin F P :=
  (powerOverFinIso F P).toEmbedding.comp (petalEmbedding F hF p)

@[simp] theorem foldHomOverFin_petalEmbeddingOverFin (hF : RootsIndependent F)
    (p : P) (x : R ⊕ U) :
    foldHomOverFin F P (petalEmbeddingOverFin F P hF p x) = x := by
  change foldHom F P ((powerOverFinIso F P).symm
    (powerOverFinIso F P (petalEmbedding F hF p x))) = x
  simp

theorem colorable_powerOverFin {n : ℕ} (hF : F.Colorable n) :
    (powerOverFin F P).Colorable n :=
  hF.of_hom (foldHomOverFin F P)

theorem isBipartite_powerOverFin (hF : F.IsBipartite) :
    (powerOverFin F P).IsBipartite :=
  colorable_powerOverFin F P hF

theorem colorable_powerOverFin_iff (hF : RootsIndependent F) [Nonempty P] (n : ℕ) :
    (powerOverFin F P).Colorable n ↔ F.Colorable n := by
  constructor
  · intro h
    exact h.of_hom (petalEmbeddingOverFin F P hF (Classical.choice ‹Nonempty P›)).toHom
  · exact colorable_powerOverFin F P

theorem isBipartite_powerOverFin_iff (hF : RootsIndependent F) [Nonempty P] :
    (powerOverFin F P).IsBipartite ↔ F.IsBipartite :=
  colorable_powerOverFin_iff F P hF 2

/-- The exact edge count is unchanged by passing to `Fin`. -/
theorem nat_card_edgeSet_powerOverFin (hF : RootsIndependent F) :
    Nat.card (powerOverFin F P).edgeSet = Fintype.card P * Nat.card F.edgeSet := by
  calc
    Nat.card (powerOverFin F P).edgeSet = Nat.card (power F P).edgeSet :=
      Nat.card_congr (powerOverFinIso F P).symm.mapEdgeSet
    _ = Fintype.card P * Nat.card F.edgeSet := by
      rw [nat_card_edgeSet_power F hF P, Nat.card_eq_fintype_card]

/-- The edge-finset form of the count on the relabeled power, for any choices
of edge enumerations. -/
theorem card_edgeFinset_powerOverFin [Fintype F.edgeSet]
    [Fintype (powerOverFin F P).edgeSet] (hF : RootsIndependent F) :
    (powerOverFin F P).edgeFinset.card = Fintype.card P * F.edgeFinset.card := by
  simpa only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using
    nat_card_edgeSet_powerOverFin F P hF

/-- A finite bipartite transfer witness, including the exact edge count and a copy
of the base graph whenever there is at least one petal. No nonemptiness is required
to construct the witness itself. -/
theorem exists_powerOverFin (hF : RootsIndependent F) (hB : F.IsBipartite) :
    ∃ H : SimpleGraph (Fin (Fintype.card R + Fintype.card P * Fintype.card U)),
      Nonempty (power F P ≃g H) ∧ H.IsBipartite ∧
      Nat.card H.edgeSet = Fintype.card P * Nat.card F.edgeSet ∧
      (Nonempty P → F.IsContained H) := by
  refine ⟨powerOverFin F P, ⟨powerOverFinIso F P⟩,
    isBipartite_powerOverFin F P hB, nat_card_edgeSet_powerOverFin F P hF, ?_⟩
  rintro ⟨p⟩
  exact ⟨(petalEmbeddingOverFin F P hF p).toCopy⟩

end Finite

/-- An enumeration-free version of `exists_powerOverFin`: finite vertex and index
types suffice, and the witness lives on exactly `Fin (r + p * a)`. -/
theorem exists_powerOverFin_of_finite [Finite R] [Finite U] [Finite P]
    (F : SimpleGraph (R ⊕ U)) (hF : RootsIndependent F) (hB : F.IsBipartite) :
    ∃ H : SimpleGraph (Fin (Nat.card R + Nat.card P * Nat.card U)),
      Nonempty (power F P ≃g H) ∧ H.IsBipartite ∧
      Nat.card H.edgeSet = Nat.card P * Nat.card F.edgeSet ∧
      (Nonempty P → F.IsContained H) := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let : Fintype U := Fintype.ofFinite U
  let : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card (α := R), Nat.card_eq_fintype_card (α := U),
    Nat.card_eq_fintype_card (α := P)]
  exact exists_powerOverFin F P hF hB

end Erdos571.RootedGraph
