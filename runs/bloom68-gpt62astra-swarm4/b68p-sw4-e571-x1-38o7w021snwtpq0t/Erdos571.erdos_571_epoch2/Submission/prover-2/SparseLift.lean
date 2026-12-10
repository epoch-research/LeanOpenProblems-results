import Submission.FullGraph

/-!
# The sparse rooted two-apex lift

Both apices are shared roots, even if one of them is isolated. There is a spoke for
an old nonroot but none for an old root. Every segment of every subdivided edge is
retained. Thus the lift is a subgraph of the full lift on the same vertices, with
these vertices regrouped into roots and nonroots.
-/

namespace Erdos571.Rooted
namespace OG
open Lift

/-- Forget which vertices of the sparse lift are roots. The two apices and the old
roots become separate summands in the full lift, and the path positions are unchanged. -/
def sparseVertexEquiv (R A B : Type) (k : ℕ) :
    ((Bool ⊕ R) ⊕ (A ⊕ B × Fin (k-1))) ≃ UV (R ⊕ A) B k :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.refl Bool).sumCongr (Equiv.sumAssoc _ _ _).symm)

/-- Include only the old-nonroot spokes, but all subdivision segments. -/
def sparseEdge (R A B : Type) (k : ℕ) : (A ⊕ B × Fin k) ↪ FE (R ⊕ A) B k :=
  Function.Embedding.inr.sumMap (.refl _)

variable {R A B : Type}

/-- The rooted sparse lift; its orientation and coloring are inherited from `OG.full`. -/
def sparse (T : OG (R ⊕ A) B) (k : ℕ) (hk : 0 < k) :
    OG ((Bool ⊕ R) ⊕ (A ⊕ B × Fin (k-1))) (A ⊕ B × Fin k) :=
  let v := sparseVertexEquiv R A B k
  let e := sparseEdge R A B k
  let H := T.full k hk
  H.pull v.toEmbedding e (fun i => v.symm (H.l (e i))) (fun i => v.symm (H.r (e i)))
    (fun _ => (v.apply_symm_apply _).symm) (fun _ => (v.apply_symm_apply _).symm)

/-- The sparse lift embeds in the full lift, without deleting vertices. -/
def sparseMap (T : OG (R ⊕ A) B) (k : ℕ) (hk : 0 < k) : OMap (T.sparse k hk) (T.full k hk) where
  v := (sparseVertexEquiv R A B k).toEmbedding
  e := sparseEdge R A B k
  left _ := ((sparseVertexEquiv R A B k).apply_symm_apply _).symm
  right _ := ((sparseVertexEquiv R A B k).apply_symm_apply _).symm
  color _ := rfl

private theorem sparse_raw_touches (T : OG (R ⊕ A) B) (ht : T.Touches) (k : ℕ)
    (b : A ⊕ B × Fin k) :
    (∃ a, (sparseVertexEquiv R A B k).symm (T.rawL k (sparseEdge R A B k b)) = .inr a) ∨
    (∃ a, (sparseVertexEquiv R A B k).symm (T.rawR k (sparseEdge R A B k b)) = .inr a) := by
  rcases b with a | ⟨b, i⟩
  · exact Or.inr ⟨.inl a, rfl⟩
  · change (∃ a, (sparseVertexEquiv R A B k).symm (spot T.l T.r k b i.castSucc) = .inr a) ∨
        (∃ a, (sparseVertexEquiv R A B k).symm (spot T.l T.r k b i.succ) = .inr a)
    by_cases hi : i.val = 0
    · by_cases hj : i.val + 1 < k
      · exact Or.inr ⟨.inr (b, ⟨i.val, by omega⟩), by simp [spot, hj, sparseVertexEquiv, ui]⟩
      · -- The only segment has both old endpoints; use the original touching hypothesis.
        rcases ht b with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact Or.inl ⟨.inl a, by simp [spot, hi, ha, sparseVertexEquiv, ux]⟩
        · exact Or.inr ⟨.inl a, by simp [spot, hj, ha, sparseVertexEquiv, ux]⟩
    · exact Or.inl ⟨.inr (b, ⟨i.val - 1, by omega⟩), by
        simp [spot, hi, i.isLt, sparseVertexEquiv, ui]⟩

/-- The roots of the sparse lift are independent, including when `k = 1`. -/
theorem sparse_touches (T : OG (R ⊕ A) B) (ht : T.Touches) (k : ℕ) (hk : 0 < k) :
    (T.sparse k hk).Touches := by
  intro b
  change (∃ a, (sparseVertexEquiv R A B k).symm (T.fL k (sparseEdge R A B k b)) = .inr a) ∨
    (∃ a, (sparseVertexEquiv R A B k).symm (T.fR k (sparseEdge R A B k b)) = .inr a)
  have hraw := T.sparse_raw_touches ht k b
  cases h : T.fside k (T.rawL k (sparseEdge R A B k b))
  · simpa [fL, fR, h] using hraw
  · simpa [fL, fR, h] using hraw.symm

-- A copy index goes on the old nonroot or old edge, not on the path position.
private def distributeCopy (Z A B : Type) (n : ℕ) :
    Z × (A ⊕ B × Fin n) ≃ (Z × A) ⊕ (Z × B) × Fin n :=
  (Equiv.prodSumDistrib _ _ _).trans ((Equiv.refl _).sumCongr (Equiv.prodAssoc _ _ _).symm)

/-- The powered vertex map is still bijective: the apex and old roots are shared,
whereas an interior `(z, b, i)` belongs to the path for the powered edge `(z, b)`. -/
def sparseBlowVertex (R A B Z : Type) (k : ℕ) :
    ((Bool ⊕ R) ⊕ Z × (A ⊕ B × Fin (k-1))) ≃ UV (R ⊕ Z × A) (Z × B) k :=
  ((Equiv.refl _).sumCongr (distributeCopy Z A B (k-1))).trans
    (sparseVertexEquiv R (Z × A) (Z × B) k)

/-- In copy `z`, the spoke for `a` goes to the spoke for `(z, a)` and segment `i`
for `b` goes to segment `i` for `(z, b)`. -/
def sparseBlowEdge (R A B Z : Type) (k : ℕ) :
    Z × (A ⊕ B × Fin k) ↪ FE (R ⊕ Z × A) (Z × B) k :=
  (distributeCopy Z A B k).toEmbedding.trans (sparseEdge R (Z × A) (Z × B) k)

-- The full lift is functorial on each copy; the maps agree on the shared roots.
private def oneCopy (T : OG (R ⊕ A) B) (ht : T.Touches) {Z : Type} (z : Z) :
    OMap T (T.blow Z ht) where
  v := ⟨incl z, Function.LeftInverse.injective (forgetZ_incl z)⟩
  e := Function.Embedding.sectR z B
  left _ := rfl
  right _ := rfl
  color w := congrArg T.side (forgetZ_incl z w)

private def sparseCopy (T : OG (R ⊕ A) B) (ht : T.Touches) {Z : Type} (z : Z) (k : ℕ)
    (hk : 0 < k) : OMap (T.sparse k hk) ((T.blow Z ht).full k hk) :=
  (T.sparseMap k hk).trans ((T.oneCopy ht z).full k hk)

private theorem sparseBlowVertex_incl (T : OG (R ⊕ A) B) (ht : T.Touches) {Z : Type}
    (z : Z) (k : ℕ) (hk : 0 < k) (w : (Bool ⊕ R) ⊕ (A ⊕ B × Fin (k-1))) :
    sparseBlowVertex R A B Z k (incl z w) = (T.sparseCopy ht z k hk).v w := by
  rcases w with (c | r) | (a | ⟨b, i⟩) <;> rfl

private theorem sparseBlowEdge_mk (T : OG (R ⊕ A) B) (ht : T.Touches) {Z : Type}
    (z : Z) (k : ℕ) (hk : 0 < k) (b : A ⊕ B × Fin k) :
    sparseBlowEdge R A B Z k (z, b) = (T.sparseCopy ht z k hk).e b := by
  cases b <;> rfl

/-- The rooted `Z`-power of the sparse lift embeds in the full lift of the rooted
`Z`-power. No nonemptiness of `Z` or adjacency at either apex is needed. -/
def sparseBlowMap (T : OG (R ⊕ A) B) (ht : T.Touches) (Z : Type) (k : ℕ) (hk : 0 < k) :
    OMap ((T.sparse k hk).blow Z (T.sparse_touches ht k hk)) ((T.blow Z ht).full k hk) where
  v := (sparseBlowVertex R A B Z k).toEmbedding
  e := sparseBlowEdge R A B Z k
  left := by
    rintro ⟨z, b⟩
    change ((T.blow Z ht).full k hk).l (sparseBlowEdge R A B Z k (z, b)) =
      sparseBlowVertex R A B Z k (incl z ((T.sparse k hk).l b))
    rw [sparseBlowEdge_mk T ht z k hk, sparseBlowVertex_incl T ht z k hk,
      (T.sparseCopy ht z k hk).left]
  right := by
    rintro ⟨z, b⟩
    change ((T.blow Z ht).full k hk).r (sparseBlowEdge R A B Z k (z, b)) =
      sparseBlowVertex R A B Z k (incl z ((T.sparse k hk).r b))
    rw [sparseBlowEdge_mk T ht z k hk, sparseBlowVertex_incl T ht z k hk,
      (T.sparseCopy ht z k hk).right]
  color := by
    rintro ((c | r) | ⟨z, (a | ⟨b, i⟩)⟩) <;> rfl

section Counts
open Fintype

/-- Each old edge contributes exactly `k-1` new nonroots. -/
theorem sparse_card_nonroots (A B : Type) [Fintype A] [Fintype B] (k : ℕ) :
    card (A ⊕ B × Fin (k-1)) = (k-1) * card B + card A := by
  simp [Nat.add_comm, Nat.mul_comm]

/-- Exactly `k` segments per old edge and one spoke per old nonroot. -/
theorem sparse_card_edges (A B : Type) [Fintype A] [Fintype B] (k : ℕ) :
    card (A ⊕ B × Fin k) = k * card B + card A := by
  simp [Nat.add_comm, Nat.mul_comm]

/-- Only the two apices and the old roots occur once rather than once per copy. -/
theorem sparseBlow_card_vertices (R A B Z : Type) [Fintype R] [Fintype A] [Fintype B]
    [Fintype Z] (k : ℕ) :
    card ((Bool ⊕ R) ⊕ Z × (A ⊕ B × Fin (k-1))) =
      2 + card R + card Z * ((k-1) * card B + card A) := by
  rw [card_sum, card_sum, card_bool, card_prod, sparse_card_nonroots]

/-- Every sparse edge index occurs separately in every copy. -/
theorem sparseBlow_card_edges (A B Z : Type) [Fintype A] [Fintype B] [Fintype Z] (k : ℕ) :
    card (Z × (A ⊕ B × Fin k)) = card Z * (k * card B + card A) := by
  rw [card_prod, sparse_card_edges]

-- Edge indices really do count the simple edges: the range contains no diagonal.
private theorem ncard_indexed_edges {V E : Type} (H : OG V E) [Fintype E] :
    H.G.edgeSet.ncard = card E := by
  have hd : Disjoint (Set.range (fun i => s(H.l i, H.r i))) Sym2.diagSet := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ h
    have hlr : H.l i = H.r i := h
    simpa [H.hl, H.hr] using congrArg H.side hlr
  rw [G, base, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr hd,
    Set.ncard_range_of_injective H.inj, Nat.card_eq_fintype_card]

/-- The powered edge multiplicity also holds for the underlying simple graph itself. -/
theorem sparseBlow_ncard_edgeSet (T : OG (R ⊕ A) B) (ht : T.Touches) (Z : Type)
    [Fintype A] [Fintype B] [Fintype Z] (k : ℕ) (hk : 0 < k) :
    ((T.sparse k hk).blow Z (T.sparse_touches ht k hk)).G.edgeSet.ncard =
      card Z * (k * card B + card A) := by
  rw [ncard_indexed_edges, sparseBlow_card_edges]

end Counts
end OG
end Erdos571.Rooted
