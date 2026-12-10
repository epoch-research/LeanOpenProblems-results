import Submission.AnchoredPaths18

/-!
# Functoriality of the canonical anchored subdivision

Side-preserving embeddings that preserve cross-edges extend to copies of the
canonical `AnchoredPaths.graph`. The extension fixes both Boolean anchor labels
and retains each internal vertex's `Fin k` index.

The canonical graph uses only cross-edges of its input, including when `k = 0`.
Consequently its containment in the construction on a complete bipartite graph
requires no hypothesis excluding within-side edges of the input graph.

Canonical dependency: `AnchoredPaths18.lean`, 649 lines / 27865 bytes,
SHA256 `bec5ab5041d717bd448d2463f5f003c13bfecf1c1dab908b8ed6365b663ece73`.
-/

open Function SimpleGraph

namespace Erdos571.AnchoredPaths

variable {A B A' B' V : Type*}

/-- The induced embedding of oriented cross-edges. -/
def mapEdge (F : SimpleGraph (A ⊕ B)) (H : SimpleGraph (A' ⊕ B'))
    (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v))) :
    Edge F ↪ Edge H where
  toFun e := ⟨(a e.val.1, b e.val.2), h e.val.1 e.val.2 e.prop⟩
  inj' := by
    intro e d hed
    apply Subtype.ext
    exact Prod.ext
      (a.injective (congrArg (fun z : Edge H => z.val.1) hed))
      (b.injective (congrArg (fun z : Edge H => z.val.2) hed))

/-- Map old vertices by the side embeddings, fix anchors, and map each midpoint
pair by the induced edge embedding and the identity on its position. -/
def mapVertex (F : SimpleGraph (A ⊕ B)) (H : SimpleGraph (A' ⊕ B')) (k : ℕ)
    (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v))) :
    Vertex F k ↪ Vertex H k :=
  (a.sumMap b).sumMap ((Function.Embedding.refl Bool).sumMap
    ((mapEdge F H a b h).prodMap (Function.Embedding.refl (Fin k))))

@[simp] theorem mapVertex_old (F : SimpleGraph (A ⊕ B))
    (H : SimpleGraph (A' ⊕ B')) (k : ℕ) (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v)))
    (v : A ⊕ B) :
    mapVertex F H k a b h (.inl v) = .inl (Sum.map a b v) := rfl

@[simp] theorem mapVertex_anchor (F : SimpleGraph (A ⊕ B))
    (H : SimpleGraph (A' ⊕ B')) (k : ℕ) (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v)))
    (r : Bool) :
    mapVertex F H k a b h (.inr (.inl r)) = .inr (.inl r) := rfl

@[simp] theorem mapVertex_mid (F : SimpleGraph (A ⊕ B))
    (H : SimpleGraph (A' ⊕ B')) (k : ℕ) (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v)))
    (e : Edge F) (i : Fin k) :
    mapVertex F H k a b h (.inr (.inr (e, i))) =
      .inr (.inr (mapEdge F H a b h e, i)) := rfl

/-- Each oriented step of the canonical construction is preserved. -/
theorem mapVertex_step (F : SimpleGraph (A ⊕ B))
    (H : SimpleGraph (A' ⊕ B')) (k : ℕ) (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v)))
    {u v : Vertex F k} (huv : step F k u v) :
    step H k (mapVertex F H k a b h u) (mapVertex F H k a b h v) := by
  rcases u with (u | u) | (r | ⟨e, i⟩) <;>
    rcases v with (v | v) | (s | ⟨d, j⟩)
  all_goals try { exact False.elim huv }
  · exact ⟨huv.1, h u v huv.2⟩
  · cases s <;> exact huv
  · exact ⟨congrArg a huv.1, huv.2⟩
  · cases s <;> exact huv
  · exact ⟨congrArg b huv.1, huv.2⟩
  · exact ⟨congrArg (mapEdge F H a b h) huv.1, huv.2⟩

/-- Side-preserving cross-edge embeddings extend canonically to a graph copy.
There are no finiteness, positivity, or no-within-side-edge hypotheses. -/
def copyOfSideEmbeddings (F : SimpleGraph (A ⊕ B))
    (H : SimpleGraph (A' ⊕ B')) (k : ℕ) (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v))) :
    SimpleGraph.Copy (graph F k) (graph H k) where
  toHom :=
    { toFun := mapVertex F H k a b h
      map_rel' := by
        intro u v huv
        refine ⟨fun heq => huv.1 ((mapVertex F H k a b h).injective heq), ?_⟩
        rcases huv.2 with huv | huv
        · exact Or.inl (mapVertex_step F H k a b h huv)
        · exact Or.inr (mapVertex_step F H k a b h huv) }
  injective' := (mapVertex F H k a b h).injective

@[simp] theorem copyOfSideEmbeddings_apply (F : SimpleGraph (A ⊕ B))
    (H : SimpleGraph (A' ⊕ B')) (k : ℕ) (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v)))
    (v : Vertex F k) :
    copyOfSideEmbeddings F H k a b h v = mapVertex F H k a b h v := rfl

/-- Identity side embeddings induce the identity copy. -/
@[simp] theorem copyOfSideEmbeddings_refl (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    copyOfSideEmbeddings F F k (.refl A) (.refl B) (fun _ _ huv => huv) =
      SimpleGraph.Copy.id (graph F k) := by
  apply SimpleGraph.Copy.ext
  rintro ((u | v) | (r | ⟨e, i⟩)) <;> rfl

/-- The canonical extension respects composition of side embeddings. -/
@[simp] theorem copyOfSideEmbeddings_comp {A'' B'' : Type*}
    (F : SimpleGraph (A ⊕ B)) (H : SimpleGraph (A' ⊕ B'))
    (K : SimpleGraph (A'' ⊕ B'')) (k : ℕ)
    (a : A ↪ A') (b : B ↪ B') (a' : A' ↪ A'') (b' : B' ↪ B'')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v)))
    (h' : ∀ u v, H.Adj (.inl u) (.inr v) → K.Adj (.inl (a' u)) (.inr (b' v))) :
    (copyOfSideEmbeddings H K k a' b' h').comp (copyOfSideEmbeddings F H k a b h) =
      copyOfSideEmbeddings F K k (a.trans a') (b.trans b')
        (fun u v huv => h' (a u) (b v) (h u v huv)) := by
  apply SimpleGraph.Copy.ext
  rintro ((u | v) | (r | ⟨e, i⟩)) <;> rfl

/-- Containment version of `copyOfSideEmbeddings`. -/
theorem isContained_of_sideEmbeddings (F : SimpleGraph (A ⊕ B))
    (H : SimpleGraph (A' ⊕ B')) (k : ℕ) (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v))) :
    graph F k ⊑ graph H k :=
  ⟨copyOfSideEmbeddings F H k a b h⟩

/-- Freeness transfers in the direction opposite to canonical containment. -/
theorem free_of_sideEmbeddings (F : SimpleGraph (A ⊕ B))
    (H : SimpleGraph (A' ⊕ B')) (k : ℕ) (a : A ↪ A') (b : B ↪ B')
    (h : ∀ u v, F.Adj (.inl u) (.inr v) → H.Adj (.inl (a u)) (.inr (b v)))
    (G : SimpleGraph V) (hfree : (graph F k).Free G) :
    (graph H k).Free G :=
  fun hH => hfree ((isContained_of_sideEmbeddings F H k a b h).trans hH)

/-- Same-side-type monotonicity, with old vertices and anchors fixed. -/
def copyOfLE (F H : SimpleGraph (A ⊕ B)) (k : ℕ) (h : F ≤ H) :
    SimpleGraph.Copy (graph F k) (graph H k) :=
  copyOfSideEmbeddings F H k (.refl A) (.refl B) (fun _ _ huv => h huv)

theorem isContained_mono (F H : SimpleGraph (A ⊕ B)) (k : ℕ) (h : F ≤ H) :
    graph F k ⊑ graph H k :=
  ⟨copyOfLE F H k h⟩

/-- The canonical copy into a complete bipartite construction on larger sides. -/
def copyToCompleteBipartiteOfEmbeddings (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    (a : A ↪ A') (b : B ↪ B') :
    SimpleGraph.Copy (graph F k) (graph (completeBipartiteGraph A' B') k) :=
  copyOfSideEmbeddings F (completeBipartiteGraph A' B') k a b
    (fun _ _ _ => by simp [completeBipartiteGraph])

/-- Containment in the complete bipartite construction on embedded side types. -/
theorem isContained_completeBipartite_of_embeddings (F : SimpleGraph (A ⊕ B))
    (k : ℕ) (a : A ↪ A') (b : B ↪ B') :
    graph F k ⊑ graph (completeBipartiteGraph A' B') k :=
  ⟨copyToCompleteBipartiteOfEmbeddings F k a b⟩

/-- For finite sides, any sufficiently large `K_{p,q}` is a valid target. -/
theorem isContained_completeBipartite_of_card_le [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) (k p q : ℕ)
    (hp : Fintype.card A ≤ p) (hq : Fintype.card B ≤ q) :
    graph F k ⊑ graph (completeBipartiteGraph (Fin p) (Fin q)) k := by
  obtain ⟨a⟩ : Nonempty (A ↪ Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hp)
  obtain ⟨b⟩ : Nonempty (B ↪ Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hq)
  exact isContained_completeBipartite_of_embeddings F k a b

/-- Every canonical anchored graph embeds into the complete bipartite version,
including at `k = 0`, even if the raw input has within-side edges. -/
theorem isContained_completeBipartite (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    graph F k ⊑ graph (completeBipartiteGraph A B) k :=
  ⟨copyToCompleteBipartiteOfEmbeddings F k (.refl A) (.refl B)⟩

/-- A forced complete-bipartite anchored graph forces the original anchored graph. -/
theorem isContained_of_completeBipartite (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    (G : SimpleGraph V) (h : graph (completeBipartiteGraph A B) k ⊑ G) :
    graph F k ⊑ G :=
  (isContained_completeBipartite F k).trans h

/-- An anchored-`F`-free host is also free of the larger complete-bipartite
anchored graph. This is the direction used by the heavy upper assembly. -/
theorem free_completeBipartite_of_free (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    (G : SimpleGraph V) (h : (graph F k).Free G) :
    (graph (completeBipartiteGraph A B) k).Free G :=
  fun hK => h (isContained_of_completeBipartite F k G hK)

/-- Finite-side version used when a heavy forcing lemma produces `J_{k+1}(K_{p,q})`:
`k` is the number of internal vertices per replaced edge. -/
theorem free_completeBipartite_of_card_le [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) (k p q : ℕ)
    (hp : Fintype.card A ≤ p) (hq : Fintype.card B ≤ q)
    (G : SimpleGraph V) (h : (graph F k).Free G) :
    (graph (completeBipartiteGraph (Fin p) (Fin q)) k).Free G :=
  fun hK => h ((isContained_completeBipartite_of_card_le F k p q hp hq).trans hK)

end Erdos571.AnchoredPaths
