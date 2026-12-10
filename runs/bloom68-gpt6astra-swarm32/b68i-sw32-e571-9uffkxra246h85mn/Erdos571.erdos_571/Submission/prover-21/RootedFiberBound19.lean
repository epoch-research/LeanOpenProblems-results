import Submission.RootedPower

/-!
# Bounded root fibers exclude rooted powers

A copy of a rooted power induces a root assignment directly on its shared
root vertices. Its petal copies all belong to that root fiber. Evaluating
at any one nonroot distinguishes the petals, even when the petal index
type is empty. Thus a uniform bound `M` on root fibers excludes `M + 1`
petals. No independence, balance, or tree assumption on the source is needed.
-/

open SimpleGraph

namespace Erdos571.RootedPower

variable {V W I : Type*} {F : SimpleGraph V} {G : SimpleGraph W} {R : Set V}

/-- Injective edge-preserving vertex maps with a prescribed root assignment. -/
abbrev RootMapFiber (F : SimpleGraph V) (G : SimpleGraph W) (R : Set V)
    (σ : R → W) :=
  {f : V → W // Function.Injective f ∧
    (∀ u v, F.Adj u v → G.Adj (f u) (f v)) ∧ ∀ r : R, f r = σ r}

/-- The fiber of restriction to the roots on the type of graph copies. -/
abbrev RootCopyFiber (F : SimpleGraph V) (G : SimpleGraph W) (R : Set V)
    (σ : R → W) :=
  {c : SimpleGraph.Copy F G // ∀ r : R, c r = σ r}

/-- Copy fibers and plain vertex-map fibers have exactly the same elements. -/
def rootCopyFiberEquivMapFiber (F : SimpleGraph V) (G : SimpleGraph W)
    (R : Set V) (σ : R → W) :
    RootCopyFiber F G R σ ≃ RootMapFiber F G R σ where
  toFun c := ⟨c.1, c.1.injective, fun _ _ h => c.1.toHom.map_rel h, c.2⟩
  invFun f := ⟨{
    toHom := { toFun := f.1, map_rel' := fun {u v} h => f.2.2.1 u v h }
    injective' := f.2.1
  }, f.2.2.2⟩
  left_inv c := by
    apply Subtype.ext
    apply SimpleGraph.Copy.ext
    intro v
    rfl
  right_inv f := by
    apply Subtype.ext
    rfl

instance finiteRootCopyFiber [Finite V] [Finite W] (σ : R → W) :
    Finite (RootCopyFiber F G R σ) :=
  Finite.of_injective (rootCopyFiberEquivMapFiber F G R σ)
    (rootCopyFiberEquivMapFiber F G R σ).injective

theorem card_rootCopyFiber_eq_rootMapFiber (σ : R → W) :
    Nat.card (RootCopyFiber F G R σ) = Nat.card (RootMapFiber F G R σ) :=
  Nat.card_congr (rootCopyFiberEquivMapFiber F G R σ)

/-- The root assignment induced by a global copy, without selecting a petal. -/
def inducedRootAssignment (e : SimpleGraph.Copy (graph F R I) G) : R → W :=
  fun r => e (Sum.inl r)

theorem inducedRootAssignment_injective (e : SimpleGraph.Copy (graph F R I) G) :
    Function.Injective (inducedRootAssignment e) := by
  intro r s h
  exact Sum.inl_injective (e.injective h)

/-- The `i`-th petal of a global copy, regarded as an element of its root fiber. -/
noncomputable def petalRootCopy (e : SimpleGraph.Copy (graph F R I) G) (i : I) :
    RootCopyFiber F G R (inducedRootAssignment e) :=
  ⟨e.comp (petalCopy F R i), by
    intro r
    simp [inducedRootAssignment, inPetal, r.2]⟩

/-- One nonroot suffices to distinguish the petal copies. -/
theorem petalRootCopy_injective (e : SimpleGraph.Copy (graph F R I) G)
    (hR : ∃ v, v ∉ R) : Function.Injective (petalRootCopy e) := by
  obtain ⟨v, hv⟩ := hR
  intro i j hij
  have hval : e (inPetal R i v) = e (inPetal R j v) :=
    congrArg (fun c : RootCopyFiber F G R (inducedRootAssignment e) => c.1 v) hij
  exact ((inPetal_eq_iff R i j v v).mp (e.injective hval)).2.resolve_left hv

/-- Petals inject into one fixed-root copy fiber; no finiteness or nonemptiness
assumption on `I` is needed. -/
noncomputable def petalRootCopyEmbedding (e : SimpleGraph.Copy (graph F R I) G)
    (hR : ∃ v, v ∉ R) : I ↪ RootCopyFiber F G R (inducedRootAssignment e) :=
  ⟨petalRootCopy e, petalRootCopy_injective e hR⟩

/-- The same petal injection expressed using plain vertex maps. -/
noncomputable def petalRootMapEmbedding (e : SimpleGraph.Copy (graph F R I) G)
    (hR : ∃ v, v ∉ R) : I ↪ RootMapFiber F G R (inducedRootAssignment e) :=
  (petalRootCopyEmbedding e hR).trans
    (rootCopyFiberEquivMapFiber F G R (inducedRootAssignment e)).toEmbedding

/-- A global rooted-power copy forces at least as many elements in one root
copy fiber as there are petals. -/
theorem card_le_rootCopyFiber [Finite V] [Finite W]
    (e : SimpleGraph.Copy (graph F R I) G) (hR : ∃ v, v ∉ R) :
    Nat.card I ≤ Nat.card (RootCopyFiber F G R (inducedRootAssignment e)) :=
  Nat.card_le_card_of_injective _ (petalRootCopyEmbedding e hR).injective

/-- Vertex-map version of `card_le_rootCopyFiber`. -/
theorem card_le_rootMapFiber [Finite V] [Finite W]
    (e : SimpleGraph.Copy (graph F R I) G) (hR : ∃ v, v ∉ R) :
    Nat.card I ≤ Nat.card (RootMapFiber F G R (inducedRootAssignment e)) :=
  Nat.card_le_card_of_injective _ (petalRootMapEmbedding e hR).injective

/-- Containment produces an injective root assignment with a large copy fiber. -/
theorem exists_rootCopyFiber_card_ge [Finite V] [Finite W]
    (hR : ∃ v, v ∉ R) (h : graph F R I ⊑ G) :
    ∃ σ : R → W, Function.Injective σ ∧
      Nat.card I ≤ Nat.card (RootCopyFiber F G R σ) := by
  obtain ⟨e⟩ := h
  exact ⟨inducedRootAssignment e, inducedRootAssignment_injective e,
    card_le_rootCopyFiber e hR⟩

/-- Containment produces an injective root assignment with a large map fiber. -/
theorem exists_rootMapFiber_card_ge [Finite V] [Finite W]
    (hR : ∃ v, v ∉ R) (h : graph F R I ⊑ G) :
    ∃ σ : R → W, Function.Injective σ ∧
      Nat.card I ≤ Nat.card (RootMapFiber F G R σ) := by
  obtain ⟨e⟩ := h
  exact ⟨inducedRootAssignment e, inducedRootAssignment_injective e,
    card_le_rootMapFiber e hR⟩

/-- Uniform copy-fiber bounds exclude any petal index type of cardinality
strictly larger than the bound. -/
theorem free_of_rootCopyFiber_card_le_of_lt [Finite V] [Finite W]
    (hR : ∃ v, v ∉ R) (M : ℕ)
    (hbound : ∀ σ : R → W, Nat.card (RootCopyFiber F G R σ) ≤ M)
    (hI : M < Nat.card I) : (graph F R I).Free G := by
  rintro ⟨e⟩
  exact (Nat.not_lt_of_ge ((card_le_rootCopyFiber e hR).trans
    (hbound (inducedRootAssignment e)))) hI

/-- Uniform vertex-map-fiber bounds exclude any petal index type of
cardinality strictly larger than the bound. -/
theorem free_of_rootMapFiber_card_le_of_lt [Finite V] [Finite W]
    (hR : ∃ v, v ∉ R) (M : ℕ)
    (hbound : ∀ σ : R → W, Nat.card (RootMapFiber F G R σ) ≤ M)
    (hI : M < Nat.card I) : (graph F R I).Free G := by
  rintro ⟨e⟩
  exact (Nat.not_lt_of_ge ((card_le_rootMapFiber e hR).trans
    (hbound (inducedRootAssignment e)))) hI

/-- A bound `M` on every fixed-root copy fiber excludes `M + 1` petals. -/
theorem free_of_rootCopyFiber_card_le [Finite V] [Finite W]
    (hR : ∃ v, v ∉ R) (M : ℕ)
    (hbound : ∀ σ : R → W, Nat.card (RootCopyFiber F G R σ) ≤ M) :
    (graph F R (Fin (M + 1))).Free G := by
  apply free_of_rootCopyFiber_card_le_of_lt hR M hbound
  simp

/-- A bound `M` on every fixed-root injective edge-preserving vertex-map fiber
excludes the rooted power with `M + 1` petals. -/
theorem free_of_rootMapFiber_card_le [Finite V] [Finite W]
    (hR : ∃ v, v ∉ R) (M : ℕ)
    (hbound : ∀ σ : R → W, Nat.card (RootMapFiber F G R σ) ≤ M) :
    (graph F R (Fin (M + 1))).Free G := by
  apply free_of_rootMapFiber_card_le_of_lt hR M hbound
  simp

/-- It is enough to bound fibers over injective root assignments. -/
theorem free_of_injective_rootMapFiber_card_le [Finite V] [Finite W]
    (hR : ∃ v, v ∉ R) (M : ℕ)
    (hbound : ∀ σ : R → W, Function.Injective σ →
      Nat.card (RootMapFiber F G R σ) ≤ M) :
    (graph F R (Fin (M + 1))).Free G := by
  intro h
  obtain ⟨σ, hσ, hc⟩ := exists_rootMapFiber_card_ge hR h
  have hb := hbound σ hσ
  simp only [Nat.card_fin] at hc
  omega

/-- The main bridge stated literally as the cardinality of a set of vertex
maps, rather than a named fiber type. -/
theorem free_of_rootMap_ncard_le [Finite V] [Finite W]
    (hR : ∃ v, v ∉ R) (M : ℕ)
    (hbound : ∀ σ : R → W,
      {f : V → W | Function.Injective f ∧
        (∀ u v, F.Adj u v → G.Adj (f u) (f v)) ∧ ∀ r : R, f r = σ r}.ncard ≤ M) :
    (graph F R (Fin (M + 1))).Free G :=
  free_of_rootMapFiber_card_le hR M hbound

open scoped Classical in
/-- The finite-filter formulation of the main bridge. -/
theorem free_of_rootMap_filter_card_le [Fintype V] [Fintype W]
    (hR : ∃ v, v ∉ R) (M : ℕ)
    (hbound : ∀ σ : R → W,
      (Finset.univ.filter (fun f : V → W => Function.Injective f ∧
        (∀ u v, F.Adj u v → G.Adj (f u) (f v)) ∧ ∀ r : R, f r = σ r)).card ≤ M) :
    (graph F R (Fin (M + 1))).Free G := by
  apply free_of_rootMapFiber_card_le hR M
  intro σ
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hbound σ

/-- A supplied finite encoding may replace the actual copy fiber. This version
requires no finiteness assumptions on the source or target vertex types. -/
theorem free_of_rootCopyFiber_encoding
    (hR : ∃ v, v ∉ R) (M : ℕ) (Fiber : (R → W) → Type*)
    [∀ σ, Finite (Fiber σ)]
    (encode : ∀ σ, RootCopyFiber F G R σ ↪ Fiber σ)
    (hbound : ∀ σ, Nat.card (Fiber σ) ≤ M) :
    (graph F R (Fin (M + 1))).Free G := by
  rintro ⟨e⟩
  let j := (petalRootCopyEmbedding e hR).trans (encode (inducedRootAssignment e))
  have hc := Nat.card_le_card_of_injective j j.injective
  have hb := hbound (inducedRootAssignment e)
  simp only [Nat.card_fin] at hc
  omega

/-- Finite-encoding version using vertex-map fibers. -/
theorem free_of_rootMapFiber_encoding
    (hR : ∃ v, v ∉ R) (M : ℕ) (Fiber : (R → W) → Type*)
    [∀ σ, Finite (Fiber σ)]
    (encode : ∀ σ, RootMapFiber F G R σ ↪ Fiber σ)
    (hbound : ∀ σ, Nat.card (Fiber σ) ≤ M) :
    (graph F R (Fin (M + 1))).Free G := by
  apply free_of_rootCopyFiber_encoding hR M Fiber
    (fun σ => (rootCopyFiberEquivMapFiber F G R σ).toEmbedding.trans (encode σ)) hbound

end Erdos571.RootedPower
