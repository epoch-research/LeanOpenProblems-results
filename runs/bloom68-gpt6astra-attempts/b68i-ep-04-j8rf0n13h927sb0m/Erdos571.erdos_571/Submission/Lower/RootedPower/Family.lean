import Submission.Lower.RootedPower.Polynomial
import Submission.Lower.RootedPower.Logic

/-! Fixed integer constructible families of injective labelled rooted embeddings. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Classical SimpleGraph Erdos571LowerAudit MvPolynomial
open scoped BigOperators

variable {V : Type} [Fintype V] {G : SimpleGraph V}

abbrev RootCoord (R : Finset V) (b : ℕ) := {v : V // v ∈ R} × Fin b
abbrev FreeCoord (R : Finset V) (b : ℕ) := {v : V // v ∉ R} × Fin b
abbrev FamilyParam (R : Finset V) (a b d : ℕ) := CoeffIndex a b d ⊕ RootCoord R b
abbrev FamilyVar (R : Finset V) (a b d : ℕ) := FamilyParam R a b d ⊕ FreeCoord R b

variable {R : Finset V} {a b d : ℕ} {K : Type*} [Field K]

def vertexCoord (R : Finset V) (w : RootCoord R b → K) (z : FreeCoord R b → K)
    (v : V) (j : Fin b) : K :=
  if h : v ∈ R then w (⟨v,h⟩,j) else z (⟨v,h⟩,j)

def embeddingMap (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : FreeCoord R b → K) (v : V) : HostVertex b K :=
  (k v,vertexCoord R w z v)

@[simp] theorem embeddingMap_root (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : FreeCoord R b → K) {v : V} (hv : v ∈ R) :
    embeddingMap k w z v = (k v,fun j => w (⟨v,hv⟩,j)) := by
  apply Prod.ext
  · rfl
  funext j
  simp [embeddingMap, vertexCoord, hv]

@[simp] theorem embeddingMap_nonroot (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : FreeCoord R b → K) {v : V} (hv : v ∉ R) :
    embeddingMap k w z v = (k v,fun j => z (⟨v,hv⟩,j)) := by
  apply Prod.ext
  · rfl
  funext j
  simp [embeddingMap, vertexCoord, hv]

/-- Coordinate variables; roots are parameters, nonroots are witnesses. -/
def vertexVariable (R : Finset V) (a b d : ℕ) (v : V) (j : Fin b) :
    MvPolynomial (FamilyVar R a b d) ℤ :=
  if h : v ∈ R then X (Sum.inl (Sum.inr (⟨v,h⟩,j))) else X (Sum.inr (⟨v,h⟩,j))

@[simp] theorem eval_vertexVariable (t : CoeffIndex a b d → K)
    (w : RootCoord R b → K) (z : FreeCoord R b → K) (v : V) (j : Fin b) :
    eval₂ (Int.castRingHom K) (Sum.elim (Sum.elim t w) z) (vertexVariable R a b d v j) =
      vertexCoord R w z v j := by
  by_cases hv : v ∈ R <;> simp [vertexVariable,vertexCoord,hv]

abbrev SameSidePair (k : G.Coloring (Fin 2)) :=
  {vu : V × V // vu.1 ≠ vu.2 ∧ k vu.1 = k vu.2}

/-- Coordinate collision exclusions are imposed only on the same tagged side. -/
theorem embeddingMap_injective_iff (k : G.Coloring (Fin 2)) (w : RootCoord R b → K)
    (z : FreeCoord R b → K) :
    Function.Injective (embeddingMap k w z) ↔ ∀ vu : SameSidePair k,
      ∃ j, vertexCoord R w z vu.val.1 j ≠ vertexCoord R w z vu.val.2 j := by
  constructor
  · intro h vu
    by_contra! hn
    apply vu.property.1
    exact h (Prod.ext vu.property.2 (funext hn))
  · intro h v u hEq
    by_contra hne
    obtain ⟨j,hj⟩ := h ⟨(v,u),hne,congrArg Prod.fst hEq⟩
    exact hj (congrFun (congrArg Prod.snd hEq) j)

/-- Semantic content of the constructible embedding family. -/
def ValidEmbedding (k : G.Coloring (Fin 2)) (t : CoeffIndex a b d → K)
    (w : RootCoord R b → K) (z : FreeCoord R b → K) : Prop :=
  Function.Injective (embeddingMap k w z) ∧
    ∀ e : OrientedEdge G k,
      edgeCondition t (vertexCoord R w z e.val.1) (vertexCoord R w z e.val.2)

/-- One finite Boolean formula, fixed over the integers. -/
def embeddingExpr (k : G.Coloring (Fin 2)) (R : Finset V) (a b d : ℕ) :
    Formula.Expr ℤ (FamilyVar R a b d) :=
  .and
    (Formula.all fun vu : SameSidePair k => Formula.any fun j : Fin b =>
      .nonzero (vertexVariable R a b d vu.val.1 j - vertexVariable R a b d vu.val.2 j))
    (Formula.all fun ei : OrientedEdge G k × Fin a => .zero
      (evaluationExpr (fun c => X (Sum.inl (Sum.inl c)))
        (Sum.elim (vertexVariable R a b d ei.1.val.1)
          (vertexVariable R a b d ei.1.val.2)) ei.2))

def embeddingFamily (k : G.Coloring (Fin 2)) (R : Finset V) (a b d : ℕ) :
    PolynomialConstructible ℤ (FamilyVar R a b d) :=
  Formula.description (embeddingExpr k R a b d)

@[simp] theorem holds_embeddingExpr (k : G.Coloring (Fin 2)) (t : CoeffIndex a b d → K)
    (w : RootCoord R b → K) (z : FreeCoord R b → K) :
    Formula.Holds (Int.castRingHom K) (Sum.elim (Sum.elim t w) z) (embeddingExpr k R a b d) ↔
      ValidEmbedding k t w z := by
  simp only [embeddingExpr, Formula.Holds, Formula.holds_all, Formula.holds_any]
  simp only [Formula.Holds, eval₂_sub, eval_vertexVariable, sub_ne_zero,
    eval_evaluationExpr]
  have he (e : OrientedEdge G k) :
      (fun j => eval₂ (Int.castRingHom K) (Sum.elim (Sum.elim t w) z)
        (Sum.elim (vertexVariable R a b d e.val.1) (vertexVariable R a b d e.val.2) j)) =
      Sum.elim (vertexCoord R w z e.val.1) (vertexCoord R w z e.val.2) := by
    funext j
    cases j <;> simp
  simp only [he, eval₂_X, Sum.elim_inl, ValidEmbedding,
    embeddingMap_injective_iff, edgeCondition, Prod.forall]

@[simp] theorem holds_embeddingFamily (k : G.Coloring (Fin 2)) (t : CoeffIndex a b d → K)
    (w : RootCoord R b → K) (z : FreeCoord R b → K) :
    (embeddingFamily k R a b d).Holds (Int.castRingHom K) (Sum.elim (Sum.elim t w) z) ↔
      ValidEmbedding k t w z := by
  simp [embeddingFamily]

/-- The semantic conditions give an ordinary injective graph copy. -/
def copyOfValid (k : G.Coloring (Fin 2)) (t : CoeffIndex a b d → K)
    (w : RootCoord R b → K) (z : FreeCoord R b → K) (h : ValidEmbedding k t w z) :
    G.Copy (polynomialHost t) where
  toHom := {
    toFun := embeddingMap k w z
    map_rel' := by
      intro v u hAdj
      rcases edge_color_orientation (c := k) hAdj with ⟨hv,hu⟩ | ⟨hv,hu⟩
      · apply (polynomialHost_adj t _ _).mpr
        exact Or.inl ⟨hv,hu,h.2 ⟨(v,u),hAdj,hv,hu⟩⟩
      · apply (polynomialHost_adj t _ _).mpr
        exact Or.inr ⟨hv,hu,h.2 ⟨(u,v),hAdj.symm,hu,hv⟩⟩ }
  injective' := h.1

abbrev BadWitness (R : Finset V) (b C : ℕ) := RootCoord R b ⊕ (Fin (C+1) × FreeCoord R b)
abbrev BadVar (R : Finset V) (a b d C : ℕ) := CoeffIndex a b d ⊕ BadWitness R b C

def badRename (R : Finset V) (a b d C : ℕ) (i : Fin (C+1)) :
    FamilyVar R a b d → BadVar R a b d C
  | Sum.inl (Sum.inl c) => Sum.inl c
  | Sum.inl (Sum.inr w) => Sum.inr (Sum.inl w)
  | Sum.inr z => Sum.inr (Sum.inr (i,z))

/-- `C+1` distinct nonroot-coordinate tuples, not disjoint-copy witnesses. -/
def badExpr (k : G.Coloring (Fin 2)) (R : Finset V) (a b d C : ℕ) :
    Formula.Expr ℤ (BadVar R a b d C) :=
  .and
    (Formula.all fun i : Fin (C+1) => Formula.rename (badRename R a b d C i)
      (embeddingExpr k R a b d))
    (Formula.all fun ij : {ij : Fin (C+1) × Fin (C+1) // ij.1 ≠ ij.2} =>
      Formula.any fun z : FreeCoord R b => .nonzero
        (X (Sum.inr (Sum.inr (ij.val.1,z))) - X (Sum.inr (Sum.inr (ij.val.2,z)))))

def badFamily (k : G.Coloring (Fin 2)) (R : Finset V) (a b d C : ℕ) :
    PolynomialConstructible ℤ (BadVar R a b d C) := Formula.description (badExpr k R a b d C)

def badCoefficients (k : G.Coloring (Fin 2)) (R : Finset V) (a b d C : ℕ) :
    PolynomialConstructible ℤ (CoeffIndex a b d) := (badFamily k R a b d C).projection

@[simp] theorem holds_badFamily {C : ℕ} (k : G.Coloring (Fin 2)) (t : CoeffIndex a b d → K)
    (w : RootCoord R b → K) (z : Fin (C+1) → FreeCoord R b → K) :
    (badFamily k R a b d C).Holds (Int.castRingHom K)
      (Sum.elim t (Sum.elim w (fun iz => z iz.1 iz.2))) ↔
      (∀ i, ValidEmbedding k t w (z i)) ∧ Function.Injective z := by
  simp only [badFamily, Formula.holds_description, badExpr, Formula.Holds,
    Formula.holds_all, Formula.holds_any, Formula.holds_rename]
  have he (i : Fin (C+1)) :
      Sum.elim t (Sum.elim w (fun iz => z iz.1 iz.2)) ∘ badRename R a b d C i =
        Sum.elim (Sum.elim t w) (z i) := by
    funext j
    rcases j with (j | j) | j <;> rfl
  simp only [he, holds_embeddingExpr, Formula.Holds, eval₂_sub, eval₂_X,
    Sum.elim_inr, sub_ne_zero]
  apply and_congr Iff.rfl
  constructor
  · intro h i j hij
    by_contra hne
    obtain ⟨q,hq⟩ := h ⟨(i,j),hne⟩
    exact hq (congrFun hij q)
  · intro h ij
    by_contra! hn
    exact ij.property (h (funext hn))

theorem badCoefficients_of_witness {C : ℕ} (k : G.Coloring (Fin 2))
    (t : CoeffIndex a b d → K) (w : RootCoord R b → K)
    (z : Fin (C+1) → FreeCoord R b → K) (hz : ∀ i, ValidEmbedding k t w (z i))
    (hinj : Function.Injective z) :
    (badCoefficients k R a b d C).Holds (Int.castRingHom K) t := by
  exact (badFamily k R a b d C).holds_projection_of_witness _ _
    (Sum.elim w (fun iz => z iz.1 iz.2)) ((holds_badFamily k t w z).mpr ⟨hz,hinj⟩)

theorem witness_of_badCoefficients [IsAlgClosed K] {C : ℕ} (k : G.Coloring (Fin 2))
    (t : CoeffIndex a b d → K)
    (ht : (badCoefficients k R a b d C).Holds (Int.castRingHom K) t) :
    ∃ w : RootCoord R b → K, ∃ z : Fin (C+1) → FreeCoord R b → K,
      (∀ i, ValidEmbedding k t w (z i)) ∧ Function.Injective z := by
  obtain ⟨y,hy⟩ := ((badFamily k R a b d C).holds_projection _ t).mp ht
  refine ⟨y ∘ Sum.inl,fun i z => y (Sum.inr (i,z)),?_⟩
  apply (holds_badFamily k t _ _).mp
  convert hy using 1
  congr 1
  funext j
  rcases j with j | (j | ⟨i,z⟩) <;> rfl

/-- More than the universal finite-fiber bound forces geometric infinitude. -/
theorem infinite_embeddingFiber [IsAlgClosed K] {C : ℕ} (k : G.Coloring (Fin 2))
    (hC : (embeddingFamily k R a b d).finiteFiberBound ≤ C)
    (t : CoeffIndex a b d → K) (w : RootCoord R b → K)
    (z : Fin (C+1) → FreeCoord R b → K) (hz : ∀ i, ValidEmbedding k t w (z i))
    (hinj : Function.Injective z) :
    ((embeddingFamily k R a b d).fiber (Int.castRingHom K) (Sum.elim t w)).Infinite := by
  intro hf
  let S := (embeddingFamily k R a b d).fiber (Int.castRingHom K) (Sum.elim t w)
  letI : Fintype S := hf.fintype
  let f : Fin (C+1) → S := fun i => ⟨z i,(holds_embeddingFamily k t w (z i)).mpr (hz i)⟩
  have hfi : Function.Injective f := fun i j h => hinj (congrArg Subtype.val h)
  have hc : C+1 ≤ S.ncard := by
    have hc := Fintype.card_le_of_injective f hfi
    rw [Fintype.card_fin] at hc
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hc
  have hb := (embeddingFamily k R a b d).finiteFiber_ncard_le
    (Int.castRingHom K) (Sum.elim t w) hf
  exact (Nat.not_succ_le_self C) (hc.trans (hb.trans hC))

end Erdos571Proof.RootedPowerLower
