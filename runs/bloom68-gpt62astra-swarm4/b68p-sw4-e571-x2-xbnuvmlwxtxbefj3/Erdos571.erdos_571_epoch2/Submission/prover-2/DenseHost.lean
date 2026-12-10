import Submission.PowerGraph

/-!
# Counting edges of the two-sided function host

An edge is uniquely specified by the last `s` coordinates of its left vertex and
all `a + s` coordinates of its right vertex: the functions `g` prescribe the first
`a` left coordinates. This needs no field operations or nonemptiness assumptions.
-/

namespace Erdos571.DenseHost

open PowerGraph SimpleGraph

/-- In a two-sided host each undirected edge has a unique left-to-right representative. -/
noncomputable def hostEdgeEquiv {T : Type*} (E : T → T → Prop) :
    {p : T × T // E p.1 p.2} ≃ (host E).edgeSet := by
  refine Equiv.ofBijective (fun p ↦ ⟨s(Sum.inl p.1.1, Sum.inr p.1.2),
    (host_inl_inr E _ _).mpr p.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, hxy⟩ ⟨⟨x', y'⟩, hxy'⟩ h
    apply Subtype.ext
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hx, hy⟩ | ⟨hx, _⟩
    · exact Prod.ext (Sum.inl.inj hx) (Sum.inr.inj hy)
    · cases hx
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      cases u with
      | inl x =>
        cases v with
        | inl x' => exact (host_not_inl_inl E x x' he).elim
        | inr y => exact ⟨⟨(x, y), (host_inl_inr E _ _).mp he⟩, rfl⟩
      | inr y =>
        cases v with
        | inl x => exact ⟨⟨(x, y), (host_inr_inl E _ _).mp he⟩, Subtype.ext Sym2.eq_swap⟩
        | inr y' => exact (host_not_inr_inr E y y' he).elim

/-- Coordinate tuples on either side of the host. -/
abbrev Side (K : Type*) (a s : ℕ) := Fin (a + s) → K

variable {K : Type*} {a s : ℕ} (g : Fin a → (Fin (s + (a + s)) → K) → K)

/-- The `a` outputs on the left are functions of the left tail and the right vertex. -/
def rel (x y : Side K a s) : Prop :=
  ∀ o, g o (Fin.append (x ∘ Fin.natAdd a) y) = x (Fin.castAdd s o)

/-- Forget the prescribed outputs. Conversely, append the given tail to the outputs
computed by `g`, recovering the unique admissible left vertex. -/
def relEquiv : {p : Side K a s × Side K a s // rel g p.1 p.2} ≃
    (Fin s → K) × Side K a s where
  toFun p := (p.1.1 ∘ Fin.natAdd a, p.1.2)
  invFun := fun ⟨u, y⟩ ↦ ⟨(Fin.append (fun o ↦ g o (Fin.append u y)) u, y), by
    simp [rel, Function.comp_def]⟩
  left_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    change Fin.append (fun o ↦ g o (Fin.append (x ∘ Fin.natAdd a) y)) (x ∘ Fin.natAdd a) = x
    rw [show (fun o ↦ g o (Fin.append (x ∘ Fin.natAdd a) y)) = x ∘ Fin.castAdd s from funext h]
    exact Fin.append_castAdd_natAdd
  right_inv := by
    rintro ⟨u, y⟩
    simp [Function.comp_def]

/-- The number of undirected edges; the formula is independent of `g`. -/
theorem card_edgeFinset [Fintype K] [Fintype (host (rel g)).edgeSet] :
    (host (rel g)).edgeFinset.card = Fintype.card K ^ (s + (a + s)) := by
  rw [edgeFinset_card, Fintype.card_congr ((hostEdgeEquiv (rel g)).symm.trans (relEquiv g))]
  simp [Side, pow_add]

/-- The two parts of the host each have `|K| ^ (a + s)` vertices. -/
theorem card_vertices (K : Type*) [Fintype K] (a s : ℕ) :
    Fintype.card (Side K a s ⊕ Side K a s) = 2 * Fintype.card K ^ (a + s) := by
  simp [Side, two_mul]

/-- The same host relabelled on the initial segment of the stated vertex count. -/
noncomputable def finGraph [Fintype K] : SimpleGraph (Fin (2 * Fintype.card K ^ (a + s))) :=
  (host (rel g)).map (Fintype.equivFinOfCardEq (card_vertices K a s)).toEmbedding

/-- The relabelling preserves the full graph, not just its size. -/
noncomputable def finGraphIso [Fintype K] : host (rel g) ≃g finGraph g :=
  Iso.map (Fintype.equivFinOfCardEq (card_vertices K a s)) _

/-- Edge count for the `Fin`-labelled version. -/
theorem card_finGraph_edgeFinset [Fintype K] [Fintype (finGraph g).edgeSet] :
    (finGraph g).edgeFinset.card = Fintype.card K ^ (s + (a + s)) := by
  classical
  exact (finGraphIso g).card_edgeFinset_eq.symm.trans (card_edgeFinset g)

end Erdos571.DenseHost
