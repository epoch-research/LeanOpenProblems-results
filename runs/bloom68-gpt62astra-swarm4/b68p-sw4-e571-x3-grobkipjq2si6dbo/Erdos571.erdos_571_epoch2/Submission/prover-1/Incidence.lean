import FormalConjecturesUtil

/-!
# The bipartite incidence host for Erdős 571

The edge with parameters `(x,z)` joins `x` on the left to `(P x z,z)` on the right.
Nothing about `P` (in particular, no polynomial or field structure) is needed here.
-/

namespace Erdos571

open SimpleGraph

/-- `B` indexes the left coordinates; `A` and `C` index the two blocks on the right. -/
abbrev IncidenceVertex (B A C K : Type*) := (B → K) ⊕ ((A → K) × (C → K))

variable {B A C K : Type*} (P : (B → K) → (C → K) → (A → K))

/-- A functional incidence graph: the first block of the right endpoint is prescribed
by the left endpoint and the second block of the right endpoint. -/
def incidenceHost : SimpleGraph (IncidenceVertex B A C K) where
  Adj
    | .inl x, .inr t | .inr t, .inl x => t.1 = P x t.2
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm u v h := by cases u <;> cases v <;> exact h
  loopless.irrefl u := by cases u <;> exact id

instance [DecidableEq (A → K)] : DecidableRel (incidenceHost P).Adj
  | .inl x, .inr t | .inr t, .inl x => inferInstanceAs (Decidable (t.1 = P x t.2))
  | .inl _, .inl _ | .inr _, .inr _ => inferInstanceAs (Decidable False)

@[simp] theorem incidenceHost_adj_inl_inr (x : B → K) (t : (A → K) × (C → K)) :
    (incidenceHost P).Adj (.inl x) (.inr t) ↔ t.1 = P x t.2 := Iff.rfl

@[simp] theorem incidenceHost_adj_inr_inl (t : (A → K) × (C → K)) (x : B → K) :
    (incidenceHost P).Adj (.inr t) (.inl x) ↔ t.1 = P x t.2 := Iff.rfl

@[simp] theorem incidenceHost_not_adj_inl_inl (x x' : B → K) :
    ¬ (incidenceHost P).Adj (.inl x) (.inl x') := id

@[simp] theorem incidenceHost_not_adj_inr_inr (t t' : (A → K) × (C → K)) :
    ¬ (incidenceHost P).Adj (.inr t) (.inr t') := id

/-- `Sum.isRight` is the fixed Boolean coloring of the host (`false` = left). -/
theorem incidenceHost_side_ne_of_adj {u v : IncidenceVertex B A C K}
    (h : (incidenceHost P).Adj u v) : u.isRight ≠ v.isRight := by
  cases u <;> cases v <;> simp_all

theorem incidenceHost_isBipartiteWith :
    (incidenceHost P).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.isCompl_range_inl_range_inr.disjoint
  mem_of_adj := by rintro (x | t) (x' | t') h <;> simp_all

theorem incidenceHost_isBipartite : (incidenceHost P).IsBipartite :=
  (incidenceHost_isBipartiteWith P).isBipartite

/-- Parameterization of unordered edges, including both the adjacency equation and
which endpoint is on which side. -/
def incidenceEdge (p : (B → K) × (C → K)) : (incidenceHost P).edgeSet :=
  ⟨s(.inl p.1, .inr (P p.1 p.2, p.2)), rfl⟩

theorem incidenceEdge_bijective : Function.Bijective (incidenceEdge P) := by
  constructor
  · rintro ⟨x, z⟩ ⟨x', z'⟩ h
    have he := congrArg Subtype.val h
    change s(Sum.inl x, Sum.inr (P x z, z)) = s(Sum.inl x', Sum.inr (P x' z', z')) at he
    simp at he
    exact Prod.ext he.1 he.2.2
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with | _ u v =>
    cases u with
    | inl x =>
      obtain x' | ⟨y, z⟩ := v
      · simp at he
      · have hy : y = P x z := he
        subst y
        exact ⟨(x, z), rfl⟩
    | inr t =>
      obtain ⟨y, z⟩ := t
      obtain x | t' := v
      · have hy : y = P x z := he
        subst y
        exact ⟨(x, z), Subtype.ext Sym2.eq_swap⟩
      · simp at he

/-- In particular, distinct edges always give distinct pairs of input tuples to `P`. -/
noncomputable def incidenceEdgeEquiv : ((B → K) × (C → K)) ≃ (incidenceHost P).edgeSet :=
  Equiv.ofBijective _ (incidenceEdge_bijective P)

@[simp] theorem incidenceEdgeEquiv_apply (p : (B → K) × (C → K)) :
    incidenceEdgeEquiv P p = incidenceEdge P p := rfl

/-- Vertex count with mere finiteness assumptions. -/
theorem incidenceVertex_natCard (B A C K : Type*) [Finite B] [Finite A] [Finite C] [Finite K] :
    Nat.card (IncidenceVertex B A C K) =
      Nat.card K ^ Nat.card B + Nat.card K ^ (Nat.card A + Nat.card C) := by
  simp only [IncidenceVertex, Nat.card_sum, Nat.card_prod, Nat.card_fun, pow_add]

/-- The edge count does not involve `A`: `y` is uniquely determined. -/
theorem incidenceHost_natCard_edgeSet [Finite B] [Finite C] :
    Nat.card (incidenceHost P).edgeSet = Nat.card K ^ (Nat.card B + Nat.card C) := by
  rw [← Nat.card_congr (incidenceEdgeEquiv P)]
  simp only [Nat.card_prod, Nat.card_fun, pow_add]

theorem incidenceVertex_card (B A C K : Type*) [Fintype B] [Fintype A] [Fintype C] [Fintype K]
    [Fintype (IncidenceVertex B A C K)] :
    Fintype.card (IncidenceVertex B A C K) =
      Fintype.card K ^ Fintype.card B + Fintype.card K ^ (Fintype.card A + Fintype.card C) := by
  simpa only [Nat.card_eq_fintype_card] using incidenceVertex_natCard B A C K

theorem incidenceHost_card_edgeFinset [Fintype B] [Fintype C] [Fintype K]
    [Fintype (incidenceHost P).edgeSet] :
    (incidenceHost P).edgeFinset.card = Fintype.card K ^ (Fintype.card B + Fintype.card C) := by
  rw [edgeFinset_card]
  simpa only [Nat.card_eq_fintype_card] using incidenceHost_natCard_edgeSet P

/- Orienting copies and extracting coordinates. -/

variable {P} {V : Type*} {S : SimpleGraph V}

/-- Two proper Boolean labelings of a preconnected graph differ by a single global
swap. The empty graph on the empty vertex type is allowed. -/
theorem preconnected_boolColorings_xor (hS : S.Preconnected) (label other : V → Bool)
    (hl : ∀ ⦃u v⦄, S.Adj u v → label u ≠ label v)
    (ho : ∀ ⦃u v⦄, S.Adj u v → other u ≠ other v) :
    ∃ swap : Bool, ∀ v, other v = (label v ^^ swap) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨false, fun v => (hV.false v).elim⟩
  obtain ⟨v₀⟩ := hV
  refine ⟨label v₀ ^^ other v₀, fun v => ?_⟩
  have hr := (S.reachable_iff_reflTransGen v₀ v).mp (hS v₀ v)
  induction hr with
  | refl => rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  | tail _ e ih =>
    rw [Bool.eq_not_of_ne (ho e.symm), Bool.eq_not_of_ne (hl e.symm), Bool.not_xor, ih]

/-- A copy respects the given bipartition everywhere, or reverses it everywhere.
`false` is the host's left side and `true` its right side. -/
theorem incidenceCopy_orientation (f : S.Copy (incidenceHost P)) (hS : S.Preconnected)
    (label : V → Bool) (hl : ∀ ⦃u v⦄, S.Adj u v → label u ≠ label v) :
    ∃ swap : Bool, ∀ v, (f v).isRight = (label v ^^ swap) :=
  preconnected_boolColorings_xor hS label (fun v => (f v).isRight) hl
    (fun _ _ h => incidenceHost_side_ne_of_adj P (f.toHom.map_adj h))

/-- Once `swap` has been obtained from `incidenceCopy_orientation`, restrict the copy
to its two color classes. Both coordinate maps are embeddings, recover the original
vertex images, and satisfy the incidence equation for every source edge. -/
theorem incidenceCopy_sideMaps (f : S.Copy (incidenceHost P)) {label : V → Bool} {swap : Bool}
    (hswap : ∀ v, (f v).isRight = (label v ^^ swap)) :
    ∃ X : {u : V // label u = swap} ↪ (B → K),
    ∃ T : {v : V // label v = !swap} ↪ ((A → K) × (C → K)),
      (∀ u : {w // label w = swap}, f u = .inl (X u)) ∧
      (∀ v : {w // label w = !swap}, f v = .inr (T v)) ∧
      ∀ (u : {w // label w = swap}) (v : {w // label w = !swap}),
        S.Adj (u : V) (v : V) → (T v).1 = P (X u) (T v).2 := by
  have hL (u : {u : V // label u = swap}) : (f (u : V)).isLeft :=
    Sum.isRight_eq_false.mp (by rw [hswap, u.property, Bool.xor_self])
  have hR (v : {v : V // label v = !swap}) : (f (v : V)).isRight := by
    rw [hswap, v.property, Bool.not_xor_self]
  let X (u : {u : V // label u = swap}) := (f (u : V)).getLeft (hL u)
  let T (v : {v : V // label v = !swap}) := (f (v : V)).getRight (hR v)
  have hx (u : {w // label w = swap}) : f u = .inl (X u) := Sum.eq_left_getLeft_of_isLeft (hL u)
  have ht (v : {w // label w = !swap}) : f v = .inr (T v) := Sum.eq_right_getRight_of_isRight (hR v)
  have hXi : Function.Injective X := fun u v e =>
    Subtype.ext (f.injective ((hx u).trans ((congrArg Sum.inl e).trans (hx v).symm)))
  have hTi : Function.Injective T := fun u v e =>
    Subtype.ext (f.injective ((ht u).trans ((congrArg Sum.inr e).trans (ht v).symm)))
  refine ⟨⟨X, hXi⟩, ⟨T, hTi⟩, hx, ht, ?_⟩
  intro u v h
  have he : (incidenceHost P).Adj (f (u : V)) (f (v : V)) := f.toHom.map_adj h
  rw [hx u, ht v] at he
  exact he

/-- Distinct unordered edges of a copy yield distinct inputs to `P`. -/
noncomputable def incidenceCopy_edgeInputs (f : S.Copy (incidenceHost P)) :
    S.edgeSet ↪ ((B → K) × (C → K)) :=
  f.mapEdgeSet.trans (incidenceEdgeEquiv P).symm.toEmbedding

/-- The input computed by `incidenceCopy_edgeInputs` really is `(x,z)`, with no
choice of an order on the source vertices. -/
theorem incidenceCopy_edgeInputs_apply (f : S.Copy (incidenceHost P)) {u v : V}
    (h : S.Adj u v) {x : B → K} {t : (A → K) × (C → K)}
    (hu : f u = .inl x) (hv : f v = .inr t) :
    incidenceCopy_edgeInputs f ⟨s(u, v), h⟩ = (x, t.2) := by
  have hadj : (incidenceHost P).Adj (f u) (f v) := f.toHom.map_adj h
  rw [hu, hv, incidenceHost_adj_inl_inr] at hadj
  apply (incidenceEdgeEquiv P).injective
  change incidenceEdgeEquiv P ((incidenceEdgeEquiv P).symm _) = _
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change s(f u, f v) = s(.inl x, .inr (P x t.2, t.2))
  rw [hu, hv, ← hadj]

end Erdos571
