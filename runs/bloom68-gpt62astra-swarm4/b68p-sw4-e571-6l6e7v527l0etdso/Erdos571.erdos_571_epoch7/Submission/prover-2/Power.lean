import FormalConjecturesUtil

/-! # Pasting copies of a graph along a common set of roots -/

namespace E571

/-- Include one copy, fixing the roots and tagging the nonroots with `t`. -/
def pasteEmb {R A T : Type} (t : T) : (R ⊕ A) ↪ (R ⊕ T × A) :=
  (Function.Embedding.refl R).sumMap (.sectR t A)

@[simp] theorem pasteEmb_inl {R A T : Type} (t : T) (r : R) :
    pasteEmb (A := A) t (.inl r) = .inl r := rfl

@[simp] theorem pasteEmb_inr {R A T : Type} (t : T) (a : A) :
    pasteEmb (R := R) t (.inr a) = .inr (t, a) := rfl

@[simp] theorem paste_proj {R A T : Type} (t : T) (v : R ⊕ A) :
    Sum.map id Prod.snd (pasteEmb t v) = v := by
  cases v <;> rfl

@[simp] theorem paste_map {R A T U : Type} (f : T → U) (t : T) (v : R ⊕ A) :
    Sum.map id (Prod.map f id) (pasteEmb t v) = pasteEmb (f t) v := by
  cases v <;> rfl

/-- The union of `m` copies of `G` with their roots identified. -/
noncomputable def rpaste {R A : Type} (G : SimpleGraph (R ⊕ A)) (m : ℕ) :
    SimpleGraph (R ⊕ Fin m × A) :=
  ⨆ i : Fin m, G.map (pasteEmb i)

theorem paste_adj {R A : Type} (G : SimpleGraph (R ⊕ A)) (m : ℕ) (i : Fin m)
    {x y : R ⊕ A} (h : G.Adj x y) : (rpaste G m).Adj (pasteEmb i x) (pasteEmb i y) :=
  SimpleGraph.iSup_adj.mpr ⟨i, SimpleGraph.map_adj_apply.mpr h⟩

/-- The two chosen representatives of an edge are adjacent. -/
theorem edge_out_adj {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    G.Adj e.1.out.1 e.1.out.2 := by
  change Quot.mk _ e.1.out ∈ G.edgeSet
  rw [e.1.out_eq]
  exact e.property

/-- The ordered endpoints of the chosen representative of an edge in a tagged copy. -/
@[simps fst snd]
noncomputable def ePair {R A T : Type} {G : SimpleGraph (R ⊕ A)} (te : T × G.edgeSet) :
    (R ⊕ T × A) × (R ⊕ T × A) :=
  (pasteEmb te.1 te.2.1.out.1, pasteEmb te.1 te.2.1.out.2)

/-- Forgetting the tags recovers the underlying endpoints; a nonroot endpoint
then recovers the tag itself. -/
private theorem recover_paste {R A T : Type} {G : SimpleGraph (R ⊕ A)}
    (hr : ∀ r s : R, ¬G.Adj (.inl r) (.inl s)) {i j : T}
    {p q : (R ⊕ A) × (R ⊕ A)} (hp : G.Adj p.1 p.2)
    (h : (pasteEmb i p.1, pasteEmb i p.2) = (pasteEmb j q.1, pasteEmb j q.2)) :
    i = j ∧ p = q := by
  have hpq : p = q := by
    simpa only [Prod.map_apply, paste_proj, Prod.mk.eta] using
      congrArg (Prod.map (Sum.map id Prod.snd) (Sum.map id Prod.snd)) h
  refine ⟨?_, hpq⟩
  subst q
  obtain ⟨u, v⟩ := p
  cases u with
  | inr a => exact congrArg Prod.fst (Sum.inr.inj (congrArg Prod.fst h))
  | inl r =>
    cases v with
    | inr a => exact congrArg Prod.fst (Sum.inr.inj (congrArg Prod.snd h))
    | inl s => exact (hr r s hp).elim

/-- With no root-root edges, an unordered pasted edge determines both its
copy index and its original edge. -/
theorem epair_injective_mod_swap {R A T : Type} (G : SimpleGraph (R ⊕ A))
    (hr : ∀ r s : R, ¬G.Adj (.inl r) (.inl s)) {x y : T × G.edgeSet}
    (h : ePair x = ePair y ∨ ePair x = (ePair y).swap) : x = y := by
  have recover (q : (R ⊕ A) × (R ⊕ A))
      (hq : ePair x = (pasteEmb y.1 q.1, pasteEmb y.1 q.2)) :
      x.1 = y.1 ∧ x.2.1.out = q :=
    recover_paste hr (edge_out_adj G x.2) hq
  obtain ⟨ht, he⟩ : x.1 = y.1 ∧ (x.2.1.out = y.2.1.out ∨ x.2.1.out = y.2.1.out.swap) := by
    rcases h with h | h
    · exact (recover y.2.1.out h).imp_right Or.inl
    · exact (recover y.2.1.out.swap h).imp_right Or.inr
  exact Prod.ext ht (Subtype.ext (x.2.1.out_eq.symm.trans
    ((Sym2.mk_eq_mk_iff.mpr he).trans y.2.1.out_eq)))

end E571
