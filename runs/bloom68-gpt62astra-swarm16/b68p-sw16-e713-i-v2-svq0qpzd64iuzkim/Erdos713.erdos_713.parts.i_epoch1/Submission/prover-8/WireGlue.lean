import FormalConjecturesUtil

/-! # Gluing resilient routes with ordinary (globally distinct) labels

`V₀` indexes the shared roles already assigned by an embedding `e`. The remaining
roles of route `j` are indexed by `D j`. Its local predicate `Q j` may mention
`e` and the host graph: e.g. it can require each internal spoke, each consecutive
track edge, and each track attachment to the *prescribed* endpoint labels.

No finiteness, nonemptiness, or bipartite tagging of the host label type is assumed.
In particular, a collision between labels of opposite geometric sorts is forbidden
if they represent the same ordinary vertex.
-/

namespace Erdos713.WireGlue

open Finset

/-- A uniform upper bound on the number of ordinary labels already used at any step. -/
def budget (V₀ : Type*) {J : Type*} (D : J → Type*)
    [Fintype V₀] [Fintype J] [∀ j, Fintype (D j)] : ℕ :=
  Fintype.card V₀ + ∑ j, Fintype.card (D j)

variable {V₀ J V : Type*} {D : J → Type*}
variable [Fintype V₀] [Fintype J] [∀ j, Fintype (D j)]

/-- Use this rewriting lemma when the graph library already knows the total
number of roles. There is no need to enumerate any role type. -/
theorem budget_eq_card (V₀ : Type*) [Fintype V₀] (D : J → Type*) [∀ j, Fintype (D j)] :
    budget V₀ D = Fintype.card (V₀ ⊕ Σ j, D j) := by
  simp only [budget, Fintype.card_sum, Fintype.card_sigma]

/-- Greedily choose all private routes. Each route only ever has to avoid the
shared labels and the (finitely many) previously selected private labels. The
output is one embedding, including the shared endpoints exactly once. -/
theorem exists_glue (e : V₀ ↪ V) (Q : ∀ j, (D j → V) → Prop)
    (pick : ∀ j (B : Finset V), B.card ≤ budget V₀ D →
      ∃ f : D j ↪ V, Q j f ∧ ∀ x, f x ∉ B) :
    ∃ F : (V₀ ⊕ Σ j, D j) ↪ V,
      (∀ a, F (.inl a) = e a) ∧ ∀ j, Q j (fun x => F (.inr ⟨j, x⟩)) := by
  classical
  -- Values outside `s` are immaterial; using a total family avoids casting private roles.
  have place (s : Finset J) : ∃ f : ∀ j, D j ↪ V,
      (∀ i ∈ s, Q i (f i) ∧ ∀ a x, e a ≠ f i x) ∧
      ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ∀ x y, f i x ≠ f k y := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun j => (pick j ∅ (by simp)).choose, by simp, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨f, hQ, hsep⟩ := ih
      let used (i : J) := univ.map (f i)
      let B := univ.map e ∪ s.biUnion used
      have hB : B.card ≤ budget V₀ D := calc
        B.card ≤ (univ.map e).card + (s.biUnion used).card := card_union_le ..
        _ ≤ (univ.map e).card + ∑ i ∈ s, (used i).card :=
          Nat.add_le_add_left card_biUnion_le _
        _ = Fintype.card V₀ + ∑ i ∈ s, Fintype.card (D i) := by simp [used]
        _ ≤ budget V₀ D := Nat.add_le_add_left
          (sum_le_univ_sum_of_nonneg fun i => Nat.zero_le (Fintype.card (D i))) _
      obtain ⟨g, hg, fresh⟩ := pick j B hB
      have end_ne (a : V₀) (x : D j) : e a ≠ g x := by
        intro h
        apply fresh x
        rw [← h]
        exact mem_union_left _ (mem_map_of_mem _ (mem_univ a))
      have old_ne (i : J) (hi : i ∈ s) (x : D j) (y : D i) : g x ≠ f i y := by
        intro h
        apply fresh x
        rw [h]
        exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_map_of_mem _ (mem_univ y)⟩)
      refine ⟨Function.update f j g, ?_, ?_⟩
      · intro i hi
        by_cases h : i = j
        · subst i
          simpa only [Function.update_self] using And.intro hg end_ne
        · simpa only [Function.update_of_ne h] using hQ i ((mem_insert.mp hi).resolve_left h)
      · intro i hi k hk hik x y
        by_cases h : i = j
        · subst i
          have hk' := (mem_insert.mp hk).resolve_left hik.symm
          simpa only [Function.update_self, Function.update_of_ne hik.symm] using old_ne k hk' x y
        · have hi' := (mem_insert.mp hi).resolve_left h
          by_cases h' : k = j
          · subst k
            simpa only [Function.update_self, Function.update_of_ne h] using (old_ne i hi' y x).symm
          · have hk' := (mem_insert.mp hk).resolve_left h'
            simpa only [Function.update_of_ne h, Function.update_of_ne h'] using hsep i hi' k hk' hik x y
  obtain ⟨f, hQ, hsep⟩ := place univ
  let priv (w : Σ j, D j) := f w.1 w.2
  have hi : Function.Injective priv := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) ((f i).injective h)
    · exact (hsep i (mem_univ _) j (mem_univ _) hij x y h).elim
  exact ⟨⟨Sum.elim e priv, e.injective.sumElim hi (fun a w => (hQ w.1 (mem_univ _)).2 a w.2)⟩,
    fun _ => rfl, fun j => (hQ j (mem_univ _)).1⟩

/-- The usual route supplier only accepts a list disjoint from its own endpoint
states `E j`, and already avoids those states. Subtract `E j` from the greedy
list; all *other* endpoint slots and all previous private roles are still protected.
`E j` need not be the whole common endpoint set, nor even be contained in it. -/
theorem exists_glue_relative (e : V₀ ↪ V) (Q : ∀ j, (D j → V) → Prop) (E : J → Finset V)
    (pick : ∀ j (B : Finset V), B.card ≤ budget V₀ D → Disjoint B (E j) →
      ∃ f : D j ↪ V, Q j f ∧ (∀ x, f x ∉ B) ∧ ∀ x, f x ∉ E j) :
    ∃ F : (V₀ ⊕ Σ j, D j) ↪ V,
      (∀ a, F (.inl a) = e a) ∧ ∀ j, Q j (fun x => F (.inr ⟨j, x⟩)) := by
  classical
  apply exists_glue e Q
  intro j B hB
  obtain ⟨f, hf, hlist, hend⟩ := pick j (B \ E j)
    ((card_le_card sdiff_subset).trans hB) sdiff_disjoint
  exact ⟨f, hf, fun x hx => hlist x (mem_sdiff.mpr ⟨hx, hend x⟩)⟩

/-- Keep a given additional footprint: e.g. the terminal's last 5-slot state and
the two new labels on the detour. These are **fixed** injectively and distinct
from the endpoints; only the remaining roles belong in `D`. This time every
route sees both endpoints and pins in the collision budget. -/
theorem exists_glue_pinned {P : Type*} [Fintype P] (e : V₀ ↪ V) (pin : P ↪ V)
    (apart : ∀ a p, e a ≠ pin p) (Q : ∀ j, (D j → V) → Prop) (E : J → Finset V)
    (pick : ∀ j (B : Finset V), B.card ≤ budget (V₀ ⊕ P) D → Disjoint B (E j) →
      ∃ f : D j ↪ V, Q j f ∧ (∀ x, f x ∉ B) ∧ ∀ x, f x ∉ E j) :
    ∃ F : ((V₀ ⊕ P) ⊕ Σ j, D j) ↪ V,
      (∀ a, F (.inl (.inl a)) = e a) ∧ (∀ p, F (.inl (.inr p)) = pin p) ∧
        ∀ j, Q j (fun x => F (.inr ⟨j, x⟩)) := by
  let fixed : V₀ ⊕ P ↪ V := ⟨Sum.elim e pin, e.injective.sumElim pin.injective apart⟩
  obtain ⟨F, h, hQ⟩ := exists_glue_relative fixed Q E pick
  exact ⟨F, fun a => h (.inl a), fun p => h (.inr p), hQ⟩

/-- If the pins are for vertices *outside* the graph being embedded (for
instance the two detour vertices outside the deletion), recover an embedding
on the original roles together with explicit avoidance of every pin. -/
theorem exists_glue_reserving {P : Type*} [Fintype P] (e : V₀ ↪ V) (pin : P ↪ V)
    (apart : ∀ a p, e a ≠ pin p) (Q : ∀ j, (D j → V) → Prop) (E : J → Finset V)
    (pick : ∀ j (B : Finset V), B.card ≤ budget (V₀ ⊕ P) D → Disjoint B (E j) →
      ∃ f : D j ↪ V, Q j f ∧ (∀ x, f x ∉ B) ∧ ∀ x, f x ∉ E j) :
    ∃ F : (V₀ ⊕ Σ j, D j) ↪ V,
      (∀ a, F (.inl a) = e a) ∧ (∀ j, Q j (fun x => F (.inr ⟨j, x⟩))) ∧
        ∀ v p, F v ≠ pin p := by
  obtain ⟨F, he, hp, hQ⟩ := exists_glue_pinned e pin apart Q E pick
  let skip : (V₀ ⊕ Σ j, D j) ↪ ((V₀ ⊕ P) ⊕ Σ j, D j) :=
    Function.Embedding.inl.sumMap (.refl _)
  refine ⟨skip.trans F, he, hQ, ?_⟩
  intro v p
  change F (skip v) ≠ pin p
  rw [← hp p]
  apply F.injective.ne
  cases v <;> simp [skip]

/-- Freeze specified coordinates *within* each private domain but return an
embedding on the unmodified role type. For example, freeze exactly the last
five internal slots of the terminal wire; place extra detour pins in `V₀`.
The supplier chooses labels only on the complement of `P j`. The predicate is
checked on its completed route and the budget still counts each role once. -/
theorem exists_glue_frozen (P : ∀ j, D j → Prop) [∀ j, DecidablePred (P j)]
    (fixed : (V₀ ⊕ Σ j, {x : D j // P j x}) ↪ V)
    (Q : ∀ j, (D j → V) → Prop) (E : J → Finset V)
    (pick : ∀ j (B : Finset V), B.card ≤ budget V₀ D → Disjoint B (E j) →
      ∃ f : {x : D j // ¬P j x} ↪ V,
        Q j (fun x => if h : P j x then fixed (.inr ⟨j, ⟨x, h⟩⟩) else f ⟨x, h⟩) ∧
        (∀ x, f x ∉ B) ∧ ∀ x, f x ∉ E j) :
    ∃ F : (V₀ ⊕ Σ j, D j) ↪ V,
      (∀ a, F (.inl a) = fixed (.inl a)) ∧
      (∀ j x (h : P j x), F (.inr ⟨j, x⟩) = fixed (.inr ⟨j, ⟨x, h⟩⟩)) ∧
        ∀ j, Q j (fun x => F (.inr ⟨j, x⟩)) := by
  let pinned (j : J) := {x : D j // P j x}
  let free (j : J) := {x : D j // ¬P j x}
  let move : (V₀ ⊕ Σ j, D j) ≃ ((V₀ ⊕ Σ j, pinned j) ⊕ Σ j, free j) :=
    ((Equiv.refl V₀).sumCongr ((Equiv.sigmaCongrRight fun j => (Equiv.sumCompl (P j)).symm).trans
      (Equiv.sigmaSumDistrib pinned free))).trans (Equiv.sumAssoc ..).symm
  have cap : budget (V₀ ⊕ Σ j, pinned j) free = budget V₀ D :=
    (budget_eq_card ..).trans ((Fintype.card_congr move.symm).trans (budget_eq_card ..).symm)
  let fill (j : J) (f : free j → V) (x : D j) :=
    if h : P j x then fixed (.inr ⟨j, ⟨x, h⟩⟩) else f ⟨x, h⟩
  obtain ⟨F, hf, hQ⟩ := exists_glue_relative fixed (fun j f => Q j (fill j f)) E
    (fun j B hb hdis => pick j B (cap ▸ hb) hdis)
  have pos (j : J) (x : D j) (h : P j x) :
      move (.inr ⟨j, x⟩) = .inl (.inr ⟨j, ⟨x, h⟩⟩) := by simp [move, h]
  have neg (j : J) (x : D j) (h : ¬P j x) :
      move (.inr ⟨j, x⟩) = .inr ⟨j, ⟨x, h⟩⟩ := by simp [move, h]
  refine ⟨move.toEmbedding.trans F, fun a => hf (.inl a), ?_, ?_⟩
  · intro j x h
    exact (congrArg F (pos j x h)).trans (hf _)
  · intro j
    have same : (fun x : D j => F (move (.inr ⟨j, x⟩))) = fill j (fun y => F (.inr ⟨j, y⟩)) := by
      funext x
      by_cases h : P j x
      · simpa only [fill, dif_pos h, pos j x h] using hf (.inr ⟨j, ⟨x, h⟩⟩)
      · simp only [fill, dif_neg h, neg j x h]
    exact same ▸ hQ j

end Erdos713.WireGlue
