import Mathlib

/-! The branch graph has the seven entries of a Fano quadrangle, seven triple
centers, a universal center, and a vertex splitting the last diagonal flag.
`J` subdivides each of its 29 edges once, with separate middle vertices. -/

namespace Shadow713

open SimpleGraph

/-- Order of the corner/diagonal entries on the six sides and the closing line. -/
def rows : Fin 7 → Fin 3 → Fin 7 :=
  ![![0,1,4], ![2,3,4], ![0,2,5], ![1,3,5], ![0,3,6], ![1,2,6], ![4,5,6]]

/-- First end of each branch edge; slot 20 is the split entry of the closing line. -/
def fst : Fin 29 → Fin 16 :=
  ![0,1,4,2,3,4,0,2,5,1,3,5,0,3,6,1,2,6,4,5,15,0,1,2,3,4,5,6,6]

/-- Slots 21 through 27 give the universal center, and 28 finishes the split. -/
def snd : Fin 29 → Fin 16 :=
  ![7,7,7,8,8,8,9,9,9,10,10,10,11,11,11,12,12,12,13,13,13,14,14,14,14,14,14,14,15]

abbrev VJ := Fin 16 ⊕ Fin 29

def J : SimpleGraph VJ where
  Adj
    | .inl p, .inr e | .inr e, .inl p => p = fst e ∨ p = snd e
    | _, _ => False
  symm := ⟨by rintro (p|e) (p'|e') h <;> exact h⟩
  loopless := ⟨by rintro (p|e) <;> exact id⟩

instance : DecidableRel J.Adj := by
  rintro (p|e) (p'|e') <;> dsimp only [J] <;> infer_instance

theorem J_bipartite : J.IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) ?_⟩
  rintro (p|e) (p'|e') h <;> first | exact h.elim | exact zero_ne_one | exact one_ne_zero

open scoped Classical in
theorem J_two_edges : 2 ≤ J.edgeFinset.card := by
  have h₁ : s(Sum.inl (0 : Fin 16), Sum.inr (0 : Fin 29)) ∈ J.edgeFinset :=
    J.mem_edgeFinset.mpr (Or.inl rfl)
  have h₂ : s(Sum.inl (1 : Fin 16), Sum.inr (1 : Fin 29)) ∈ J.edgeFinset :=
    J.mem_edgeFinset.mpr (Or.inl rfl)
  by_contra! h
  exact (show s(Sum.inl (0 : Fin 16), Sum.inr (0 : Fin 29)) ≠
      s(Sum.inl (1 : Fin 16), Sum.inr (1 : Fin 29)) by decide)
    ((Finset.card_le_one_iff.mp (show J.edgeFinset.card ≤ 1 by omega)) h₁ h₂)

variable {V : Type*} {G : SimpleGraph V}

/-- Embedding certificate for all actual labels, including the detour. -/
theorem contains_iff : J ⊑ G ↔ ∃ (a : Fin 16 → V) (b : Fin 29 → V),
    Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
    ∀ j, G.Adj (a (fst j)) (b j) ∧ G.Adj (a (snd j)) (b j) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨_, _, f.injective.comp Sum.inl_injective, f.injective.comp Sum.inr_injective,
      fun _ _ h ↦ Sum.inl_ne_inr (f.injective h),
      fun j ↦ ⟨f.toHom.map_adj (show J.Adj (.inl (fst j)) (.inr j) from Or.inl rfl),
        f.toHom.map_adj (show J.Adj (.inl (snd j)) (.inr j) from Or.inr rfl)⟩⟩
  · rintro ⟨a,b,ha,hb,hd,he⟩
    refine ⟨⟨⟨Sum.elim a b, ?_⟩, ?_⟩⟩
    · rintro (p|e) (p'|e') h
      · exact h.elim
      · rcases h with h|h <;> subst p
        · exact (he _).1
        · exact (he _).2
      · rcases h with h|h <;> subst p'
        · exact (he _).1.symm
        · exact (he _).2.symm
      · exact h.elim
    · rintro (p|e) (p'|e') h
      · exact congrArg Sum.inl (ha h)
      · exact (hd _ _ h).elim
      · exact (hd _ _ h.symm).elim
      · exact congrArg Sum.inr (hb h)

end Shadow713
