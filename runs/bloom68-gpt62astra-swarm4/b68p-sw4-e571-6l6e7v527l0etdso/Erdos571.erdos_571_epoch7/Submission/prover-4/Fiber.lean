import FormalConjecturesUtil

/-! # Finding a monochromatic copy from an extremal-number bound -/

namespace E571

open SimpleGraph

/-- If the colors cannot cover the complete graph with `H`-free graphs, some color
occurs on every edge of a copy of `H`, in at least one of its two orientations. -/
theorem exists_mono_of_extremal_lt {P C Z : Type*} [Fintype P] [Fintype C] [Nonempty C]
    (H : SimpleGraph Z) (f : P → P → C)
    (hlt : extremalNumber (Fintype.card P) H * Fintype.card C < (Fintype.card P).choose 2) :
    ∃ (y : C) (h : Z ↪ P), ∀ ⦃u v : Z⦄, H.Adj u v →
      f (h u) (h v) = y ∨ f (h v) (h u) = y := by
  classical
  let G (y : C) := fromRel (fun u v : P => f u v = y)
  let edges (y : C) := (G y).edgeFinset
  -- The color graphs cover all edges, though they need not be disjoint.
  have cover : (⊤ : SimpleGraph P).edgeFinset ⊆ Finset.univ.biUnion edges := by
    intro e
    induction e using Sym2.inductionOn with | hf u v
    intro he
    refine Finset.mem_biUnion.mpr ⟨f u v, Finset.mem_univ _, mem_edgeFinset.mpr ?_⟩
    exact ⟨mem_edgeFinset.mp he, Or.inl rfl⟩
  by_contra hno
  have hfree (y : C) : H.Free (G y) := by
    rintro ⟨g⟩
    exact hno ⟨y, g.toEmbedding, fun {_ _} huv => (g.toHom.map_adj huv).2⟩
  apply hlt.not_ge
  calc
    (Fintype.card P).choose 2 = (⊤ : SimpleGraph P).edgeFinset.card :=
      card_edgeFinset_top_eq_card_choose_two.symm
    _ ≤ (Finset.univ.biUnion edges).card := Finset.card_le_card cover
    _ ≤ Fintype.card C * extremalNumber (Fintype.card P) H :=
      Finset.card_biUnion_le_card_mul _ edges _ fun y _ => card_edgeFinset_le_extremalNumber (hfree y)
    _ = _ := Nat.mul_comm _ _

/-- The finite field of order `2 ^ (m + 1)`. -/
abbrev qFld (m : ℕ) : Type := GaloisField 2 (m + 1)

noncomputable instance (m : ℕ) : Fintype (qFld m) := Fintype.ofFinite _

@[simp] theorem card_qFld (m : ℕ) : Fintype.card (qFld m) = 2 ^ (m + 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (m + 1) (Nat.succ_ne_zero m)

end E571
