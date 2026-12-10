import Submission.LowerHostPattern

/-! Bound a packing separately in each fiber of the full side assignment. An
injective tuple of indices in one fiber reindexes the disjoint pattern and
hence satisfies each selector relation. -/

namespace E571.LowerHost
open MvPolynomial

variable (P : RP)

/-- The actual side assignment of one copy in the packing. -/
def sideMap {K : Type} {n : ℕ} (F : PackV P n → Vertex (Fintype.card P.E) K)
    (i : Fin n) : Side P := fun v => (F (P.place i v)).1

private def reindex {s n : ℕ} (f : Fin s ↪ Fin n) : PackV P s ↪ PackV P n :=
  (Function.Embedding.refl P.R).sumMap (f.prodMap (.refl P.U))

private theorem reindex_place {s n : ℕ} (f : Fin s ↪ Fin n) (i : Fin s) (v : P.R ⊕ P.U) :
    reindex P f (P.place i v) = P.place (f i) v := by cases v <;> rfl

variable {k : Type} [Field k] [Fintype k]

open scoped Classical in
private theorem side_bound (hb : P.Bip) (hs : P.Simple) (hr : P.RootIndependent)
    (ha : Fintype.card P.U ≤ Fintype.card P.E)
    (hk : sites P * sites P * width P < Fintype.card k) (x : P.U) (χ : Side P) :
    ∃ g : MvPolynomial (Coeff P k) k, g ≠ 0 ∧ ∃ B : ℕ,
      ∀ {K : Type} [Field K] [Algebra k K] (c : Coeff P k → K), aeval c g ≠ 0 →
        ∀ (n : ℕ) (C : (P.power n).graph.Copy (host P ha c)),
          (Finset.univ.filter (fun i : Fin n => sideMap P C i = χ)).card ≤ B := by
  classical
  choose Q hQ hrel using selector_relation P hs hr ha hk χ x
  obtain ⟨g, hg, D, hbound⟩ := BCGrid.collection_bound Q hQ
  refine ⟨g, hg, D ^ Fintype.card P.E, ?_⟩
  intro K _ _ c hgood n C
  let E := {i : Fin n // sideMap P C i = χ}
  let pt (i : E) := (C (P.place i.val (.inr x))).2
  have hpt : Function.Injective pt := by
    intro i j h
    have htag := (congrFun i.property (.inr x)).trans (congrFun j.property (.inr x)).symm
    have he : C (P.place i.val (.inr x)) = C (P.place j.val (.inr x)) := Prod.ext htag h
    exact Subtype.ext (congrArg Prod.fst (Sum.inr.inj (C.injective he)))
  have htuple (j : Fin (Fintype.card P.E)) (t : Fin (copies P) → E) (ht : Function.Injective t) :
      aeval (Sum.elim (fun i => pt (t i) j) c) (Q j) = 0 := by
    let f : Fin (copies P) ↪ Fin n := ⟨fun i => (t i).val, Subtype.coe_injective.comp ht⟩
    have hf (i) : f i = (t i).val := rfl
    let F := (reindex P f).trans C.toEmbedding
    have hplace (i v) : F (P.place i v) = C (P.place (f i) v) := by
      change C (reindex P f (P.place i v)) = _
      rw [reindex_place]
    have hadj (i e) : (host P ha c).Adj (F (P.place i (P.l e))) (F (P.place i (P.r e))) := by
      rw [hplace, hplace]
      exact C.toHom.map_adj (power_adj P hb (n := n) (f i, e))
    have hside (i v) : (F (P.place i v)).1 = χ v := by
      rw [hplace]
      exact congrFun (t i).property v
    simpa only [hplace, hf, pt] using hrel j c F hadj hside
  have h := hbound c hgood pt hpt htuple
  simpa only [E, Fintype.card_subtype, Fintype.card_fin] using h

/-- One good-parameter polynomial and one forbidden power, simultaneously
for all extension fields and all possible placements of the power. -/
theorem forbidden (hb : P.Bip) (hs : P.Simple) (hr : P.RootIndependent)
    (ha : Fintype.card P.U ≤ Fintype.card P.E)
    (hk : sites P * sites P * width P < Fintype.card k) (x : P.U) :
    ∃ p, ∃ G : MvPolynomial (Coeff P k) k, G ≠ 0 ∧
      ∀ {K : Type} [Field K] [Algebra k K] (c : Coeff P k → K), aeval c G ≠ 0 →
        (P.power p).graph.Free (host P ha c) := by
  classical
  choose g hg B hB using side_bound P hb hs hr ha hk x
  let M := Finset.univ.sup B
  let p := Fintype.card (Side P) * M + 1
  refine ⟨p, ∏ χ, g χ, Finset.prod_ne_zero_iff.mpr (fun χ _ => hg χ), ?_⟩
  intro K _ _ c hgood ⟨C⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hgood
  have hsize : Fintype.card (Side P) * M < Fintype.card (Fin p) := by simp [p]
  obtain ⟨χ, hχ⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (sideMap P C) hsize
  exact hχ.not_ge ((hB χ c (hgood χ (Finset.mem_univ χ)) p C).trans
    (Finset.le_sup (Finset.mem_univ χ)))

end E571.LowerHost
