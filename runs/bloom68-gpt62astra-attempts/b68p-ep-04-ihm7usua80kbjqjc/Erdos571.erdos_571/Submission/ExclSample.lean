import Submission.PolySpec

/-! # Projection relations for labeled samples of petals

The color of an endpoint in the host need not be its color in the pattern.
Take a product of the projection relations over every edge orientation. The
coloring of the pattern is used only to rule out reversed *pattern* edges.
-/

namespace E571.Poly.ExclusionProof

open Fintype Finset MvPolynomial Function

abbrev sampleSize (F : Rooted) := card F.E * card F.Root + 1
abbrev sampleShape (F : Rooted) := F.power (sampleSize F)

/-- Forget the side, retaining the whole coordinate vector. -/
def coords {U : Type} : U ⊕ U → U := Sum.elim id id

private def ends (S : Shape) (z : S.E) : Bool → S.V × S.V
  | false => (S.left z, S.right z)
  | true => (S.right z, S.left z)

private theorem ends_injective (S : Shape) (σ : S.E → Bool) :
    Injective (fun z => ends S z (σ z)) := by
  intro z w heq
  have hl := congrArg Prod.fst heq
  have hr := congrArg Prod.snd heq
  cases hz : σ z <;> cases hw : σ w <;> simp only [hz, hw, ends] at hl hr
  · exact S.simple (Prod.ext hl hr)
  · simpa [S.left_side, S.right_side] using congrArg S.side hl
  · simpa [S.left_side, S.right_side] using congrArg S.side hl
  · exact S.simple (Prod.ext hr hl)

/-- Each variable of an edge point reads one of the vertex parameters. -/
private def slot {B : Type} (S : Shape) (σ : S.E → Bool) (z : S.E) : B ⊕ B → S.V × B :=
  Sum.elim (fun i => ((ends S z (σ z)).1, i)) (fun i => ((ends S z (σ z)).2, i))

private def readCoord {V B L : Type} (f : V ↪ (B → L) ⊕ (B → L)) (j : V × B) : L :=
  coords (f j.1) j.2

variable {A B Z L : Type} [Fintype B] [Fintype Z] [Field L]

private theorem orient_edge (S : Shape) (c : CF A (B ⊕ B) Z → L)
    (f : S.V ↪ (B → L) ⊕ (B → L)) (z : S.E)
    (ha : (host c).Adj (f (S.left z)) (f (S.right z))) :
    ∃ b : Bool,
      f (ends S z b).1 = .inl (coords (f (ends S z b).1)) ∧
      f (ends S z b).2 = .inr (coords (f (ends S z b).2)) ∧
      ∀ a, test c a (Sum.elim (coords (f (ends S z b).1)) (coords (f (ends S z b).2))) = 0 := by
  cases hl : f (S.left z) <;> cases hr : f (S.right z) <;> rw [hl, hr] at ha
  · exact False.elim ha
  · refine ⟨false, ?_⟩
    simpa [ends, hl, hr, coords, host, ofRel] using ha
  · refine ⟨true, ?_⟩
    simpa [ends, hl, hr, coords, host, ofRel] using ha
  · exact False.elim ha

private theorem orient_copy (S : Shape) (c : CF A (B ⊕ B) Z → L)
    (f : S.V ↪ (B → L) ⊕ (B → L))
    (ha : ∀ z, (host c).Adj (f (S.left z)) (f (S.right z))) :
    ∃ σ : S.E → Bool, Injective (fun z x => readCoord f (slot S σ z x)) ∧
      ∀ z a, test c a (fun x => readCoord f (slot S σ z x)) = 0 := by
  choose σ hl hr ht using fun z => orient_edge S c f z (ha z)
  refine ⟨σ, ?_, ?_⟩
  · intro z w eq
    apply ends_injective S σ
    apply Prod.ext <;> apply f.injective
    · rw [hl z, hl w]
      exact congrArg Sum.inl (funext fun i => congrFun eq (.inl i))
    · rw [hr z, hr w]
      exact congrArg Sum.inr (funext fun i => congrFun eq (.inr i))
  · intro z a
    convert ht z a using 2
    funext x
    cases x <;> rfl

/-- One relation for the `i`-coordinates of slot `u` in an ordered sample.
It works for all host fields, tables, and embeddings, with no constraint on
which side of the host a given component is mapped to. -/
theorem sample_relation (h : Projection) (F : Rooted) (u : F.Inn) (i : F.E) :
    ∃ P : MvPolynomial (Coeff F ⊕ Sample F) (ZMod 2), P ≠ 0 ∧
      ∀ {L : Type} [Field L] [Algebra (ZMod 2) L] (c : Coeff F → L)
        (f : (sampleShape F).V ↪ (F.E → L) ⊕ (F.E → L)),
        (∀ z, (host c).Adj (f ((sampleShape F).left z)) (f ((sampleShape F).right z))) →
        aeval (Sum.elim c (fun s : Sample F => coords (f (.inr (s,u))) i)) P = 0 := by
  classical
  let J := (F.Root ⊕ Sample F × F.Inn) × F.E
  have dim : card J < card F.Inn * card (Labels F) + card (Sample F) := by
    simp only [J, Labels, Sample, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring_nf
    omega
  let key (s : Sample F) : J := (.inr (s,u), i)
  choose P hn hv using fun σ : Labels F → Bool =>
    h F.Inn (F.E ⊕ F.E) (Labels F) J (Sample F) dim (slot (sampleShape F) σ) key
  refine ⟨∏ σ, P σ, Finset.prod_ne_zero_iff.mpr (fun σ _ => hn σ), ?_⟩
  intro L _ _ c f ha
  obtain ⟨σ, hx, ht⟩ := orient_copy (sampleShape F) c f ha
  rw [map_prod]
  refine Finset.prod_eq_zero (i := σ) ?_ (hv σ c (readCoord f) hx ht)
  exact Finset.mem_univ _

end E571.Poly.ExclusionProof
