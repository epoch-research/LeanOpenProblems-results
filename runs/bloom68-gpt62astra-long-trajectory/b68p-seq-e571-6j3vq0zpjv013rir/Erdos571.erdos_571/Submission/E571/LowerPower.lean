import Submission.E571.Interfaces

/-! # Reindexing the private slices of rooted powers

Core vertices have just one tag and are counted just once. Private edges in selected
slices are distinct named edges. A copy of a big power restricts to any injection of
slice indices, in any order; this is needed to test a polynomial on a product grid.
-/

namespace E571.Lower
open Function Finset SimpleGraph
noncomputable section

abbrev PrivateV (R : Rooted) := {v : R.P.V // R.core v = false}
abbrev PrivateE (R : Rooted) := {e : R.P.E // R.coreEdge e = false}
def coreCount (R : Rooted) := Fintype.card {v : R.P.V // ¬ R.core v = false}

lemma power_card (R : Rooted) (h : ℕ) : Fintype.card (R.power h).V = coreCount R + R.a * h := by
  classical
  change Fintype.card (Σ v : R.P.V, Rooted.Tag (R.core v) h) = _
  rw [Fintype.card_sigma, ← Fintype.sum_subtype_add_sum_subtype (fun v : R.P.V => R.core v = false)]
  have h₁ (v : PrivateV R) : Fintype.card (Rooted.Tag (R.core v.val) h) = h := by
    simp [Rooted.Tag, v.property]
  have h₂ (v : {v : R.P.V // ¬ R.core v = false}) : Fintype.card (Rooted.Tag (R.core v.val) h) = 1 := by
    have hv : R.core v.val = true := by cases he : R.core v.val <;> simp_all [v.property]
    simp [Rooted.Tag, hv]
  simp only [h₁, h₂, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one, coreCount, Rooted.a, add_comm]

private def tagAt {t : ℕ} (c : Bool) (i : Fin t) : Rooted.Tag c t := match c with
  | false => i
  | true => ⟨0, Nat.zero_lt_one⟩

/-- The vertex with a given base name in slice `i`. -/
def vertexAt (R : Rooted) {t : ℕ} (v : R.P.V) (i : Fin t) : (R.power t).V :=
  ⟨v, tagAt (R.core v) i⟩

private lemma tagAt_val {t : ℕ} {c : Bool} (hc : c = false) (i : Fin t) :
    (tagAt c i).val = i.val := by subst c; rfl

theorem vertexAt_inj (R : Rooted) {t : ℕ} {v : R.P.V} (hv : R.core v = false) :
    Injective (vertexAt R (t := t) v) := by
  intro i j he
  have hh := congrArg (fun p : (R.power t).V => p.2.val) he
  exact Fin.ext (by simpa only [vertexAt, tagAt_val hv] using hh)

/-- The private edge names in all `h` slices, enumerated without repetition. -/
def privateEdges (R : Rooted) (h : ℕ) : Fin (R.b * h) ↪ (R.power h).E := by
  classical
  let equiv : PrivateE R × Fin h ≃ Fin (R.b * h) := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_prod, Fintype.card_fin]; rfl)
  refine equiv.symm.toEmbedding.trans ⟨fun z => ⟨z.1.val, tagAt (R.coreEdge z.1.val) z.2⟩, ?_⟩
  intro z y he
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun e : (R.power h).E => e.1) he)
  · have hh := congrArg (fun e : (R.power h).E => e.2.val) he
    exact Fin.ext (by simpa only [tagAt_val z.1.property, tagAt_val y.1.property] using hh)

private def reTag {h t : ℕ} (ι : Fin h ↪ Fin t) (c : Bool) : Rooted.Tag c h ↪ Rooted.Tag c t :=
  match c with
  | true => Function.Embedding.refl _
  | false => ι

private def reSigma {X : Type} (c : X → Bool) {h t : ℕ} (ι : Fin h ↪ Fin t) :
    ((x : X) × Rooted.Tag (c x) h) ↪ ((x : X) × Rooted.Tag (c x) t) where
  toFun z := ⟨z.1, reTag ι _ z.2⟩
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    obtain rfl : x = y := congrArg Sigma.fst he
    congr 1
    exact (reTag ι (c x)).injective (Fin.ext (congrArg (fun z => z.2.val) he))

private lemma tagMap_reTag {h t : ℕ} (ι : Fin h ↪ Fin t) {c d : Bool}
    (hcd : c = true → d = true) (i : Rooted.Tag c h) :
    reTag ι d (Rooted.tagMap h hcd i) = Rooted.tagMap t hcd (reTag ι c i) := by
  cases c <;> cases d <;> try rfl
  exact Bool.noConfusion (hcd rfl)

/-- Restrict a power to an arbitrarily ordered subfamily of its slices. -/
def sliceCopy (R : Rooted) {h t : ℕ} (ι : Fin h ↪ Fin t) : Copy (R.power h).graph (R.power t).graph where
  toHom := {
    toFun := reSigma R.core ι
    map_rel' := by
      have ha (e : (R.power h).E) : reSigma R.core ι ((R.power h).a e) =
          (R.power t).a (reSigma R.coreEdge ι e) := by
        exact congrArg (Sigma.mk _) (tagMap_reTag ι _ _)
      have hb (e : (R.power h).E) : reSigma R.core ι ((R.power h).b e) =
          (R.power t).b (reSigma R.coreEdge ι e) := by
        exact congrArg (Sigma.mk _) (tagMap_reTag ι _ _)
      rintro _ _ ⟨e, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ⟨reSigma R.coreEdge ι e, Or.inl ⟨ha e,hb e⟩⟩
      · exact ⟨reSigma R.coreEdge ι e, Or.inr ⟨ha e,hb e⟩⟩ }
  injective' := (reSigma R.core ι).injective

@[simp] theorem sliceCopy_vertexAt (R : Rooted) {h t : ℕ} (ι : Fin h ↪ Fin t)
    (v : R.P.V) (i : Fin h) : sliceCopy R ι (vertexAt R v i) = vertexAt R v (ι i) := by
  have aux (c : Bool) : reTag ι c (tagAt c i) = tagAt c (ι i) := by cases c <;> rfl
  exact congrArg (Sigma.mk v) (aux (R.core v))

open scoped Classical in
/-- Among the coordinates of sufficiently many distinct host vertices, at least one has
large range (the two possible colors only cost a factor of two). -/
theorem exists_spread {I K : Type} [Fintype I] {t N : ℕ} (f : Fin t → Bool × (I → K))
    (hf : Injective f) (ht : 2 * N ^ Fintype.card I < t) :
    ∃ i, N < (univ.image fun j => (f j).2 i).card := by
  classical
  let S (i : I) := univ.image fun j => (f j).2 i
  by_contra! hh
  let g (j : Fin t) : Bool × ((i : I) → S i) :=
    ((f j).1, fun i => ⟨(f j).2 i, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩)
  have hg : Injective g := fun _ _ he => hf (Prod.ext (congrArg (fun p : Bool × ((i : I) → S i) => p.1) he)
    (funext fun i => congrArg (fun p => ((p.2 i : S i) : K)) he))
  have hle := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
    Fintype.card_coe] at hle
  have hprod : ∏ i, (S i).card ≤ ∏ _i : I, N := prod_le_prod' fun i _ => hh i
  simp only [prod_const, card_univ] at hprod
  omega

end
end E571.Lower
