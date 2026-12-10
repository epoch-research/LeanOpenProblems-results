import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairBasic

/-!
# Hole accounting for arbitrary rowwise completion

The relative-involution estimate charges all four possible hole positions.
The only completed maps used as permutations are rows.
-/
noncomputable section
namespace LatinRepair
open LatinRepairCore
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [Fintype X] [Nonempty X]
namespace PartialLatin.RowCompletion
variable {L : PartialLatin X} (C : L.RowCompletion)

def relative (s r : X) : Equiv.Perm X := (C.π s)⁻¹ * C.π r

def relativeMean : ℝ := avg (fun s => avg (fun r =>
  ham (C.relative s r * C.relative s r) 1))

def TripleBad (p : X × (X × X)) : Prop :=
  L.Bad p.2.1 p.1 p.2.2 (C.relative p.1 p.2.1 p.2.2)

/-- The equal-diagonal column is uniquely selected by the filled row
permutations. Forgetting it injects the bad triples into original bad quadruples. -/
lemma count_tripleBad_le : count C.TripleBad ≤ L.B := by
  let f : {p // C.TripleBad p} →
      {p : X × (X × (X × X)) // L.Bad p.1 p.2.1 p.2.2.1 p.2.2.2} :=
    fun p => ⟨(p.val.2.1, p.val.1, p.val.2.2,
      C.relative p.val.1 p.val.2.1 p.val.2.2), p.property⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z => z.val.2.1) hpq)
      (Prod.ext (congrArg (fun z => z.val.1) hpq)
        (congrArg (fun z => z.val.2.2.1) hpq))
  rw [count_eq_card, PartialLatin.B, count_eq_card]
  exact Fintype.card_le_of_injective f hf

lemma mass_tripleBad_le {delta : ℝ}
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card X : ℝ) ^ 3) :
    mass C.TripleBad ≤ delta := by
  apply (mass_le_iff_count _ _).2
  calc
    (count C.TripleBad : ℝ) ≤ L.B := by exact_mod_cast C.count_tripleBad_le
    _ ≤ delta * (Fintype.card X : ℝ) ^ 3 := hB
    _ = delta * Fintype.card (X × (X × X)) := by
      simp only [Fintype.card_prod, Nat.cast_mul]
      ring

def RelativeFailure (p : X × (X × X)) : Prop :=
  C.relative p.1 p.2.1 (C.relative p.1 p.2.1 p.2.2) ≠ p.2.2

lemma relativeMean_eq_mass : C.relativeMean = mass C.RelativeFailure := by
  unfold RelativeFailure
  rw [mass_triple (fun s r c => C.relative s r (C.relative s r c) ≠ c)]
  rfl

lemma relative_failure_covered (p : X × (X × X)) (hp : C.RelativeFailure p) :
    C.TripleBad p ∨ ¬ L.dom p.2.1 p.2.2 ∨
      ¬ L.dom p.1 (C.relative p.1 p.2.1 p.2.2) ∨
      ¬ L.dom p.2.1 (C.relative p.1 p.2.1 p.2.2) ∨ ¬ L.dom p.1 p.2.2 := by
  rcases p with ⟨s, r, c⟩
  by_cases hrc : L.dom r c
  · by_cases hsd : L.dom s (C.relative s r c)
    · by_cases hrd : L.dom r (C.relative s r c)
      · by_cases hsc : L.dom s c
        · left
          refine ⟨hrc, hsd, hrd, hsc, ?_, ?_⟩
          · rw [← C.agrees r c hrc, ← C.agrees s _ hsd]
            simp [relative, Equiv.Perm.mul_apply]
          · intro heq
            apply hp
            apply (C.π s).injective
            have heq' : C.π r (C.relative s r c) = C.π s c := by
              simpa only [C.agrees r _ hrd, C.agrees s c hsc] using heq
            simpa [relative, Equiv.Perm.mul_apply] using heq'
        · exact Or.inr (Or.inr (Or.inr (Or.inr hsc)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hrd)))
    · exact Or.inr (Or.inr (Or.inl hsd))
  · exact Or.inr (Or.inl hrc)

/-- All four hole positions have the original hole mass. In the two moving
positions this is exactly invariance under a relative row permutation. -/
lemma relativeMean_le_holes : C.relativeMean ≤ mass C.TripleBad + 4 * L.holeMass := by
  have h₁ : mass (fun p : X × (X × X) => ¬ L.dom p.2.1 p.2.2) = L.holeMass := by
    exact mass_tri_perm_second (fun r c => ¬ L.dom r c) (fun _ _ => 1)
  have h₂ : mass (fun p : X × (X × X) =>
      ¬ L.dom p.1 (C.relative p.1 p.2.1 p.2.2)) = L.holeMass :=
    mass_tri_perm_first (fun r c => ¬ L.dom r c) C.relative
  have h₃ : mass (fun p : X × (X × X) =>
      ¬ L.dom p.2.1 (C.relative p.1 p.2.1 p.2.2)) = L.holeMass :=
    mass_tri_perm_second (fun r c => ¬ L.dom r c) C.relative
  have h₄ : mass (fun p : X × (X × X) => ¬ L.dom p.1 p.2.2) = L.holeMass := by
    exact mass_tri_perm_first (fun r c => ¬ L.dom r c) (fun _ _ => 1)
  have hc := mass_mono C.relative_failure_covered
  have hu := mass_or5_le C.TripleBad
    (fun p => ¬ L.dom p.2.1 p.2.2)
    (fun p => ¬ L.dom p.1 (C.relative p.1 p.2.1 p.2.2))
    (fun p => ¬ L.dom p.2.1 (C.relative p.1 p.2.1 p.2.2))
    (fun p => ¬ L.dom p.1 p.2.2)
  rw [h₁, h₂, h₃, h₄] at hu
  rw [C.relativeMean_eq_mass]
  linarith

/-- The mean relative-square error is at most `delta + 4 eps`, with `B` counting
only fully defined bad quadruples. -/
theorem relativeMean_le {eps delta : ℝ}
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card X : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card X : ℝ) ^ 3) :
    C.relativeMean ≤ delta + 4 * eps := by
  have h₁ := C.relativeMean_le_holes
  have h₂ := C.mass_tripleBad_le hB
  have h₃ := L.holeMass_le hH
  linarith

/-- Original column injectivity gives the indispensable weighted separation,
even though the completed columns need not be injective. -/
theorem weighted_separation (r s : X) (hrs : r ≠ s) :
    1 - L.rowHole r - L.rowHole s ≤ ham (C.π r) (C.π s) := by
  have hc : mass (fun c => C.π r c = C.π s c) ≤ L.rowHole r + L.rowHole s := by
    calc
      _ ≤ mass (fun c => ¬ L.dom r c ∨ ¬ L.dom s c) := by
        apply mass_mono
        intro c heq
        by_contra! hn
        apply hrs
        apply L.col_injective r s c hn.1 hn.2
        simpa only [C.agrees r c hn.1, C.agrees s c hn.2] using heq
      _ ≤ _ := mass_or_le _ _
  have heq : mass (fun c => C.π r c = C.π s c) = 1 - ham (C.π r) (C.π s) := by
    simpa only [not_ne_iff, ham] using mass_compl (fun c => C.π r c ≠ C.π s c)
  rw [heq] at hc
  linarith

end PartialLatin.RowCompletion
namespace PartialLatin

/-- A bad quadruple has at most one fourth column for each `(r,s,c)`, by
original row injectivity. Thus the absolute bad-count scale is `q³`, not `q⁴`. -/
lemma badCount_le_cube (L : PartialLatin X) : L.B ≤ Fintype.card X ^ 3 := by
  let f : {p : X × (X × (X × X)) // L.Bad p.1 p.2.1 p.2.2.1 p.2.2.2} →
      X × (X × X) := fun p => (p.val.1, p.val.2.1, p.val.2.2.1)
  have hf : Function.Injective f := by
    rintro ⟨⟨r, s, c, d⟩, hp⟩ ⟨⟨r', s', c', d'⟩, hq⟩ heq
    change (r, s, c) = (r', s', c') at heq
    have hr : r = r' := congrArg Prod.fst heq
    have hs : s = s' := congrArg (fun p => p.2.1) heq
    have hc : c = c' := congrArg (fun p => p.2.2) heq
    subst r' s' c'
    have hd : d = d' := L.row_injective s d d' hp.2.1 hq.2.1
      (hp.2.2.2.2.1.symm.trans hq.2.2.2.2.1)
    subst d'
    rfl
  rw [B, count_eq_card]
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using h

end PartialLatin
end LatinRepair
