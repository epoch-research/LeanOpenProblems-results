import Submission.Flag7FastTarget

set_option Elab.async false

/-!
# Averaging an invariant statistic over subsets

A statistic on `r` sampled positions that is invariant under their
relabeling can be averaged over the `r`-subsets instead of all permutations.
The proof checks no graph data: it uses transitivity of the symmetric group
and a bijection between its fibers.
-/
namespace FiniteFlagAlgebra.Flag7SubsetAverage

open Finset FiniteFlagAlgebra.Flag7
open scoped BigOperators

variable {r s : ℕ}

/-- The set of images of the first `r` positions. -/
def chosen (r s : ℕ) (σ : Equiv.Perm (Fin (r+s))) : Finset (Fin (r+s)) :=
  Finset.univ.image (fun i : Fin r => σ (Fin.castAdd s i))

@[simp] theorem chosen_card (σ : Equiv.Perm (Fin (r+s))) : (chosen r s σ).card = r := by
  unfold chosen
  change (Finset.univ.image (σ ∘ Fin.castAdd s)).card = r
  rw [Finset.card_image_of_injective _ (σ.injective.comp (Fin.castAdd_injective r s))]
  simp

theorem chosen_mul (π σ : Equiv.Perm (Fin (r+s))) :
    chosen r s (π * σ) = (chosen r s σ).map π.toEmbedding := by
  simp only [chosen, Finset.map_eq_image, Finset.image_image, Equiv.Perm.mul_apply]
  rfl

def subsets (r s : ℕ) : Finset (Finset (Fin (r+s))) :=
  (Finset.univ : Finset (Fin (r+s))).powersetCard r

@[simp] theorem chosen_mem (σ : Equiv.Perm (Fin (r+s))) : chosen r s σ ∈ subsets r s := by
  simp [subsets, Finset.mem_powersetCard, chosen_card]

def fiber (r s : ℕ) (S : Finset (Fin (r+s))) : Finset (Equiv.Perm (Fin (r+s))) :=
  Finset.univ.filter (fun σ => chosen r s σ = S)

/-- All subsets of a given size have equally many permutation preimages. -/
theorem fibers_equal {S T : Finset (Fin (r+s))} (hS : S.card = r) (hT : T.card = r) :
    (fiber r s S).card = (fiber r s T).card := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq S T (hS.trans hT.symm)
  apply Finset.card_bij' (fun σ _ => π * σ) (fun σ _ => π⁻¹ * σ)
  · intro σ hσ
    have hσ' : chosen r s σ = S := (Finset.mem_filter.mp hσ).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [chosen_mul, hσ', hπ]
  · intro σ hσ
    have hσ' : chosen r s σ = T := (Finset.mem_filter.mp hσ).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [chosen_mul, hσ', ← hπ, Finset.map_map]
    simp
  · intro σ hσ
    simp
  · intro σ hσ
    simp

/-- An arbitrary set-valued statistic has the same uniform average whether
one samples an ordered permutation and forgets order or samples a subset. -/
theorem uniform_chosen (F : Finset (Fin (r+s)) → ℚ) :
    ((Fintype.card (Equiv.Perm (Fin (r+s))) : ℕ) : ℚ) *
        (∑ S ∈ subsets r s, F S) =
      (((subsets r s).card : ℕ) : ℚ) *
        ∑ σ : Equiv.Perm (Fin (r+s)), F (chosen r s σ) := by
  let S₀ := chosen r s 1
  let k := (fiber r s S₀).card
  have hk (S : Finset (Fin (r+s))) (hS : S ∈ subsets r s) :
      (fiber r s S).card = k := by
    apply fibers_equal
    · exact (Finset.mem_powersetCard.mp hS).2
    · exact chosen_card _
  have hcard : Fintype.card (Equiv.Perm (Fin (r+s))) = (subsets r s).card * k := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin (r+s)))))
      (t := subsets r s) (f := chosen r s) (by
        intro σ hσ
        exact chosen_mem σ)
    rw [Finset.card_univ] at h
    change Fintype.card (Equiv.Perm (Fin (r+s))) =
      ∑ S ∈ subsets r s, (fiber r s S).card at h
    rw [Finset.sum_congr rfl (fun S hS => hk S hS), Finset.sum_const] at h
    simpa [nsmul_eq_mul] using h
  have hsum : (∑ σ : Equiv.Perm (Fin (r+s)), F (chosen r s σ)) =
      (k : ℚ) * ∑ S ∈ subsets r s, F S := by
    have h := Finset.sum_fiberwise_of_maps_to'
      (s := (Finset.univ : Finset (Equiv.Perm (Fin (r+s)))))
      (t := subsets r s) (g := chosen r s) (by
        intro σ hσ
        exact chosen_mem σ) F
    rw [← h]
    calc
      (∑ S ∈ subsets r s, ∑ σ ∈ Finset.univ with chosen r s σ = S, F S) =
          ∑ S ∈ subsets r s, (k : ℚ) * F S := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.sum_const, ← fiber, hk S hS]
        simp [nsmul_eq_mul]
      _ = (k : ℚ) * ∑ S ∈ subsets r s, F S := by rw [Finset.mul_sum]
  rw [hcard, hsum]
  push_cast
  ring

/-- Two injective labelings with the same image differ by a permutation of
labels. -/
theorem injective_same_range {α β : Type*} (f g : α → β)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : Set.range f = Set.range g) :
    ∃ σ : Equiv.Perm α, ∀ i, f i = g (σ i) := by
  let σ := (Equiv.ofInjective f hf).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective g hg).symm)
  refine ⟨σ, ?_⟩
  intro i
  change f i = g ((Equiv.ofInjective g hg).symm
    ((Equiv.setCongr h) ((Equiv.ofInjective f hf) i)))
  calc
    f i = ↑((Equiv.setCongr h) ((Equiv.ofInjective f hf) i)) := rfl
    _ = g ((Equiv.ofInjective g hg).symm
      ((Equiv.setCongr h) ((Equiv.ofInjective f hf) i))) :=
        (Equiv.apply_ofInjective_symm hg _).symm

/-- An invariant statistic evaluated on the increasing labeling of a set. -/
def subsetEval {n r : ℕ} (f : Configuration (Fin r) Unit → ℚ)
    (D : Configuration (Fin n) Unit) (S : Finset (Fin n)) : ℚ :=
  if h : S.card = r then f (D.pull (S.orderEmbOfFin h)) else 0

/-- Forgetting an ordering and using the canonical increasing ordering has no
impact on an invariant statistic. -/
theorem subsetEval_chosen (f : Configuration (Fin r) Unit → ℚ)
    (hinv : ∀ (D : Configuration (Fin r) Unit) (τ : Equiv.Perm (Fin r)),
      f (D.pull τ) = f D)
    (D : Configuration (Fin (r+s)) Unit) (σ : Equiv.Perm (Fin (r+s))) :
    subsetEval f D (chosen r s σ) =
      f ((D.pull σ).pull (initialPositions (r := r) (s := s))) := by
  unfold subsetEval
  rw [dif_pos (chosen_card σ)]
  let f₁ : Fin r → Fin (r+s) := fun i => σ (Fin.castAdd s i)
  let f₂ : Fin r → Fin (r+s) := (chosen r s σ).orderEmbOfFin (chosen_card σ)
  have h₁ : Function.Injective f₁ := σ.injective.comp (Fin.castAdd_injective r s)
  have h₂ : Function.Injective f₂ := ((chosen r s σ).orderEmbOfFin (chosen_card σ)).injective
  have hRange : Set.range f₁ = Set.range f₂ := by
    rw [Finset.range_orderEmbOfFin]
    change Set.range f₁ = ↑(Finset.univ.image f₁)
    simp
  obtain ⟨τ, hτ⟩ := injective_same_range f₁ f₂ h₁ h₂ hRange
  have hf : f₁ = f₂ ∘ τ := funext hτ
  change f (D.pull f₂) = f (D.pull f₁)
  rw [hf]
  exact (hinv _ τ).symm

/-- The exact subset-sum version of symmetrizing any invariant statistic. -/
theorem symmetrize_subset (f : Configuration (Fin r) Unit → ℚ)
    (hinv : ∀ (D : Configuration (Fin r) Unit) (τ : Equiv.Perm (Fin r)),
      f (D.pull τ) = f D)
    (D : Configuration (Fin (r+s)) Unit) :
    symmetrize (fun H => f (H.pull (initialPositions (r := r) (s := s)))) D =
      ((subsets r s).card : ℚ)⁻¹ * ∑ S ∈ subsets r s, subsetEval f D S := by
  have heq := uniform_chosen (r := r) (s := s) (subsetEval f D)
  simp_rw [subsetEval_chosen f hinv D] at heq
  have h₁ : (Fintype.card (Equiv.Perm (Fin (r+s))) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h₂ : ((subsets r s).card : ℚ) ≠ 0 := by
    have hc : 0 < (subsets r s).card := by
      apply Finset.card_pos.mpr
      exact ⟨chosen r s 1, chosen_mem 1⟩
    exact_mod_cast (Nat.ne_of_gt hc)
  unfold symmetrize
  field_simp
  simpa only [mul_comm] using heq.symm

end FiniteFlagAlgebra.Flag7SubsetAverage
