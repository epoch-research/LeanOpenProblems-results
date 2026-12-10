import Submission.Lower.PatternCertificate

/-! No quotient of a finite graph pattern is required: enumerate all bounded-size coordinate
    tables, even those with no graph meaning. For an actual edge/vertex union it suffices to
    count a pool of scalars and to count its distinct monochromatic ordered edge points. -/
namespace BCResearch
open Function Finset
noncomputable section

/-- A criterion stated only with finite sets of scalars and monochromatic edge points. -/
theorem scalar_pool_certificate (K : Type) [Field K] (σ L : Type) [Fintype σ] [Fintype L]
    (V H s : ℕ) : ∃ D q₀ : ℕ, ∀ (E : Type) [Field E] [Algebra K E] [Fintype E],
      q₀ < Fintype.card E → ∃ c : L × Monomials σ (H-1) → E, ∀ A : Finset E,
        (∀ z : Fin s → E, (∀ j, z j ∈ A) → ∃ (X : Finset E) (B : Finset (σ → E)) (w : L → E),
          X.card ≤ V ∧ B.card ≤ H ∧ X.card + Fintype.card L + 1 < Fintype.card L * B.card + s ∧
          (∀ j, z j ∈ X) ∧ (∀ e ∈ B, (∀ k, e k ∈ X) ∧ color c e = w)) → A.card ≤ D := by
  classical
  let Tables := Σ v : Fin (V+1), Σ h : Fin (H+1), (Fin h.val → σ → Fin v.val) × (Fin s → Fin v.val)
  let I := {i : Tables // i.1.val + Fintype.card L + 1 < Fintype.card L * i.2.1.val + s}
  let p (i : I) : Pattern σ s := ⟨i.1.1.val, i.1.2.1.val, i.1.2.2.1, i.1.2.2.2⟩
  obtain ⟨D, q₀, good⟩ := finite_pattern_certificate K p
    (fun i ↦ Nat.sub_le_sub_right (Nat.lt_succ_iff.mp i.1.2.1.isLt) 1) (fun i ↦ i.2)
  refine ⟨D, q₀, ?_⟩
  intro E _ _ _ hq
  obtain ⟨c, hc⟩ := good E hq
  refine ⟨c, fun A hA ↦ hc A (fun z hz ↦ ?_)⟩
  obtain ⟨X, B, w, hX, hB, hdim, hz', hcol⟩ := hA z hz
  let e := (Finset.equivFin B).symm
  let x := Finset.equivFin X
  let coord (i : Fin B.card) (k : σ) : Fin X.card := x ⟨(e i).1 k, (hcol _ (e i).2).1 k⟩
  let data (j : Fin s) : Fin X.card := x ⟨z j, hz' j⟩
  let i : I := ⟨⟨⟨X.card, Nat.lt_succ_of_le hX⟩, ⟨B.card, Nat.lt_succ_of_le hB⟩, coord, data⟩, hdim⟩
  let val : Fin X.card → E := fun j ↦ (x.symm j).1
  have pts : (fun j ↦ val ∘ coord j) = fun j ↦ (e j).1 := by
    funext j k; simp [val, coord]
  use i; change (Pattern.mk X.card B.card coord data).Realizes c z
  refine ⟨val, w, ?_, ?_, ?_⟩
  · change Injective (fun j ↦ val ∘ coord j); rw [pts]; exact Subtype.val_injective.comp e.injective
  · intro j; change color c (val ∘ coord j) = w; rw [congrFun pts j]; exact (hcol _ (e j).2).2
  · funext j; simp [val, data]

#print axioms scalar_pool_certificate
end
end BCResearch
