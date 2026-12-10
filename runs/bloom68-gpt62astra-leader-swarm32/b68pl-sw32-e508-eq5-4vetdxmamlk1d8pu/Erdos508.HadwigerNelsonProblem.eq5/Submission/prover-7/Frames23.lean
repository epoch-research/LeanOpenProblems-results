import Mathlib
import Submission.Direction23
import Submission.Enclose14

/-! Algebraic-complex large frames for the line-continuity decomposition. -/
noncomputable section
open ComplexConjugate Set Submodule
namespace HN.Direction

/-- This concrete specialization is definitionally the `largeFrames` predicate used in
`HN.LineContinuity.split_of_largeFrames`. -/
abbrev AlgFrames (v : algebraicClosure ℚ ℂ) (K : Submodule ℚ (algebraicClosure ℚ ℂ)) :=
  ∃ d : ℕ, ∀ N : ℕ, ∃ s : Finset (algebraicClosure ℚ ℂ), N ≤ s.card ∧
    (∀ w ∈ s, w ∈ K ∧ ‖w‖ = ‖v‖) ∧ ∀ t ⊆ s, d < t.card → K ≤ span ℚ (t : Set _)

private theorem one_dim_not_top (K : IntermediateField ℚ ℂ) (hI : Complex.I ∈ K)
    {x : K} (hx : x ≠ 0) : span ℚ ({x} : Set K) ≠ ⊤ := by
  intro contra
  let J : K := ⟨Complex.I,hI⟩
  obtain ⟨q,hq⟩ := mem_span_singleton.mp (show J*x ∈ span ℚ ({x} : Set K) by simp [contra])
  have heq : (q:K)=J := mul_right_cancel₀ hx (show (q:K)*x=J*x from hq)
  have him : (q:ℂ) = Complex.I := congrArg Subtype.val heq
  simpa using congrArg Complex.im him

private theorem sample_inj (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hI : Complex.I ∈ K) (N : ℕ) (u : ℕ → K) (hu : ∀ j, ‖(u j:ℂ)‖ = 1)
    (hg : ∀ W : Submodule ℚ K, W ≠ ⊤ →
      (@Finset.filter _ (fun j => u j ∈ W) (fun _ => Classical.propDecidable _) (Finset.range N)).card ≤ Module.finrank ℚ W) :
    Set.InjOn u (Finset.range N : Set ℕ) := by
  classical
  intro i hi j hj heq
  by_contra hij
  have hn : u i ≠ 0 := by intro h; simpa [h] using hu i
  let W := span ℚ ({u i} : Set K)
  have hl : ({i,j} : Finset ℕ) ⊆ (Finset.range N).filter (fun k => u k ∈ W) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have hmem : u i ∈ W := subset_span (by simp)
    rcases hk with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨hi,hmem⟩
    · exact Finset.mem_filter.mpr ⟨hj,heq ▸ hmem⟩
  have H := (Finset.card_le_card hl).trans (hg W (one_dim_not_top K hI hn))
  rw [Finset.card_pair hij, show Module.finrank ℚ W = 1 from finrank_span_singleton hn] at H
  omega

/-- The embedded subspace of any finite conjugation-stable number field has arbitrarily
large spanning frames on each of its nonzero spheres. -/
theorem field_largeFrames (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hI : Complex.I ∈ K) (hc : ∀ x ∈ K, conj x ∈ K) (v : K) (hv : v ≠ 0) :
    let f := IntermediateField.inclusion (le_algebraicClosure ℚ ℂ K)
    AlgFrames (f v) f.toLinearMap.range := by
  classical
  dsimp only
  let f := IntermediateField.inclusion (le_algebraicClosure ℚ ℂ K)
  refine ⟨Module.finrank ℚ K, fun N => ?_⟩
  obtain ⟨u,hu,hg⟩ := exists_generalPosition_nat K hI hc N
  let S := Finset.range N
  let w (j : ℕ) := f (u j*v)
  have hw : Set.InjOn w S := by
    intro i hi j hj hij
    exact sample_inj K hI N u hu hg hi hj (mul_right_cancel₀ hv (f.injective hij))
  refine ⟨S.image w, ?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn hw,Finset.card_range]
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨u j*v, rfl⟩, show ‖(u j:ℂ) * (v:ℂ)‖ = ‖(v:ℂ)‖ by simp [hu j]⟩
  · intro t ht hcard
    let D := span ℚ (t : Set (algebraicClosure ℚ ℂ))
    let T := D.comap (f.toLinearMap.comp (LinearMap.mulRight ℚ v))
    have htop : T = ⊤ := by
      by_contra hne
      have hz : t ⊆ (S.filter (fun i => u i ∈ T)).image w := by
        intro x hx
        obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp (ht hx)
        refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩,heq⟩
        change w i ∈ D
        exact subset_span (heq.symm ▸ hx)
      have H := (Finset.card_le_card hz).trans <| Finset.card_image_le.trans <| hg T hne
      exact (Submodule.finrank_lt hne).not_ge (hcard.le.trans H)
    rintro y ⟨x,rfl⟩
    have H : x/v ∈ T := htop ▸ mem_top
    change f ((x/v)*v) ∈ D at H
    simpa [hv] using H

/-- The exact geometric hypothesis of `HN.LineContinuity.split_of_largeFrames` on the
algebraic complex plane. -/
theorem alg_largeFrames_pair (z : algebraicClosure ℚ ℂ) (hz : z ≠ 0) :
    ∃ K : Submodule ℚ (algebraicClosure ℚ ℂ),
      (1 : algebraicClosure ℚ ℂ) ∈ K ∧ z ∈ K ∧ AlgFrames 1 K ∧ AlgFrames z K := by
  classical
  let s : Finset ℂ := {(z:ℂ)}
  obtain ⟨K,hfd,hs,hc,hI⟩ := HN.enclose_complex_algebraics s (fun x hx => by
    obtain rfl := Finset.mem_singleton.mp hx
    exact mem_algebraicClosure_iff'.mp z.property)
  let _ := hfd
  let f := IntermediateField.inclusion (le_algebraicClosure ℚ ℂ K)
  let w : K := ⟨(z:ℂ),hs _ (Finset.mem_singleton_self _)⟩
  have hw : w ≠ 0 := fun he => hz <| Subtype.ext <| congrArg (fun k:K => (k:ℂ)) he
  refine ⟨f.toLinearMap.range, ⟨1,f.map_one⟩, ⟨w,rfl⟩, ?_, ?_⟩
  · have h := field_largeFrames K hI hc 1 one_ne_zero
    simpa only [map_one] using h
  · exact field_largeFrames K hI hc w hw
end HN.Direction
#print axioms HN.Direction.alg_largeFrames_pair
