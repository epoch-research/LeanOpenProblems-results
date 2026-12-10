import Submission.Transfer

/-! Place the complex sites in the Euclidean plane. Strict supporting functionals
certify convex independence and distinctness, including distinctness of the four
neighbors in the transfer construction. -/

open EuclideanGeometry Polynomial
namespace E97
noncomputable section

theorem example_of_supports (U : Fin 4 → Fin 8 → ℂ)
    (un : ∀ f j, ‖U f j‖ = 1)
    (cl : ∀ f, H ∣ (∏ j : Fin 8, (1 + C (U f j) * X)) - 1)
    (expo : ∀ s : State, ∃ A B : ℝ, ∀ t : State, t ≠ s →
      A * (site U t).re + B * (site U t).im < A * (site U s).re + B * (site U s).im) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ ∀ x ∈ A, ∃ r : ℝ, r > 0 ∧
      (A.filter fun y ↦ dist x y = r).card ≥ 4 := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  let pt (s : State) : ℝ² := e (site U s)
  have inj : Function.Injective pt := by
    intro s t h
    by_contra hne
    obtain ⟨a,b,hh⟩ := expo t
    have hz := hh s hne
    have := e.injective h
    exact (lt_irrefl _ <| this ▸ hz)
  let A : Finset ℝ² := Finset.univ.image pt
  have hmem (s : State) : pt s ∈ A := Finset.mem_image_of_mem pt (Finset.mem_univ s)
  refine ⟨A, ⟨pt 0, hmem 0⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,b,hs⟩ := expo s
    let l : ℝ² →ₗ[ℝ] ℝ := a • (EuclideanSpace.proj (0 : Fin 2)).toLinearMap +
      b • (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
    have he (t : State) : l (pt t) = a * (site U t).re + b * (site U t).im := rfl
    have hsub : (↑A : Set ℝ²) \ {pt s} ⊆ {w | l w < l (pt s)} := by
      intro w hw
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hw.1
      have ht : t ≠ s := fun h => hw.2 <| h ▸ Set.mem_singleton _
      change l (pt t) < l (pt s)
      simpa only [he] using hs t ht
    intro hc
    exact lt_irrefl (l (pt s)) (convexHull_min hsub (convex_halfSpace_lt l.isLinear _) hc)
  · intro x hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    let r := ‖weight (shift (vec U s))‖
    have he (i : Fin 4) : dist (pt s) (pt (step s i)) = r := by
      rw [dist_comm, e.dist_map, dist_eq_norm, site_step U cl s i, norm_mul, un, one_mul]
    have hnext : ∀ j : Fin 8, j + 1 ≠ j := by decide
    have hs (i : Fin 4) : step s i ≠ s := by
      intro h
      exact hnext (s i) (by simpa [step] using congrFun h i)
    have hdiff : Function.Injective (step s) := by
      intro i j h
      by_contra hne
      exact hnext (s i) (by simpa [step, hne] using congrFun h i)
    refine ⟨r, (he 0) ▸ dist_pos.mpr (fun h => hs 0 (inj h.symm)), ?_⟩
    simpa only [Finset.card_fin] using Finset.card_le_card_of_injOn (s := Finset.univ)
      (t := A.filter (fun y => dist (pt s) y = r)) (fun i => pt (step s i))
      (fun i _ => Finset.mem_filter.mpr ⟨hmem _, he _⟩) (inj.comp hdiff).injOn
end
end E97
