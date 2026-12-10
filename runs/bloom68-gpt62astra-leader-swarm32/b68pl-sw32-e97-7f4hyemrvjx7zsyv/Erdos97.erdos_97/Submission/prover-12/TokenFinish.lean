import FormalConjecturesUtil

/-! # From a finite, strictly exposed family with four equal-distance moves to a counterexample -/

open EuclideanGeometry
open scoped ComplexConjugate

namespace TokenFinish

/-- The plane counterexample proposition, without dependencies on the declarations in `Spec`. -/
abbrev HasWitness : Prop :=
  ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
    ∀ p ∈ A, ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ 4

/-- Strict exposure simultaneously ensures injectivity of the sites and convex independence
of their image. The four target labels may be chosen separately for each source. -/
theorem of_linear {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℂ)
    (sep : ∀ i, ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ j, i ≠ j → L (p j) < L (p i))
    (move : ι → Fin 4 → ι) (hm : ∀ i, Function.Injective (move i))
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i)
    (heq : ∀ i k, ‖p (move i k) - p i‖ = radius i) : HasWitness := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  let P : ι → ℝ² := fun i ↦ e (p i)
  have hpInj : Function.Injective p := by
    intro i j h
    by_contra hne
    obtain ⟨L, hL⟩ := sep i
    exact ((hL j hne).ne (congrArg L h.symm))
  have hInj : Function.Injective P := e.injective.comp hpInj
  let A := Finset.univ.image P
  have hmem (i : ι) : P i ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hfrom {q : ℝ²} (hq : q ∈ A) : ∃ i, P i = q := by
    obtain ⟨i, _, h⟩ := Finset.mem_image.mp hq
    exact ⟨i, h⟩
  refine ⟨A, ⟨_, hmem (Classical.ofNonempty : ι)⟩, ?_, ?_⟩
  · intro q hq hc
    obtain ⟨i, rfl⟩ := hfrom hq
    obtain ⟨L,hL⟩ := sep i
    let M := L.comp e.symm.toLinearEquiv.toLinearMap
    have hM (j : ι) : M (P j) = L (p j) := by simp [M, P]
    have hsub : (A : Set ℝ²) \ {P i} ⊆ {x : ℝ² | M x < M (P i)} := by
      rintro x ⟨hx,hne⟩
      obtain ⟨j,rfl⟩ := hfrom hx
      simpa only [Set.mem_ofPred_eq, hM] using hL j (by
        rintro rfl
        exact hne rfl)
    exact lt_irrefl (M (P i)) ((convexHull_min hsub (convex_halfSpace_lt M.isLinear _)) hc)
  · intro q hq
    obtain ⟨i,rfl⟩ := hfrom hq
    refine ⟨radius i, hr i, ?_⟩
    let mv := P ∘ move i
    have hcard := Finset.card_image_of_injective (Finset.univ : Finset (Fin 4)) (hInj.comp (hm i))
    calc
      4 = (Finset.univ.image mv).card := by simpa [mv] using hcard.symm
      _ ≤ _ := Finset.card_le_card ?_
    rintro y hy
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨hmem _, ?_⟩
    change dist (e (p i)) (e (p (move i k))) = radius i
    rw [e.dist_map, dist_eq_norm']
    exact heq i k

/-- A version for an explicit supporting normal at each site. -/
theorem counterexample {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℂ)
    (sep : ∀ i, ∃ n : ℂ, ∀ j, i ≠ j → (conj n * p j).re < (conj n * p i).re)
    (move : ι → Fin 4 → ι) (hm : ∀ i, Function.Injective (move i))
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i)
    (heq : ∀ i k, ‖p (move i k) - p i‖ = radius i) : HasWitness := by
  apply of_linear p _ move hm radius hr heq
  intro i
  obtain ⟨n,hn⟩ := sep i
  exact ⟨Complex.reLm.comp (LinearMap.mulLeft ℝ (conj n)), hn⟩

/-- With multiplicative moves it suffices to control the distance of the multiplier from `1`.
This does not require computing the absolute coordinates of any label. -/
theorem of_multipliers {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℂ)
    (sep : ∀ i, ∃ n : ℂ, ∀ j, i ≠ j → (conj n * p j).re < (conj n * p i).re)
    (move : ι → Fin 4 → ι) (hm : ∀ i, Function.Injective (move i))
    (g : ι → Fin 4 → ℂ) (ρ : ι → ℝ) (hp : ∀ i, p i ≠ 0) (hρ : ∀ i, 0 < ρ i)
    (hprod : ∀ i k, p (move i k) = p i * g i k)
    (hg : ∀ i k, ‖g i k - 1‖ = ρ i) : HasWitness := by
  apply counterexample p sep move hm (fun i ↦ ‖p i‖ * ρ i)
  · intro i
    exact mul_pos (norm_pos_iff.mpr (hp i)) (hρ i)
  · intro i k
    rw [hprod, show p i * g i k - p i = p i * (g i k - 1) by ring, norm_mul, hg]

end TokenFinish
