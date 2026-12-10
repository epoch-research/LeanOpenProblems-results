import FormalConjecturesUtil

/-! # From exposed coordinates and a labelled graph to a polygon

Strictly exposing linear functionals enforce both injectivity and convex independence.
Four distinct specified neighbors with squared distance one suffice for the unit-distance claim.
-/

namespace E97Polygon
open EuclideanGeometry

/-- An extremal plane point set realizing the supplied coordinates and unit edges. -/
theorem realize {I : Type*} [Fintype I] [Nonempty I]
    (x y u v : I → ℝ) (E : I → Fin 4 → I)
    (hs : ∀ i j : I, i ≠ j → u i*x j+v i*y j < u i*x i+v i*y i)
    (hE : ∀ i, Function.Injective (E i))
    (hd : ∀ i k, (x i - x (E i k))^2 + (y i - y (E i k))^2 = 1) :
    ∃ A : Finset ℝ², A.card = Fintype.card I ∧ A.Nonempty ∧ ConvexIndep A ∧
      ∀ p ∈ A, 4 ≤ (A.filter fun q ↦ dist p q = 1).card := by
  classical
  let P : I → ℝ² := fun i ↦ WithLp.toLp 2 ![x i, y i]
  let L : I → ℝ² → ℝ := fun i z ↦ u i * z 0 + v i * z 1
  have hL (i : I) : IsLinearMap ℝ (L i) := by
    constructor
    · intro a b
      change _ * (a 0 + b 0) + _ * (a 1 + b 1) = _
      dsimp [L]; ring
    · intro c a
      change _ * (c * a 0) + _ * (c * a 1) = c * (_ * a 0 + _ * a 1)
      ring
  have hs' (i j : I) (h : i ≠ j) : L i (P j) < L i (P i) := hs i j h
  have hP : Function.Injective P := by
    intro i j hij
    by_contra h
    exact (lt_irrefl _) (hij ▸ hs' i j h)
  let A : Finset ℝ² := Finset.univ.image P
  have hmem (z : ℝ²) : z ∈ A ↔ ∃ i, P i = z := by simp [A]
  refine ⟨A, Finset.card_image_of_injective _ hP |>.trans Finset.card_univ, ?_, ?_, ?_⟩
  · exact ⟨_, (hmem _).2 ⟨Classical.arbitrary I, rfl⟩⟩
  · intro z hz hconv
    obtain ⟨i,rfl⟩ := (hmem _).1 hz
    have sub : (A : Set ℝ²) \ {P i} ⊆ {w | L i w < L i (P i)} := by
      intro w hw
      obtain ⟨j,rfl⟩ := (hmem _).1 hw.1
      exact hs' i j (fun hij ↦ hw.2 (by simp [hij]))
    exact (lt_irrefl (L i (P i))) (convexHull_min sub (convex_halfSpace_lt (hL i) _) hconv)
  · intro p hp
    obtain ⟨i,rfl⟩ := (hmem _).1 hp
    let f : Fin 4 → ℝ² := fun k ↦ P (E i k)
    have hf : Function.Injective f := hP.comp (hE i)
    have hcard : (Finset.univ.image f).card = 4 := by rw [Finset.card_image_of_injective _ hf]; decide
    rw [← hcard]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨(hmem _).2 ⟨_, rfl⟩, ?_⟩
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simpa [f, P, Real.dist_eq, sq_abs] using congr_arg Real.sqrt (hd i k)

end E97Polygon
