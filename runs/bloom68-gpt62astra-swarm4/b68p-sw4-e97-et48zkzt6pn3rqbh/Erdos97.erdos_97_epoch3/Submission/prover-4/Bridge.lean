import Submission.WRoot
import Submission.WEdges
import Submission.WSupport

/-! # Realization of the distance system in the Euclidean plane -/

namespace E97Cert

open EuclideanGeometry

noncomputable def pt (u : V) (i : Fin 168) : ℝ² := !₂[X u i / 2, Real.sqrt 3 * Y u i / 2]

private theorem pt0 (u : V) (i : Fin 168) : pt u i 0 = X u i / 2 := rfl
private theorem pt1 (u : V) (i : Fin 168) : pt u i 1 = Real.sqrt 3 * Y u i / 2 := rfl

private noncomputable def score (a b : ℝ) (v : ℝ²) : ℝ := (2 * a * Real.sqrt 3) * v 0 + (2 * b) * v 1

private theorem score_pt (a b : ℝ) (u : V) (i : Fin 168) :
    score a b (pt u i) = Real.sqrt 3 * (a * X u i + b * Y u i) := by
  rw [score, pt0, pt1]; ring

private theorem exposing (u : V) (hb : ∀ i, |u i - (center i : ℝ)| ≤ (radius : ℝ))
    (i : Fin 168) : ∃ a b, ∀ j, j ≠ i → score a b (pt u j) < score a b (pt u i) := by
  obtain ⟨a, b, h⟩ := exposed u hb i
  refine ⟨a,b,fun j hji => ?_⟩
  rw [score_pt, score_pt]
  exact mul_lt_mul_of_pos_left (h _ hji) (by positivity)

private theorem score_lin (a b : ℝ) : IsLinearMap ℝ (score a b) := by
  constructor
  · intro x y
    change (2*a*Real.sqrt 3)*(x 0 + y 0) + (2*b)*(x 1 + y 1) = _
    unfold score; ring
  · intro c x
    change (2*a*Real.sqrt 3)*(c*x 0) + (2*b)*(c*x 1) = c * _
    unfold score; ring

private theorem pt_inj (u : V) (hb : ∀ i, |u i - (center i : ℝ)| ≤ (radius : ℝ)) :
    Function.Injective (pt u) := by
  intro j i he
  by_contra hji
  obtain ⟨a,b,h⟩ := exposing u hb i
  have hj := h j hji
  rw [he] at hj
  exact lt_irrefl _ hj

private theorem unit_dist (u : V) {i j : Fin 168}
    (h : (X u j - X u i)^2 + 3*(Y u j - Y u i)^2 = 4) : dist (pt u i) (pt u j) = 1 := by
  have hs : dist (pt u i) (pt u j)^2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, pt0, pt0, pt1, pt1, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    calc
      _ = ((X u j - X u i)^2 + (Real.sqrt 3)^2 * (Y u j - Y u i)^2) / 4 := by ring
      _ = 1 := by rw [Real.sq_sqrt (by norm_num), h]; norm_num
  nlinarith only [hs, dist_nonneg (x := pt u i) (y := pt u j)]

/-- A finite strictly convex configuration, with an injection of four unit neighbors
at each of its sites. -/
theorem example_configuration : ∃ S : Finset ℝ², S.Nonempty ∧ ConvexIndep (S : Set ℝ²) ∧
    ∀ p ∈ S, ∃ q : Fin 4 → ℝ², Function.Injective q ∧ ∀ k, q k ∈ S ∧ dist p (q k) = 1 := by
  classical
  obtain ⟨u,hb,hF⟩ := certifiedRoot
  let S := Finset.univ.image (pt u)
  have mem (i : Fin 168) : pt u i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨S, ⟨_, mem 0⟩, ?_, ?_⟩
  · intro p hp hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show p ∈ S from hp)
    obtain ⟨a, b, he⟩ := exposing u hb i
    have hsub : (S : Set ℝ²) \ {pt u i} ⊆ {z : ℝ² | score a b z < score a b (pt u i)} := by
      rintro z ⟨hz, hzi⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show z ∈ S from hz)
      exact he j (fun e => hzi (by rw [e]; rfl))
    have impossible : score a b (pt u i) < score a b (pt u i) :=
      convexHull_min hsub (convex_halfSpace_lt (score_lin a b) _) hh
    exact lt_irrefl _ impossible
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, hd⟩ := unitWitnesses u hF i
    exact ⟨fun k => pt u (j k), (pt_inj u hb).comp hj, fun k => ⟨mem _, unit_dist u (hd k)⟩⟩

end E97Cert
