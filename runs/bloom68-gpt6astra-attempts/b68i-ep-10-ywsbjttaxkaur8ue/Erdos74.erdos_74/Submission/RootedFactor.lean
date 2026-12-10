import Submission.GraphCore
import Submission.RootedSigned

/-! Rooted factorization of an odd-cycle coloring through a square with one corner edge. -/

namespace Erdos74Proof
namespace RootedFactorAux

open SimpleGraph

universe u

/-- Coordinates obtained from their sum and difference. -/
def point (r i : ℤ) : ℤ × ℤ := ((r + i) / 2, (r - i) / 2)

theorem point_sum {r i : ℤ} (hpar : r % 2 = i % 2) :
    (point r i).1 + (point r i).2 = r := by
  dsimp [point]
  omega

theorem point_range (D : ℕ) {r i : ℤ} (hr : 0 ≤ r ∧ r ≤ D)
    (hi : -r ≤ i ∧ i ≤ r) : InSquare D (point r i) := by
  dsimp [InSquare, point]
  omega

theorem point_grid {r t i j : ℤ} (hr : r % 2 = i % 2) (ht : t % 2 = j % 2)
    (hrt : r + 1 = t ∨ t + 1 = r) (hij : i + 1 = j ∨ j + 1 = i) :
    GridAdj (point r i) (point t j) := by
  dsimp [GridAdj, point]
  rcases hrt with hrt | hrt <;> rcases hij with hij | hij <;> omega

/-- The outer-cycle point with signed label `i`. -/
def outerPoint (D : ℕ) (i : ℤ) : ℤ × ℤ := point ((D : ℤ) + i % 2) i

theorem outerPoint_range (D : ℕ) {i : ℤ} (hi : -(D : ℤ) ≤ i ∧ i ≤ D) :
    InSquare D (outerPoint D i) := by
  dsimp [InSquare, outerPoint, point]
  omega

theorem outerPoint_sum (D : ℕ) (hEven : (D : ℤ) % 2 = 0) (i : ℤ) :
    (outerPoint D i).1 + (outerPoint D i).2 = (D : ℤ) + i % 2 :=
  point_sum (by omega)

theorem outerPoint_pos (D : ℕ) (hEven : (D : ℤ) % 2 = 0) :
    outerPoint D (D : ℤ) = ((D : ℤ), 0) := by
  apply Prod.ext <;> dsimp [outerPoint, point] <;> omega

theorem outerPoint_neg (D : ℕ) (hEven : (D : ℤ) % 2 = 0) :
    outerPoint D (-(D : ℤ)) = (0, (D : ℤ)) := by
  apply Prod.ext <;> dsimp [outerPoint, point] <;> omega

theorem outerPoint_adj (D : ℕ) (hEven : (D : ℤ) % 2 = 0) {i j : ℤ}
    (hij : SignedAdj D i j) : SquareAdj D (outerPoint D i) (outerPoint D j) := by
  rcases hij with hij | hij | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    exact point_grid (by omega) (by omega) (by omega) (Or.inl hij)
  · left
    exact point_grid (by omega) (by omega) (by omega) (Or.inr hij)
  · exact Or.inr (Or.inr ⟨outerPoint_pos D hEven, outerPoint_neg D hEven⟩)
  · exact Or.inr (Or.inl ⟨outerPoint_pos D hEven, outerPoint_neg D hEven⟩)

theorem gridAdj_symm {x y : ℤ × ℤ} (h : GridAdj x y) : GridAdj y x := by
  unfold GridAdj at *
  aesop

/-- The near ball explicitly excludes vertices in other components. -/
def Near {V : Type u} (H : SimpleGraph V) (D : ℕ) (u x : V) : Prop :=
  H.Reachable u x ∧ H.dist u x < D

theorem adj_dist_bounds {V : Type u} {H : SimpleGraph V} (u : V) {x y : V}
    (hxy : H.Adj x y) :
    H.dist u y ≤ H.dist u x + 1 ∧ H.dist u x ≤ H.dist u y + 1 := by
  have h1 : H.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have h2 : H.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm
  constructor
  · simpa only [h1] using hxy.reachable.dist_triangle_right u
  · simpa only [h2] using hxy.symm.reachable.dist_triangle_right u

theorem near_far_dist {V : Type u} {H : SimpleGraph V} {D : ℕ} {u x y : V}
    (hx : Near H D u x) (hy : ¬Near H D u y) (hxy : H.Adj x y) :
    H.dist u x + 1 = D ∧ H.dist u y = D ∧ H.Reachable u y := by
  have hry := hx.1.trans hxy.reachable
  have hyD : D ≤ H.dist u y := by
    by_contra! h
    exact hy ⟨hry, h⟩
  have hb := adj_dist_bounds u hxy
  obtain ⟨_, hxD⟩ := hx
  exact ⟨by omega, by omega, hry⟩

theorem signedAdj_nonwrap_left {D : ℕ} {i j : ℤ} (hij : SignedAdj D i j)
    (hi : -(D : ℤ) < i ∧ i < D) : i + 1 = j ∨ j + 1 = i := by
  unfold SignedAdj at hij
  omega

theorem near_near_grid {V : Type u} {H : SimpleGraph V} {D : ℕ}
    (s : V → ℤ) (hs : ∀ ⦃x y⦄, H.Adj x y → SignedAdj D (s x) (s y))
    {u x y : V} (hu : s u = 0) (hx : Near H D u x) (hy : Near H D u y)
    (hxy : H.Adj x y) :
    GridAdj (point (H.dist u x : ℤ) (s x)) (point (H.dist u y : ℤ) (s y)) := by
  have hex := signed_dist_estimate s hs hu hx.1 (Nat.le_of_lt hx.2)
  have hey := signed_dist_estimate s hs hu hy.1 (Nat.le_of_lt hy.2)
  have hix := hx.2
  have hij := signedAdj_nonwrap_left (hs hxy) (by omega)
  have hdist := adj_dist_bounds u hxy
  exact point_grid hex.2.2.symm hey.2.2.symm (by omega) hij

theorem near_far_grid {V : Type u} {H : SimpleGraph V} {D : ℕ}
    (hEven : (D : ℤ) % 2 = 0)
    (s : V → ℤ) (hs : ∀ ⦃x y⦄, H.Adj x y → SignedAdj D (s x) (s y))
    {u x y : V} (hu : s u = 0) (hx : Near H D u x) (hy : ¬Near H D u y)
    (hxy : H.Adj x y) :
    GridAdj (point (H.dist u x : ℤ) (s x)) (outerPoint D (s y)) := by
  obtain ⟨hxD, hyD, hry⟩ := near_far_dist hx hy hxy
  have hex := signed_dist_estimate s hs hu hx.1 (Nat.le_of_lt hx.2)
  have hey := signed_dist_estimate s hs hu hry (by omega)
  have hiy : s y % 2 = 0 := by omega
  have hix := hx.2
  have hij := signedAdj_nonwrap_left (hs hxy) (by omega)
  unfold outerPoint
  rw [hiy, add_zero]
  exact point_grid hex.2.2.symm (by omega) (by omega) hij

end RootedFactorAux

open RootedFactorAux

/-- A coloring by the `(2D+1)`-cycle factors through the square with its corner edge,
with a prescribed root at the origin. A vertex having no even root-walk shorter than `D`
lies on an odd level or on level `D`. The reachability guard in the construction makes
this statement valid without any connectedness or finiteness assumptions. -/
theorem rooted_factor {V : Type*} (H : SimpleGraph V) (D : ℕ)
    (hD : 2 ≤ D) (hEven : Even D) (u : V) (hc : CycleColorable H (2 * D)) :
    ∃ F : V → ℤ × ℤ,
      (∀ x, InSquare D (F x)) ∧ F u = (0, 0) ∧
      (∀ ⦃x y⦄, H.Adj x y → SquareAdj D (F x) (F y)) ∧
      (∀ v, (∀ w : H.Walk u v, Even w.length → D ≤ w.length) →
        Odd ((F v).1 + (F v).2) ∨ (F v).1 + (F v).2 = (D : ℤ)) := by
  classical
  obtain ⟨s, hbounds, hu, hs⟩ := exists_signed_coloring H D u hc
  have hEven' : (D : ℤ) % 2 = 0 := by
    rcases hEven with ⟨k, hk⟩
    omega
  let F : V → ℤ × ℤ := fun x =>
    if Near H D u x then point (H.dist u x : ℤ) (s x) else outerPoint D (s x)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [F]
    split_ifs with hx
    · have he := signed_dist_estimate s hs hu hx.1 (Nat.le_of_lt hx.2)
      have hd := hx.2
      exact point_range D (by omega) ⟨he.1, he.2.1⟩
    · exact outerPoint_range D (hbounds x)
  · have hroot : Near H D u u :=
      ⟨SimpleGraph.Reachable.rfl, by simpa using (show 0 < D by omega)⟩
    simp [F, hroot, hu, point]
  · intro x y hxy
    dsimp only [F]
    by_cases hx : Near H D u x
    · by_cases hy : Near H D u y
      · rw [if_pos hx, if_pos hy]
        exact Or.inl (near_near_grid s hs hu hx hy hxy)
      · rw [if_pos hx, if_neg hy]
        exact Or.inl (near_far_grid hEven' s hs hu hx hy hxy)
    · by_cases hy : Near H D u y
      · rw [if_neg hx, if_pos hy]
        exact Or.inl (gridAdj_symm (near_far_grid hEven' s hs hu hy hx hxy.symm))
      · rw [if_neg hx, if_neg hy]
        exact outerPoint_adj D hEven' (hs hxy)
  · intro v hv
    by_cases hn : Near H D u v
    · have he := signed_dist_estimate s hs hu hn.1 (Nat.le_of_lt hn.2)
      have hsum : (F v).1 + (F v).2 = (H.dist u v : ℤ) := by
        dsimp only [F]
        rw [if_pos hn]
        exact point_sum he.2.2.symm
      have hodd : Odd (H.dist u v) := by
        apply Nat.not_even_iff_odd.mp
        intro hev
        obtain ⟨p, hp⟩ := hn.1.exists_walk_length_eq_dist
        have hbound := hv p (by simpa only [hp] using hev)
        have hlt := hn.2
        omega
      left
      rw [hsum, Int.odd_iff]
      have hp := Nat.odd_iff.mp hodd
      omega
    · have hsum : (F v).1 + (F v).2 = (D : ℤ) + s v % 2 := by
        dsimp only [F]
        rw [if_neg hn]
        exact outerPoint_sum D hEven' (s v)
      rw [hsum, Int.odd_iff]
      omega

end Erdos74Proof
