import Submission.CircleCollisions8
import Submission.ClassTrim104

/-! # From the four true circle-collision triads to labeled rank-three batches

The underlying witnesses stay ordered pairs of marks. The old tuple is mark-major
`(x,y,x',y')`; the new projections are role-major `(x,x')` and `(y,y')` over `ℂ`.
-/

namespace Erdos104.CircleGridCap23
open CircleCollisions8 CollisionPairs8 ScalarProjection8 ClassTrim Finset

noncomputable section
variable {E L : Type*} (M : Marks E) (t : ℝ)

/-- The same role at both marks, in order; no sorting or quotient of witnesses. -/
abbrev coords (a : Fin 3) (u : E × E) : Fin 2 → ℂ :=
  ![(M.scalar t a u.1 : ℂ), (M.scalar t a u.2 : ℂ)]

/-- Exactly the input finset and labels, retaining role 0 as point and role 1 as query. -/
abbrev batch (s : Finset (E × E)) (lab : E × E → L) : Batch (E × E) ℂ L :=
  ⟨s, lab, coords M t 0, coords M t 1⟩

/-- The omitted slots are 2,0 for `TriCap.query` and 3,1 for `TriCap.point`.
Taking `Complex.re` sends every complex fiber into an f468 real fiber, even if
some of the prescribed complex target values are non-real. -/
theorem triCap (ht : Set.InjOn (ell t) (↑M.pool)) {s : Finset (E × E)}
    (hs : s ⊆ M.collisions) (lab : E × E → L) : (batch M t s lab).TriCap 4 := by
  classical
  have bound (P : E × E → Prop) (dP : DecidablePred P) (k : Fin 4) (v : Fin 3 → ℝ)
      (hw : ∀ u, P u → (M.four t u) ∘ k.succAbove = v) : (@Finset.filter _ P dP s).card ≤ 4 := by
    apply (card_le_card ?_).trans (M.three_fiber ht k v)
    intro u hu
    obtain ⟨hu,hP⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hs hu, hw u hP⟩
  constructor
  · intro i x q
    fin_cases i
    · apply bound _ _ 2 ![x.re,(q 0).re,(q 1).re]
      rintro u ⟨hx,hq⟩; funext j; fin_cases j
      · exact congrArg Complex.re hx
      · exact congrArg Complex.re (congrFun hq 0)
      · exact congrArg Complex.re (congrFun hq 1)
    · apply bound _ _ 0 ![(q 0).re,x.re,(q 1).re]
      rintro u ⟨hx,hq⟩; funext j; fin_cases j
      · exact congrArg Complex.re (congrFun hq 0)
      · exact congrArg Complex.re hx
      · exact congrArg Complex.re (congrFun hq 1)
  · intro i y p
    fin_cases i
    · apply bound _ _ 3 ![(p 0).re,y.re,(p 1).re]
      rintro u ⟨hy,hp⟩; funext j; fin_cases j
      · exact congrArg Complex.re (congrFun hp 0)
      · exact congrArg Complex.re hy
      · exact congrArg Complex.re (congrFun hp 1)
    · apply bound _ _ 1 ![(p 0).re,(p 1).re,y.re]
      rintro u ⟨hy,hp⟩; funext j; fin_cases j
      · exact congrArg Complex.re (congrFun hp 0)
      · exact congrArg Complex.re (congrFun hp 1)
      · exact congrArg Complex.re hy

/-- Original scalar support for a single role, shared by both marks. -/
abbrev alphabet (a : Fin 3) : Finset ℝ := M.sites.image (M.scalar t a)

/-- The two mark coordinates are genuine complex casts of scalars from one alphabet. -/
theorem onGrid (a : Fin 3) {u : E × E} (hu : u ∈ M.collisions) :
    ∀ j, ∃ r ∈ alphabet M t a, coords M t a u j = (r : ℂ) := by
  obtain ⟨h₁,h₂,_⟩ := mem_hits.mp hu
  intro j; fin_cases j
  · exact ⟨_,mem_image_of_mem _ h₁,rfl⟩
  · exact ⟨_,mem_image_of_mem _ h₂,rfl⟩

theorem alphabet_card_le (a : Fin 3) {n : ℕ} (h : (M.sites.image (M.p a)).card ≤ n) :
    (alphabet M t a).card ≤ n := by
  classical
  change (M.sites.image ((ell t) ∘ (M.p a))).card ≤ n
  rw [← image_image]
  exact card_image_le.trans h

end
end Erdos104.CircleGridCap23
