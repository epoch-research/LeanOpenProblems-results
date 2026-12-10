import Submission.GraphInterfaces

/-! For finite vertex sets, different unordered pairs can have different colors. -/
open SimpleGraph
namespace Erdos595
variable {V : Type*} (G : SimpleGraph V)

theorem exists_avoidsTriangles_of_countable [Countable V] :
    ∃ f : V → V → ℕ, AvoidsTriangles G f := by
  let ⟨c, hc⟩ := exists_injective_nat (Sym2 V)
  refine ⟨fun a b => c s(a,b), fun a b => congrArg c Sym2.eq_swap, ?_⟩
  intro a b d _ _ hbd he _
  exact hbd.ne (Sym2.congr_right.mp (hc he))

theorem infinite_of_no_avoidsTriangles (h : ¬ ∃ f : V → V → ℕ, AvoidsTriangles G f) :
    Infinite V := by
  apply not_finite_iff_infinite.mp
  intro hFin
  exact h (exists_avoidsTriangles_of_countable G)

universe u

theorem finish_witness {W : Type u} {G : SimpleGraph W} (h4 : G.CliqueFree 4)
    (hyes : ¬ ∃ f : W → W → ℕ, AvoidsTriangles G f) :
    ∃ (V : Type u) (_ : Infinite V) (F : SimpleGraph V), F.CliqueFree 4 ∧
      ¬ (∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ F = ⨆ i, H i) := by
  exact ⟨W, infinite_of_no_avoidsTriangles G hyes, G, h4,
    fun h => hyes ((triangleCover_iff_coloring G).mp h)⟩
end Erdos595
