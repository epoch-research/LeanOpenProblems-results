import Submission.LightExtension
import Submission.HeavySparse
import Submission.Relation

/-! Uniform light-path bounds for finite hosts obeying the rich-block obstruction. -/

namespace Erdos571.Lift
open Finset LightCounting

private theorem light_one {V : Type} [Fintype V] (G : SimpleGraph V) (S D : ℕ) :
    LightAt G 1 1 S D := by
  classical
  refine ⟨Row.paths G 1, Subset.rfl, by simp, ?_⟩
  intro x y
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hp₀, hp₁⟩ := mem_filter.mp hp
  obtain ⟨_, hq₀, hq₁⟩ := mem_filter.mp hq
  funext i
  fin_cases i
  · exact hp₀.trans hq₀.symm
  · exact hp₁.trans hq₁.symm

private theorem light_weaken {V : Type} [Fintype V] {G : SimpleGraph V} {j M M' S S' D : ℕ}
    (h : LightAt G j M S D) (hM : M ≤ M') (hS : S' ≤ S) : LightAt G j M' S' D := by
  obtain ⟨U, hU, he, hf⟩ := h
  exact ⟨U, hU, (Nat.mul_le_mul_right _ hS).trans he, fun x y => (hf x y).trans hM⟩

/-- At every requested precision there is a uniform endpoint cap for light paths at *all*
lengths through `k`. Only a maximum-degree hypothesis and the rich-block obstruction
are required; there is no minimum degree or nonempty-host assumption. -/
theorem light_bound
    (P : ∀ (V : Type) [Fintype V], SimpleGraph V → Prop)
    (K k : ℕ) (hK : 1 ≤ K) (hk : 1 ≤ k)
    (hforbid : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∃ A : ℕ, ∀ C : ℕ, ∃ L d₀ : ℕ,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ),
        d₀ ≤ δ → (∀ v, G.degree v ≤ δ) → P V G → BlockForbidden G j A C L δ) :
    ∀ S : ℕ, ∃ M D₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (D : ℕ), D₀ ≤ D → (∀ v, G.degree v ≤ K*D) → P V G →
      ∀ j : ℕ, 1 ≤ j → j ≤ k → LightAt G j M S D := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro S
    by_cases hk₀ : k = 0
    · subst k
      refine ⟨1, 0, ?_⟩
      intro V _ G _ D _ _ _ j hj₀ hj₁
      obtain rfl : j = 1 := by omega
      exact light_one G S D
    have hj : 2 ≤ k+1 := by omega
    obtain ⟨M, dprev, hprev⟩ := ih (by omega)
      (fun j hj hle => hforbid j hj (Nat.le_succ_of_le hle)) (shortPrec (k+1) K S)
    -- Choose A, the density witness C, and the requested packing size L in that order.
    -- Only then set the new endpoint cap to L times the packing cost.
    obtain ⟨A, hA⟩ := hforbid (k+1) hj le_rfl
    obtain ⟨C, hC⟩ := heavy_sparse Row.first_bound common_neigh (k+1) K (prec S) M A hj hK
      (show 1 ≤ prec S by unfold prec; omega)
    obtain ⟨L, dblock, hblock⟩ := hA C
    obtain ⟨dsparse, hsparse⟩ := hC L
    refine ⟨max M (L*cost (k+1) M), max dprev (max dblock dsparse), ?_⟩
    intro V _ G _ D hD hdeg hP j hj₀ hj₁
    have hprev' := hprev V G D ((le_max_left ..).trans hD) hdeg hP
    by_cases hle : j ≤ k
    · apply light_weaken (hprev' j hj₀ hle) (le_max_left ..)
      calc
        S ≤ prec S := by unfold prec; omega
        _ ≤ ((k+1-1)*2)*prec S := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ shortPrec (k+1) K S := Nat.le_mul_of_pos_right _ (pow_pos hK _)
    · obtain rfl : j = k+1 := by omega
      have hδ : dblock ≤ K*D := (show dblock ≤ D by omega).trans (Nat.le_mul_of_pos_left D hK)
      have hf := hblock V G (K*D) hδ hdeg hP
      have hat := step_at G (k+1) K D M L S hj hK hdeg (fun t ht hlt => hprev' t ht (by omega))
        (hsparse G D (by omega) hdeg hf)
      exact light_weaken hat (le_max_right ..) le_rfl

end Erdos571.Lift
